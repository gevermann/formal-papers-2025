module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, Samuel Jaques, "On the
   Addressability Problem on CSS Codes", arXiv:2502.13889, https://arxiv.org/abs/2502.13889,
   DOI: https://doi.org/10.22331/q-2026-06-30-2145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSPermEquiv
public import Papers.arxiv_2502_13889.CliffordRateHierarchy
public import Papers.arxiv_2502_13889.EntanglingNoGo
public import Papers.arxiv_2502_13889.GlobalControlled
public import Papers.arxiv_2502_13889.SplitAlgos
public import Papers.arxiv_2502_13889.SwapNoGo
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Concrete CSS Code Families, Counterexamples, and Non-Vacuity Witnesses

This module supplies concrete, non-degenerate CSS codes over `ZMod 2` that simultaneously:

1. Refute the remaining literal source misstatements noted in `README.md`
   (`## Formalization Notes`):
   - `counterexample_coro_style_bullet2_product_gate` (`main.tex:959`): the two-qubit identity gate
     (a product unitary) is permutation-addressable on a high-rate `d ≥ 3` CSS family with
     `codeRate ≥ 9/10 > 3/4`.
   - `counterexample_globalCZ_stabilizer_inclusion` (`main.tex:1057`): on two copies of the
     `⟦15, 1, 3⟧` quantum Reed–Muller code `qrm15CSSCode`, `globalCZ (ZMod 2) 1` is logical even
     though `zStabilizer ⊈ xStabilizer`.
   - `counterexample_globalCNOT_unequal_stabilizer_dim` (`main.tex:1034`): `qrm15CSSCode` and
     `qrm15CSSCode.swapXZ` have identical `⟦15, 1, 3⟧` parameters and admit logical
     `globalCNOT (ZMod 2) 1`, yet have unequal `X`-stabilizer dimensions (`4 ≠ 10`).
2. Provide unconditional, non-degenerate joint non-vacuity witnesses for the headline theorems of
   Sections 4, 5, and 6:
   - `highRateSelfDualCSS`: an explicit self-dual binary CSS family defined for every length `n`,
     with `minDistance ≥ 3` and `codeRate ≥ 9/10` for all `n ≥ 1000`, jointly witnessing all
     asymptotic no-go theorems in `SwapNoGo`, `EntanglingNoGo`, and `GlobalControlled`.
   - `noPCode10`: an explicit `⟦10, 1, 3⟧` non-splitting, non-self-dual binary CSS code with no
     non-Pauli `{I, P, PHP}` stabilizer-preserving 1-local Clifford operators, jointly witnessing
     Corollary `cor:P-or-nothing-Clifford-hierarchy` and Proposition `prop:no-h-cnot`.
   - `witness_steane_permutation_bound` and `witness_twoBlock_steane_decomposition`.
-/

open scoped InnerProductSpace Matrix BigOperators Nat
open InformationTheory Coding TauCeti

namespace Papers.arxiv_2502_13889

public section

/-! ### 1. Distance lower bound from distinct nonzero parity-check columns -/

section DistanceHelper

private lemma three_le_hammingNorm_of_mem_checkedBy {m ι : Type*} [Fintype ι]
    {H : Matrix m ι (ZMod 2)}
    (hnz : ∀ j : ι, ∃ i : m, H i j ≠ 0)
    (hdist : ∀ j₁ j₂ : ι, j₁ ≠ j₂ → ∃ i : m, H i j₁ ≠ H i j₂)
    {v : ι → ZMod 2} (hv_mem : v ∈ H.checkedBy) (hv0 : v ≠ 0) :
    3 ≤ hammingNorm v := by
  classical
  have hmul : H.mulVec v = 0 := Matrix.mem_checkedBy_iff.mp hv_mem
  have hpos : 0 < hammingNorm v := by
    rw [hammingNorm_pos_iff]; exact hv0
  by_contra hlt
  push Not at hlt
  have hcard : (Finset.univ.filter fun j ↦ v j ≠ 0).card ≤ 2 := by
    simpa [hammingNorm] using Nat.le_of_lt_succ hlt
  have hcard_pos : 0 < (Finset.univ.filter fun j ↦ v j ≠ 0).card := by
    simpa [hammingNorm] using hpos
  have hcases : (Finset.univ.filter fun j ↦ v j ≠ 0).card = 1 ∨
      (Finset.univ.filter fun j ↦ v j ≠ 0).card = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
    have hj_mem : j ∈ Finset.univ.filter fun k ↦ v k ≠ 0 := by rw [hj]; simp
    have hvj : v j = 1 := by
      rcases zmod2_cases (v j) with h | h
      · exact absurd h (Finset.mem_filter.mp hj_mem).2
      · exact h
    obtain ⟨i, hi⟩ := hnz j
    have hrow : ∑ k : ι, H i k * v k = 0 := congrFun hmul i
    rw [Finset.sum_eq_single j] at hrow
    · rw [hvj, mul_one] at hrow; exact hi hrow
    · intro k _ hkj
      have hk0 : v k = 0 := by
        by_contra hk
        have hkm : k ∈ Finset.univ.filter fun t ↦ v t ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        rw [hj, Finset.mem_singleton] at hkm
        exact hkj hkm
      rw [hk0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  · obtain ⟨j₁, j₂, hne, hpair⟩ := Finset.card_eq_two.mp h2
    have hv1 : v j₁ = 1 := by
      have hm : j₁ ∈ Finset.univ.filter fun k ↦ v k ≠ 0 := by rw [hpair]; simp
      rcases zmod2_cases (v j₁) with h | h
      · exact absurd h (Finset.mem_filter.mp hm).2
      · exact h
    have hv2 : v j₂ = 1 := by
      have hm : j₂ ∈ Finset.univ.filter fun k ↦ v k ≠ 0 := by rw [hpair]; simp
      rcases zmod2_cases (v j₂) with h | h
      · exact absurd h (Finset.mem_filter.mp hm).2
      · exact h
    obtain ⟨i, hi⟩ := hdist j₁ j₂ hne
    have hrow : ∑ k : ι, H i k * v k = 0 := congrFun hmul i
    have hsum : ∑ k : ι, H i k * v k = H i j₁ + H i j₂ := by
      rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset ι))]
      · rw [Finset.sum_pair hne, hv1, hv2, mul_one, mul_one]
      · intro k _ hkn
        have hk0 : v k = 0 := by
          by_contra hk
          have hkm : k ∈ Finset.univ.filter fun t ↦ v t ≠ 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
          rw [hpair] at hkm
          exact hkn hkm
        rw [hk0, mul_zero]
    rw [hsum] at hrow
    apply hi
    rcases zmod2_cases (H i j₁) with h1' | h1' <;>
      rcases zmod2_cases (H i j₂) with h2' | h2' <;>
      rw [h1', h2'] at hrow ⊢ <;> exact absurd hrow (by decide)

theorem three_le_minDistance_of_distinct_nonzero_cols {mX mZ ι : Type*}
    [Fintype mX] [Fintype mZ] [Fintype ι]
    (Q : CSSCode (ZMod 2) mX mZ ι) (hk : 0 < Q.logicalDim)
    (hnzX : ∀ j : ι, ∃ i : mX, Q.hX i j ≠ 0)
    (hdistX : ∀ j₁ j₂ : ι, j₁ ≠ j₂ → ∃ i : mX, Q.hX i j₁ ≠ Q.hX i j₂)
    (hnzZ : ∀ j : ι, ∃ i : mZ, Q.hZ i j ≠ 0)
    (hdistZ : ∀ j₁ j₂ : ι, j₁ ≠ j₂ → ∃ i : mZ, Q.hZ i j₁ ≠ Q.hZ i j₂) :
    3 ≤ Q.minDistance := by
  rw [Q.minDistance_eq_min]
  refine le_min ?_ ?_
  · rw [Q.le_xMinDistance_iff hk]
    intro x hx
    have hx0 : x ≠ 0 := fun h ↦ hx.2 (h ▸ Q.xStabilizer.zero_mem)
    exact three_le_hammingNorm_of_mem_checkedBy hnzZ hdistZ hx.1 hx0
  · rw [Q.le_zMinDistance_iff hk]
    intro z hz
    have hz0 : z ≠ 0 := fun h ↦ hz.2 (h ▸ Q.zStabilizer.zero_mem)
    exact three_le_hammingNorm_of_mem_checkedBy hnzX hdistX hz.1 hz0

end DistanceHelper

/-! ### 2. High-rate self-dual binary CSS family `highRateSelfDualCSS` -/

section HighRateFamily

private def bitZ2 (k n : ℕ) : ZMod 2 := if n.testBit k then 1 else 0

private def extHammingRow (u : Fin 4) (c : Fin 8) : ZMod 2 :=
  if u.1 = 0 then 1 else bitZ2 (u.1 - 1) c.1

private lemma steane_row_orth :
    ∀ u v : Fin 3, ∑ c : Fin 7, bitZ2 u.1 (c.1 + 1) * bitZ2 v.1 (c.1 + 1) = 0 := by
  decide

private lemma extHamming_row_orth :
    ∀ u v : Fin 4, ∑ c : Fin 8, extHammingRow u c * extHammingRow v c = 0 := by
  decide

private lemma extHamming_row_sum :
    ∀ u : Fin 4, ∑ c : Fin 8, extHammingRow u c = 0 := by
  decide

private def highRateT (n : ℕ) : ℕ := (8 - n % 8) % 8

private lemma highRateT_lt (n : ℕ) : highRateT n < 8 := Nat.mod_lt _ (by omega)

private lemma highRateT_mul_le {n : ℕ} (hn : 49 ≤ n) : 7 * highRateT n ≤ n := by
  have : highRateT n ≤ 7 := Nat.lt_succ_iff.mp (highRateT_lt n)
  omega

private lemma highRate_sub_mod8 (n : ℕ) : (n - 7 * highRateT n) % 8 = 0 := by
  dsimp only [highRateT]
  have hr : n % 8 < 8 := Nat.mod_lt n (by omega)
  omega

private def highRateQ (n : ℕ) : ℕ := (n - 7 * highRateT n) / 8

private lemma highRate_decomp {n : ℕ} (hn : 49 ≤ n) :
    7 * highRateT n + 8 * highRateQ n = n := by
  have hle := highRateT_mul_le hn
  have hmod := highRate_sub_mod8 n
  dsimp only [highRateQ]
  omega

/-- Explicit self-orthogonal parity-check matrix of size `(25 + ⌈log₂(n+1)⌉) × n` over `ZMod 2`,
built for `n ≥ 49` from `t ≤ 7` disjoint 7-qubit Steane blocks and `q = (n - 7t)/8` extended
Hamming 8-blocks tagged by binary indices `p ∈ {0, ..., q - 1}`. -/
def highRateH (n : ℕ) : Matrix (Fin (25 + Nat.clog 2 (n + 1))) (Fin n) (ZMod 2) :=
  if n < 49 then 0
  else Matrix.of fun r j ↦
    if j.1 < 7 * highRateT n then
      let a := j.1 / 7
      let c := j.1 % 7
      if 3 * a ≤ r.1 ∧ r.1 < 3 * a + 3 then bitZ2 (r.1 - 3 * a) (c + 1) else 0
    else
      let rem := j.1 - 7 * highRateT n
      let p := rem / 8
      let c := rem % 8
      if hr1 : r.1 < 21 then 0
      else if hr2 : r.1 < 25 then extHammingRow ⟨r.1 - 21, by omega⟩ ⟨c, Nat.mod_lt _ (by omega)⟩
      else bitZ2 (r.1 - 25) p

private lemma highRateH_self_orth (n : ℕ) :
    highRateH n * (highRateH n)ᵀ = 0 := by
  by_cases hn : n < 49
  · simp [highRateH, hn]
  · have hn49 : 49 ≤ n := by omega
    have hdec := highRate_decomp hn49
    let t := highRateT n
    let q := highRateQ n
    let e : (Fin t × Fin 7) ⊕ (Fin q × Fin 8) ≃ Fin n :=
      { toFun := fun s ↦ match s with
          | Sum.inl (a, c) => ⟨7 * a.1 + c.1, by omega⟩
          | Sum.inr (p, c) => ⟨7 * t + 8 * p.1 + c.1, by omega⟩
        invFun := fun j ↦
          if hj : j.1 < 7 * t then
            Sum.inl (⟨j.1 / 7, by omega⟩, ⟨j.1 % 7, Nat.mod_lt _ (by omega)⟩)
          else
            Sum.inr (⟨(j.1 - 7 * t) / 8, by omega⟩, ⟨(j.1 - 7 * t) % 8, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun s ↦ by
          rcases s with ⟨a, c⟩ | ⟨p, c⟩
          · have hlt : 7 * a.1 + c.1 < 7 * t := by omega
            simp only [hlt, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
            omega
          · have hge : ¬ (7 * t + 8 * p.1 + c.1 < 7 * t) := by omega
            simp only [hge, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
            omega
        right_inv := fun j ↦ by
          by_cases hj : j.1 < 7 * t
          · simp only [hj, ↓reduceDIte, Fin.ext_iff]; omega
          · simp only [hj, ↓reduceDIte, Fin.ext_iff]; omega }
    ext r₁ r₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hleft : ∑ a : Fin t, ∑ c : Fin 7,
        highRateH n r₁ (e (Sum.inl (a, c))) * highRateH n r₂ (e (Sum.inl (a, c))) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hval : ∀ (r : Fin (25 + Nat.clog 2 (n + 1))) (c : Fin 7),
          highRateH n r (e (Sum.inl (a, c))) =
            if 3 * a.1 ≤ r.1 ∧ r.1 < 3 * a.1 + 3 then bitZ2 (r.1 - 3 * a.1) (c.1 + 1) else 0 := by
        intro r c
        have hlt : 7 * a.1 + c.1 < 7 * highRateT n := by omega
        have hdiv : (7 * a.1 + c.1) / 7 = a.1 := by omega
        have hmod : (7 * a.1 + c.1) % 7 = c.1 := by omega
        simp only [highRateH, hn, ↓reduceIte, Matrix.of_apply, e, Equiv.coe_fn_mk, hlt, hdiv, hmod]
      simp_rw [hval]
      by_cases h1 : 3 * a.1 ≤ r₁.1 ∧ r₁.1 < 3 * a.1 + 3
      · by_cases h2 : 3 * a.1 ≤ r₂.1 ∧ r₂.1 < 3 * a.1 + 3
        · simp only [h1, h2]
          exact steane_row_orth ⟨r₁.1 - 3 * a.1, by omega⟩ ⟨r₂.1 - 3 * a.1, by omega⟩
        · simp [h2]
      · simp [h1]
    have hright : ∑ p : Fin q, ∑ c : Fin 8,
        highRateH n r₁ (e (Sum.inr (p, c))) * highRateH n r₂ (e (Sum.inr (p, c))) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hval : ∀ (r : Fin (25 + Nat.clog 2 (n + 1))) (c : Fin 8),
          highRateH n r (e (Sum.inr (p, c))) =
            if hr1 : r.1 < 21 then 0
            else if hr2 : r.1 < 25 then extHammingRow ⟨r.1 - 21, by omega⟩ c
            else bitZ2 (r.1 - 25) p.1 := by
        intro r c
        have hge : ¬ (7 * t + 8 * p.1 + c.1 < 7 * highRateT n) := by omega
        have hdiv : (7 * t + 8 * p.1 + c.1 - 7 * highRateT n) / 8 = p.1 := by omega
        have hmod : (7 * t + 8 * p.1 + c.1 - 7 * highRateT n) % 8 = c.1 := by omega
        simp only [highRateH, hn, ↓reduceIte, Matrix.of_apply, e, Equiv.coe_fn_mk, hge, hdiv, hmod,
          Fin.eta]
      simp_rw [hval]
      by_cases h1 : r₁.1 < 21
      · simp [h1]
      · by_cases h2 : r₂.1 < 21
        · simp [h2]
        · by_cases h1' : r₁.1 < 25
          · by_cases h2' : r₂.1 < 25
            · simp only [h1, h2, h1', h2', ↓reduceDIte]
              exact extHamming_row_orth ⟨r₁.1 - 21, by omega⟩ ⟨r₂.1 - 21, by omega⟩
            · simp only [h1, h2, h1', h2', ↓reduceDIte]
              rw [← Finset.sum_mul, extHamming_row_sum, zero_mul]
          · by_cases h2' : r₂.1 < 25
            · simp only [h1, h2, h1', h2', ↓reduceDIte]
              rw [← Finset.mul_sum, extHamming_row_sum, mul_zero]
            · simp only [h1, h2, h1', h2', ↓reduceDIte, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin]
              have h8 : (8 : ZMod 2) = 0 := by decide
              simp [nsmul_eq_mul, h8]
    rw [hleft, hright, add_zero]

/-- Self-dual binary CSS code family `highRateSelfDualCSS n` of block length `n`, with
`minDistance ≥ 3` and `codeRate ≥ 9/10` for all `n ≥ 1000`. -/
def highRateSelfDualCSS (n : ℕ) :
    CSSCode (ZMod 2) (Fin (25 + Nat.clog 2 (n + 1))) (Fin (25 + Nat.clog 2 (n + 1))) (Fin n) where
  hX := highRateH n
  hZ := highRateH n
  comm := highRateH_self_orth n

private lemma highRateH_col_ne_zero {n : ℕ} (hn : 49 ≤ n) (j : Fin n) :
    ∃ r : Fin (25 + Nat.clog 2 (n + 1)), highRateH n r j ≠ 0 := by
  have hn' : ¬ (n < 49) := by omega
  by_cases hj : j.1 < 7 * highRateT n
  · let a := j.1 / 7
    let c := j.1 % 7
    have ha_lt : a < 7 := by have := highRateT_lt n; omega
    have hc_pos : 0 < c + 1 ∧ c + 1 < 8 := by omega
    have hex_bit : ∃ b : Fin 3, bitZ2 b.1 (c + 1) = 1 := by
      have : ∀ x : Fin 7, ∃ b : Fin 3, bitZ2 b.1 (x.1 + 1) = 1 := by decide
      exact this ⟨c, Nat.mod_lt _ (by omega)⟩
    obtain ⟨b, hb⟩ := hex_bit
    refine ⟨⟨3 * a + b.1, by omega⟩, ?_⟩
    simp only [highRateH, hn', ↓reduceIte, Matrix.of_apply, hj]
    have hcond : 3 * a ≤ 3 * a + b.1 ∧ 3 * a + b.1 < 3 * a + 3 := by omega
    have hsub : 3 * a + b.1 - 3 * a = b.1 := by omega
    change (if 3 * a ≤ 3 * a + b.1 ∧ 3 * a + b.1 < 3 * a + 3 then
      bitZ2 (3 * a + b.1 - 3 * a) (c + 1) else 0) ≠ 0
    simp only [hcond, hsub, hb]
    decide
  · refine ⟨⟨21, by omega⟩, ?_⟩
    simp only [highRateH, hn', ↓reduceIte, Matrix.of_apply, hj, show ¬ (21 < 21) by omega,
      show 21 < 25 by omega, ↓reduceDIte, extHammingRow, Nat.sub_self, ↓reduceIte]
    decide

private lemma highRateH_cols_distinct {n : ℕ} (hn : 49 ≤ n) (j₁ j₂ : Fin n) (hne : j₁ ≠ j₂) :
    ∃ r : Fin (25 + Nat.clog 2 (n + 1)), highRateH n r j₁ ≠ highRateH n r j₂ := by
  have hn' : ¬ (n < 49) := by omega
  by_cases h1 : j₁.1 < 7 * highRateT n
  · by_cases h2 : j₂.1 < 7 * highRateT n
    · let a₁ := j₁.1 / 7; let c₁ := j₁.1 % 7
      let a₂ := j₂.1 / 7; let c₂ := j₂.1 % 7
      by_cases ha : a₁ = a₂
      · have hcne : c₁ ≠ c₂ := by
          intro hc; apply hne; apply Fin.ext; omega
        have hdiff : ∀ x y : Fin 7, x ≠ y →
            ∃ b : Fin 3, bitZ2 b.1 (x.1 + 1) ≠ bitZ2 b.1 (y.1 + 1) := by decide
        obtain ⟨b, hb⟩ := hdiff ⟨c₁, Nat.mod_lt _ (by omega)⟩ ⟨c₂, Nat.mod_lt _ (by omega)⟩
          (fun h ↦ hcne (congrArg Fin.val h))
        have ha1_lt : a₁ < 7 := by have := highRateT_lt n; omega
        refine ⟨⟨3 * a₁ + b.1, by omega⟩, ?_⟩
        simp only [highRateH, hn', ↓reduceIte, Matrix.of_apply, h1, h2]
        have hc1 : 3 * a₁ ≤ 3 * a₁ + b.1 ∧ 3 * a₁ + b.1 < 3 * a₁ + 3 := by omega
        have hc2 : 3 * a₂ ≤ 3 * a₁ + b.1 ∧ 3 * a₁ + b.1 < 3 * a₂ + 3 := by omega
        have hs1 : 3 * a₁ + b.1 - 3 * a₁ = b.1 := by omega
        have hs2 : 3 * a₁ + b.1 - 3 * a₂ = b.1 := by omega
        change (if 3 * a₁ ≤ 3 * a₁ + b.1 ∧ 3 * a₁ + b.1 < 3 * a₁ + 3 then
          bitZ2 (3 * a₁ + b.1 - 3 * a₁) (c₁ + 1) else 0) ≠
          (if 3 * a₂ ≤ 3 * a₁ + b.1 ∧ 3 * a₁ + b.1 < 3 * a₂ + 3 then
          bitZ2 (3 * a₁ + b.1 - 3 * a₂) (c₂ + 1) else 0)
        simp only [hc1, hc2, hs1, hs2]
        exact hb
      · have hex : ∀ x : Fin 7, ∃ b : Fin 3, bitZ2 b.1 (x.1 + 1) = 1 := by decide
        obtain ⟨b, hb⟩ := hex ⟨c₁, Nat.mod_lt _ (by omega)⟩
        have ha1_lt : a₁ < 7 := by have := highRateT_lt n; omega
        refine ⟨⟨3 * a₁ + b.1, by omega⟩, ?_⟩
        simp only [highRateH, hn', ↓reduceIte, Matrix.of_apply, h1, h2]
        have hc1 : 3 * a₁ ≤ 3 * a₁ + b.1 ∧ 3 * a₁ + b.1 < 3 * a₁ + 3 := by omega
        have hc2 : ¬ (3 * a₂ ≤ 3 * a₁ + b.1 ∧ 3 * a₁ + b.1 < 3 * a₂ + 3) := by omega
        have hs1 : 3 * a₁ + b.1 - 3 * a₁ = b.1 := by omega
        change (if 3 * a₁ ≤ 3 * a₁ + b.1 ∧ 3 * a₁ + b.1 < 3 * a₁ + 3 then
          bitZ2 (3 * a₁ + b.1 - 3 * a₁) (c₁ + 1) else 0) ≠
          (if 3 * a₂ ≤ 3 * a₁ + b.1 ∧ 3 * a₁ + b.1 < 3 * a₂ + 3 then
          bitZ2 (3 * a₁ + b.1 - 3 * a₂) (c₂ + 1) else 0)
        simp only [hc1, hc2, ↓reduceIte, hs1, hb]
        decide
    · refine ⟨⟨21, by omega⟩, ?_⟩
      have ha1_lt : j₁.1 / 7 < 7 := by have := highRateT_lt n; omega
      have hcond : ¬ (3 * (j₁.1 / 7) ≤ 21 ∧ 21 < 3 * (j₁.1 / 7) + 3) := by omega
      simp only [highRateH, hn', ↓reduceIte, Matrix.of_apply, h1, h2, hcond,
        show ¬ (21 < 21) by omega, show 21 < 25 by omega, ↓reduceDIte, extHammingRow,
        Nat.sub_self, ↓reduceIte]
      decide
  · by_cases h2 : j₂.1 < 7 * highRateT n
    · refine ⟨⟨21, by omega⟩, ?_⟩
      have ha2_lt : j₂.1 / 7 < 7 := by have := highRateT_lt n; omega
      have hcond : ¬ (3 * (j₂.1 / 7) ≤ 21 ∧ 21 < 3 * (j₂.1 / 7) + 3) := by omega
      simp only [highRateH, hn', ↓reduceIte, Matrix.of_apply, h1, h2, hcond,
        show ¬ (21 < 21) by omega, show 21 < 25 by omega, ↓reduceDIte, extHammingRow,
        Nat.sub_self, ↓reduceIte]
      decide
    · let rem₁ := j₁.1 - 7 * highRateT n
      let rem₂ := j₂.1 - 7 * highRateT n
      let p₁ := rem₁ / 8; let c₁ := rem₁ % 8
      let p₂ := rem₂ / 8; let c₂ := rem₂ % 8
      by_cases hc : c₁ = c₂
      · have hpne : p₁ ≠ p₂ := by
          intro hp; apply hne; apply Fin.ext; omega
        have hbit : ∃ d : ℕ, p₁.testBit d ≠ p₂.testBit d := by
          by_contra hall; push Not at hall
          exact hpne (Nat.eq_of_testBit_eq hall)
        obtain ⟨d, hd⟩ := hbit
        have hp1_lt : p₁ < 2 ^ Nat.clog 2 (n + 1) := by
          have hle : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by omega) _
          omega
        have hp2_lt : p₂ < 2 ^ Nat.clog 2 (n + 1) := by
          have hle : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by omega) _
          omega
        have hd_lt : d < Nat.clog 2 (n + 1) := by
          by_contra hge; push Not at hge
          have htb : ∀ x k : ℕ, x < 2 ^ k → x.testBit k = false := by
            intro x k hxk
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hxk]; rfl
          have h1b : p₁.testBit d = false :=
            htb p₁ d (lt_of_lt_of_le hp1_lt (Nat.pow_le_pow_right (by omega) hge))
          have h2b : p₂.testBit d = false :=
            htb p₂ d (lt_of_lt_of_le hp2_lt (Nat.pow_le_pow_right (by omega) hge))
          exact hd (h1b.trans h2b.symm)
        refine ⟨⟨25 + d, by omega⟩, ?_⟩
        simp only [highRateH, hn', ↓reduceIte, Matrix.of_apply, h1, h2,
          show ¬ (25 + d < 21) by omega, show ¬ (25 + d < 25) by omega, ↓reduceDIte,
          show 25 + d - 25 = d by omega, bitZ2]
        cases htb1 : p₁.testBit d <;> cases htb2 : p₂.testBit d
        · exact absurd (htb1.trans htb2.symm) hd
        · decide
        · decide
        · exact absurd (htb1.trans htb2.symm) hd
      · have hdiff : ∀ x y : Fin 8, x ≠ y →
            ∃ b : Fin 3, bitZ2 b.1 x.1 ≠ bitZ2 b.1 y.1 := by decide
        obtain ⟨b, hb⟩ := hdiff ⟨c₁, Nat.mod_lt _ (by omega)⟩ ⟨c₂, Nat.mod_lt _ (by omega)⟩
          (fun h ↦ hc (congrArg Fin.val h))
        refine ⟨⟨22 + b.1, by omega⟩, ?_⟩
        simp only [highRateH, hn', ↓reduceIte, Matrix.of_apply, h1, h2,
          show ¬ (22 + b.1 < 21) by omega, show 22 + b.1 < 25 by omega, ↓reduceDIte,
          extHammingRow, show 22 + b.1 - 21 ≠ 0 by omega, ↓reduceIte,
          show 22 + b.1 - 21 - 1 = b.1 by omega]
        exact hb

private lemma twenty_mul_rows_le {n : ℕ} (hn : 1000 ≤ n) :
    20 * (25 + Nat.clog 2 (n + 1)) ≤ n := by
  have hpow : ∀ m : ℕ, 11 ≤ m → 20 * (25 + m) ≤ 2 ^ (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk1 : k + 1 - 1 = k := by omega
      have hk2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [Nat.pow_succ]; ring
      rw [hk1, hk2]
      omega
  by_cases hm : Nat.clog 2 (n + 1) ≤ 10
  · omega
  · have hm11 : 11 ≤ Nat.clog 2 (n + 1) := by omega
    have hlt : 2 ^ (Nat.clog 2 (n + 1) - 1) < n + 1 := by
      by_contra hge
      push Not at hge
      have hle : Nat.clog 2 (n + 1) ≤ Nat.clog 2 (n + 1) - 1 :=
        (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hge
      omega
    exact le_trans (hpow _ hm11) (by omega)

theorem logicalDim_highRateSelfDualCSS_ge (n : ℕ) :
    n - 2 * (25 + Nat.clog 2 (n + 1)) ≤ (highRateSelfDualCSS n).logicalDim := by
  have hr : (highRateH n).rank ≤ 25 + Nat.clog 2 (n + 1) := by
    simpa [Fintype.card_fin] using Matrix.rank_le_height (highRateH n)
  have hge := (highRateSelfDualCSS n).logicalDim_ge_of_rank_le hr hr
  simp only [Fintype.card_fin] at hge
  omega

theorem codeRate_highRateSelfDualCSS_ge {n : ℕ} (hn : 1000 ≤ n) :
    (9 / 10 : ℝ) ≤ codeRate (highRateSelfDualCSS n) := by
  have h20 := twenty_mul_rows_le hn
  have hdim := logicalDim_highRateSelfDualCSS_ge n
  have hnat : 9 * n ≤ 10 * (highRateSelfDualCSS n).logicalDim := by omega
  have hreal : (9 : ℝ) * (n : ℝ) ≤ 10 * ((highRateSelfDualCSS n).logicalDim : ℝ) := by
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [codeRate_eq_div, Fintype.card_fin, div_le_div_iff₀ (by norm_num) hn_pos]
  linarith

theorem three_le_minDistance_highRateSelfDualCSS {n : ℕ} (hn : 1000 ≤ n) :
    3 ≤ (highRateSelfDualCSS n).minDistance := by
  have h20 := twenty_mul_rows_le hn
  have hdim := logicalDim_highRateSelfDualCSS_ge n
  have hk : 0 < (highRateSelfDualCSS n).logicalDim := by omega
  have hn49 : 49 ≤ n := by omega
  exact three_le_minDistance_of_distinct_nonzero_cols (highRateSelfDualCSS n) hk
    (highRateH_col_ne_zero hn49) (highRateH_cols_distinct hn49)
    (highRateH_col_ne_zero hn49) (highRateH_cols_distinct hn49)

/-- **Counterexample to literal Corollary `coro style` bullet 2 (`main.tex:959`)**:
Without a non-product / entangling hypothesis on the two-qubit gate `G`, the two-qubit identity
gate `LinearIsometryEquiv.refl ℂ (QuditSpace (ZMod 2) (Fin 2))` is permutation-addressable on
every CSS code, including `highRateSelfDualCSS n` (`n ≥ 1000`) which has `minDistance ≥ 3` and
`codeRate ≥ 9/10 > 3/4`. -/
theorem counterexample_coro_style_bullet2_product_gate (n : ℕ) (hn : 1000 ≤ n)
    (B : CSSLogicalBasis (highRateSelfDualCSS n)) :
    3 ≤ (highRateSelfDualCSS n).minDistance ∧
    (3 / 4 : ℝ) < codeRate (highRateSelfDualCSS n) ∧
    IsAddressable B (permUnitarySet (ZMod 2) (Fin n))
      (LinearIsometryEquiv.refl ℂ (QuditSpace (ZMod 2) (Fin 2))) := by
  refine ⟨three_le_minDistance_highRateSelfDualCSS hn,
    lt_of_lt_of_le (by norm_num) (codeRate_highRateSelfDualCSS_ge hn), ?_⟩
  intro t
  refine ⟨permUnitary (ZMod 2) (1 : Equiv.Perm (Fin n)), ⟨1, rfl⟩, ?_⟩
  have hplace : placeUnitary t (LinearIsometryEquiv.refl ℂ (QuditSpace (ZMod 2) (Fin 2))) =
      LinearIsometryEquiv.refl ℂ _ := by
    classical
    ext ψ y
    rw [placeUnitary_apply_sum]
    rw [Finset.sum_eq_single (y ∘ t)]
    · have h1 : (EuclideanSpace.single (y ∘ t) (1 : ℂ)).ofLp (y ∘ t) = 1 := by
        simp [EuclideanSpace.single]
      change (EuclideanSpace.single (y ∘ t) (1 : ℂ)).ofLp (y ∘ t) *
        ψ.ofLp (mergeTuple t (y ∘ t) y) = ψ.ofLp y
      rw [h1, one_mul]
      refine congrArg ψ.ofLp ?_
      ext j
      by_cases hm : j ∈ Finset.univ.image t
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
        rw [mergeTuple_apply_emb]; rfl
      · rw [mergeTuple_apply_not_mem _ _ _ hm]
    · intro a _ hne
      have h0 : (EuclideanSpace.single a (1 : ℂ)).ofLp (y ∘ t) = 0 := by
        rw [EuclideanSpace.single]
        exact @Pi.single_eq_of_ne (Fin 2 → ZMod 2) (fun _ ↦ ℂ) _ _ a _ (Ne.symm hne) 1
      change (EuclideanSpace.single a (1 : ℂ)).ofLp (y ∘ t) * _ = 0
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [permUnitary_one, hplace]
  exact ⟨fun _ hu ↦ hu, fun _ ↦ rfl⟩

/-- `gateCNOT` is a non-product two-qubit unitary (used to witness `EntanglingNoGo`). -/
theorem isNonProductTwoQuditUnitary_gateCNOT :
    IsNonProductTwoQuditUnitary gateCNOT := by
  rintro ⟨A, B, hAB⟩
  let e0 : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let e1 : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  change gateCNOT = compUnitary (placeUnitary e0 A) (placeUnitary e1 B) at hAB
  have heval : ∀ (a₀ a₁ b₀ b₁ : ZMod 2),
      (gateCNOT (EuclideanSpace.single ![a₀, a₁] (1 : ℂ))).ofLp ![b₀, b₁] =
      (A (EuclideanSpace.single (fun _ : Fin 1 ↦ a₀) (1 : ℂ))).ofLp (fun _ ↦ b₀) *
      (B (EuclideanSpace.single (fun _ : Fin 1 ↦ a₁) (1 : ℂ))).ofLp (fun _ ↦ b₁) := by
    intro a₀ a₁ b₀ b₁
    rw [hAB, compUnitary_apply, placeUnitary_apply_sum]
    have hinner : ∀ c₀ : Fin 1 → ZMod 2,
        (placeUnitary e1 B (EuclideanSpace.single ![a₀, a₁] (1 : ℂ))).ofLp
          (mergeTuple e0 c₀ ![b₀, b₁]) =
        (if c₀ 0 = a₀ then (B (EuclideanSpace.single (fun _ : Fin 1 ↦ a₁) (1 : ℂ))).ofLp
          (fun _ ↦ b₁) else 0) := by
      intro c₀
      rw [placeUnitary_apply_sum]
      have hmerge0 : mergeTuple e0 c₀ ![b₀, b₁] = ![c₀ 0, b₁] := by
        ext i; fin_cases i
        · change mergeTuple e0 c₀ ![b₀, b₁] (e0 0) = c₀ 0
          rw [mergeTuple_apply_emb]
        · have hnot : (1 : Fin 2) ∉ Finset.univ.image e0 := by decide
          change mergeTuple e0 c₀ ![b₀, b₁] 1 = b₁
          rw [mergeTuple_apply_not_mem _ _ _ hnot]; rfl
      rw [hmerge0]
      have hcomp1 : (![c₀ 0, b₁] : Fin 2 → ZMod 2) ∘ e1 = fun _ ↦ b₁ := by ext _; rfl
      rw [hcomp1]
      rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ a₁)]
      · have hmerge1 : mergeTuple e1 (fun _ : Fin 1 ↦ a₁) ![c₀ 0, b₁] = ![c₀ 0, a₁] := by
          ext i; fin_cases i
          · have hnot : (0 : Fin 2) ∉ Finset.univ.image e1 := by decide
            change mergeTuple e1 (fun _ : Fin 1 ↦ a₁) ![c₀ 0, b₁] 0 = c₀ 0
            rw [mergeTuple_apply_not_mem _ _ _ hnot]; rfl
          · change mergeTuple e1 (fun _ : Fin 1 ↦ a₁) ![c₀ 0, b₁] (e1 0) = a₁
            rw [mergeTuple_apply_emb]
        rw [hmerge1]
        by_cases hc : c₀ 0 = a₀
        · subst hc
          have h1 : (EuclideanSpace.single (![c₀ 0, a₁] : Fin 2 → ZMod 2) (1 : ℂ)).ofLp
              ![c₀ 0, a₁] = 1 := by simp [EuclideanSpace.single]
          rw [h1, mul_one]; simp
        · have hne : (![c₀ 0, a₁] : Fin 2 → ZMod 2) ≠ ![a₀, a₁] := fun h ↦
            hc (by simpa using congrFun h 0)
          have h0 : (EuclideanSpace.single (![a₀, a₁] : Fin 2 → ZMod 2) (1 : ℂ)).ofLp
              ![c₀ 0, a₁] = 0 := by
            rw [EuclideanSpace.single]
            exact @Pi.single_eq_of_ne (Fin 2 → ZMod 2) (fun _ ↦ ℂ) _ _ ![a₀, a₁] _ hne 1
          rw [h0, mul_zero]; simp [hc]
      · intro c₁ _ hne
        have hmerge1 : mergeTuple e1 c₁ ![c₀ 0, b₁] = ![c₀ 0, c₁ 0] := by
          ext i; fin_cases i
          · have hnot : (0 : Fin 2) ∉ Finset.univ.image e1 := by decide
            change mergeTuple e1 c₁ ![c₀ 0, b₁] 0 = c₀ 0
            rw [mergeTuple_apply_not_mem _ _ _ hnot]; rfl
          · change mergeTuple e1 c₁ ![c₀ 0, b₁] (e1 0) = c₁ 0
            rw [mergeTuple_apply_emb]
        rw [hmerge1]
        have hne' : (![c₀ 0, c₁ 0] : Fin 2 → ZMod 2) ≠ ![a₀, a₁] := by
          intro h; apply hne; ext i; fin_cases i
          simpa using congrFun h 1
        have h0 : (EuclideanSpace.single (![a₀, a₁] : Fin 2 → ZMod 2) (1 : ℂ)).ofLp
            ![c₀ 0, c₁ 0] = 0 := by
          rw [EuclideanSpace.single]
          exact @Pi.single_eq_of_ne (Fin 2 → ZMod 2) (fun _ ↦ ℂ) _ _ ![a₀, a₁] _ hne' 1
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    have hcomp0 : (![b₀, b₁] : Fin 2 → ZMod 2) ∘ e0 = fun _ ↦ b₀ := by ext _; rfl
    rw [hcomp0]
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ a₀)]
    · simp
    · intro c₀ _ hne
      have hne0 : c₀ 0 ≠ a₀ := fun h ↦ hne (by ext i; fin_cases i; exact h)
      simp [hne0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h00 := heval 0 0 0 0
  have h10 := heval 1 0 1 1
  have h10_0 := heval 1 0 1 0
  have h00_1 := heval 0 0 0 1
  have hcnot : ∀ (a₀ a₁ b₀ b₁ : ZMod 2),
      (gateCNOT (EuclideanSpace.single ![a₀, a₁] (1 : ℂ))).ofLp ![b₀, b₁] =
        if b₀ = a₀ ∧ b₁ + b₀ = a₁ then 1 else 0 := by
    intro a₀ a₁ b₀ b₁
    rw [gateCNOT_apply]
    have hvec : (fun i : Fin 2 ↦ if i = 0 then (![b₀, b₁] : Fin 2 → ZMod 2) 0
        else ![b₀, b₁] 1 + ![b₀, b₁] 0) = ![b₀, b₁ + b₀] := by
      ext i; fin_cases i <;> rfl
    rw [hvec]
    by_cases h : b₀ = a₀ ∧ b₁ + b₀ = a₁
    · rcases h with ⟨rfl, rfl⟩
      simp [EuclideanSpace.single]
    · have hne : (![b₀, b₁ + b₀] : Fin 2 → ZMod 2) ≠ ![a₀, a₁] := by
        intro heq
        apply h
        exact ⟨by simpa using congrFun heq 0, by simpa using congrFun heq 1⟩
      simp only [h, ↓reduceIte]
      rw [EuclideanSpace.single]
      exact @Pi.single_eq_of_ne (Fin 2 → ZMod 2) (fun _ ↦ ℂ) _ _ ![a₀, a₁] _ hne 1
  rw [hcnot] at h00 h10 h10_0 h00_1
  simp only [and_self, ↓reduceIte, zero_add, add_zero, one_ne_zero, and_false,
    show (1 : ZMod 2) + 1 = 0 by decide]
    at h00 h10 h10_0 h00_1
  let a00 := (A (EuclideanSpace.single (fun _ ↦ (0 : ZMod 2)) 1)).ofLp (fun _ ↦ 0)
  let a11 := (A (EuclideanSpace.single (fun _ ↦ (1 : ZMod 2)) 1)).ofLp (fun _ ↦ 1)
  let b00 := (B (EuclideanSpace.single (fun _ ↦ (0 : ZMod 2)) 1)).ofLp (fun _ ↦ 0)
  let b01 := (B (EuclideanSpace.single (fun _ ↦ (0 : ZMod 2)) 1)).ofLp (fun _ ↦ 1)
  have h1 : a00 * b00 = 1 := h00.symm
  have h2 : a11 * b01 = 1 := h10.symm
  have h3 : a11 * b00 = 0 := h10_0.symm
  have h4 : a00 * b01 = 0 := h00_1.symm
  have hmul : (1 : ℂ) = 0 := by
    calc (1 : ℂ) = (a00 * b00) * (a11 * b01) := by rw [h1, h2, mul_one]
      _ = (a11 * b00) * (a00 * b01) := by ring
      _ = 0 := by rw [h3, h4, mul_zero]
  exact one_ne_zero hmul

/-- Joint non-vacuity witness for ALL asymptotic Section 5.2 and 5.3 no-go theorems on the
explicit self-dual high-rate family `highRateSelfDualCSS`. -/
theorem witness_section5_asymptotic_no_go :
    (∃ n₀, ∀ n ≥ n₀, ∀ B : CSSLogicalBasis (highRateSelfDualCSS n),
      ¬ IsAddressable B (permUnitarySet (ZMod 2) (Fin n)) (quditSWAP (ZMod 2))) ∧
    (∃ n₀, ∀ n ≥ n₀, ∀ B : CSSLogicalBasis (highRateSelfDualCSS n),
      ¬ IsAddressable B (permUnitarySet (ZMod 2) (Fin n)) gateCNOT) ∧
    (∃ n₀, ∀ n ≥ n₀, ∀ B : CSSLogicalBasis (highRateSelfDualCSS n),
      ¬ IsAddressable B (permUnitarySet (ZMod 2) (Fin n)) gateCNOT) ∧
    (∃ n₀, ∀ n ≥ n₀, ∀ B : CSSLogicalBasis
        (twoBlockCSSCode (highRateSelfDualCSS n) (highRateSelfDualCSS n)),
      ¬ IsParallelAddressable B (Set.range (globalCNOT (ZMod 2))) gateCNOT) ∧
    (∃ n₀, ∀ n ≥ n₀, ∀ B : CSSLogicalBasis
        (twoBlockCSSCode (highRateSelfDualCSS n) (highRateSelfDualCSS n)),
      ¬ IsParallelAddressable B (Set.range (globalCZ (ZMod 2))) gateCZ) := by
  have hd : ∀ n ≥ 1000, 3 ≤ (highRateSelfDualCSS n).minDistance :=
    fun n hn ↦ three_le_minDistance_highRateSelfDualCSS hn
  have hr9 : ∀ n ≥ 1000, (9 / 10 : ℝ) ≤ codeRate (highRateSelfDualCSS n) :=
    fun n hn ↦ codeRate_highRateSelfDualCSS_ge hn
  have hsqrt : ∀ n : ℕ, 1000 ≤ n →
      Real.sqrt (Real.log (n : ℝ) / ((n : ℝ) * Real.log (2 : ℝ))) +
        (1 / 10 : ℝ) / Real.sqrt (n : ℝ) ≤ codeRate (highRateSelfDualCSS n) := by
    intro n hn
    have hn_ge : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq_ge : (30 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : (30 : ℝ) ^ 2 ≤ (n : ℝ) := by linarith
      simpa using Real.sqrt_le_sqrt this
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hsq_pos
      have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        rw [Real.log_sqrt (le_of_lt hn_pos)]; ring
      linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 : ℝ) := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [Real.exp_neg] at h1
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos (1 / 2 : ℝ)
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hp)
        rw [inv_mul_cancel₀ (ne_of_gt hp)] at h2
        linarith
      have hlog := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) hexp_half
      rwa [Real.log_exp] at hlog
    have hquot : Real.log (n : ℝ) / ((n : ℝ) * Real.log (2 : ℝ)) ≤ (4 / 10 : ℝ) ^ 2 := by
      rw [div_le_iff₀ (mul_pos hn_pos (by linarith))]
      have hn_eq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        (Real.mul_self_sqrt (le_of_lt hn_pos)).symm
      nlinarith
    have h1 : Real.sqrt (Real.log (n : ℝ) / ((n : ℝ) * Real.log (2 : ℝ))) ≤ 4 / 10 := by
      calc Real.sqrt (Real.log (n : ℝ) / ((n : ℝ) * Real.log (2 : ℝ)))
          ≤ Real.sqrt ((4 / 10 : ℝ) ^ 2) := Real.sqrt_le_sqrt hquot
        _ = 4 / 10 := Real.sqrt_sq (by norm_num)
    have h2 : (1 / 10 : ℝ) / Real.sqrt (n : ℝ) ≤ 1 / 10 := by
      rw [div_le_iff₀ hsq_pos]; linarith
    linarith [hr9 n hn]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact not_permAddressable_swap_of_rate_gt_one_third highRateSelfDualCSS
      (by norm_num : (0 : ℝ) < 1 / 2) 1000 hd (fun n hn ↦ by linarith [hr9 n hn])
  · exact not_permAddressable_cnot_of_rate_gt_sqrt_log highRateSelfDualCSS
      (by norm_num : (0 : ℝ) < 1 / 10) 1000 hd hsqrt
  · exact not_permAddressable_nonProduct_of_rate_gt_three_fourths highRateSelfDualCSS
      gateCNOT isNonProductTwoQuditUnitary_gateCNOT (by norm_num : (0 : ℝ) < 1 / 10) 1000 hd
      (fun n hn ↦ by linarith [hr9 n hn])
  · exact not_isParallelAddressable_globalCNOT_zmod2 highRateSelfDualCSS highRateSelfDualCSS
      (by norm_num : (0 : ℝ) < 1 / 2) 1000 hd (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun n hn ↦ by linarith [hr9 n hn])
  · exact not_isParallelAddressable_globalCZ_zmod2 highRateSelfDualCSS highRateSelfDualCSS
      (by norm_num : (0 : ℝ) < 1 / 2) 1000 hd (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun n hn ↦ by linarith [hr9 n hn])

end HighRateFamily

/-! ### 3. The `⟦15, 1, 3⟧` Quantum Reed–Muller code and Section 5.3 counterexamples -/

section QuantumReedMuller15

/-- `4 × 15` `X`-stabilizer matrix of the `⟦15, 1, 3⟧` quantum Reed–Muller code: columns are the
15 nonzero 4-bit binary vectors `1, ..., 15`. -/
def qrm15HX : Matrix (Fin 4) (Fin 15) (ZMod 2) :=
  Matrix.of fun r j ↦ bitZ2 r.1 (j.1 + 1)

private def qrm15Pairs : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

/-- `10 × 15` `Z`-stabilizer matrix of the `⟦15, 1, 3⟧` quantum Reed–Muller code: the 4 linear
monomials `x_i` together with the 6 quadratic monomials `x_i x_j` (`i < j`). -/
def qrm15HZ : Matrix (Fin 10) (Fin 15) (ZMod 2) :=
  Matrix.of fun r j ↦
    if hr : r.1 < 4 then bitZ2 r.1 (j.1 + 1)
    else
      let p := qrm15Pairs ⟨r.1 - 4, by omega⟩
      bitZ2 p.1.1 (j.1 + 1) * bitZ2 p.2.1 (j.1 + 1)

/-- The `⟦15, 1, 3⟧` quantum Reed–Muller CSS code. -/
def qrm15CSSCode : CSSCode (ZMod 2) (Fin 4) (Fin 10) (Fin 15) where
  hX := qrm15HX
  hZ := qrm15HZ
  comm := by decide

theorem qrm15_xStabilizer_le_zStabilizer :
    qrm15CSSCode.xStabilizer ≤ qrm15CSSCode.zStabilizer := by
  intro v hv
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hv
  rw [CSSCode.zStabilizer_def, Matrix.mem_generatedBy_iff]
  refine ⟨fun r : Fin 10 ↦ if hr : r.1 < 4 then a ⟨r.1, hr⟩ else 0, ?_⟩
  ext j
  change ∑ r : Fin 10, (if hr : r.1 < 4 then a ⟨r.1, hr⟩ else 0) * qrm15HZ r j =
    ∑ r : Fin 4, a r * qrm15HX r j
  let emb : Fin 4 → Fin 10 := Fin.castLE (by omega)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [qrm15HZ, qrm15HX, r.2]
  · intro r _ hr
    have hge : ¬ (r.1 < 4) := fun h ↦
      hr (Finset.mem_image.mpr ⟨⟨r.1, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hge]

private lemma qrm15HX_row_linearIndependent :
    LinearIndependent (ZMod 2) qrm15HX.row := by
  let cols : Fin 4 → Fin 15 := ![0, 1, 3, 7]
  have hsub : Matrix.of (fun r c : Fin 4 ↦ qrm15HX r (cols c)) =
      (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) := by decide
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hi := congrFun ha (cols i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply] at hi
  have hentry : ∀ r : Fin 4, qrm15HX r (cols i) = if r = i then 1 else 0 := by
    intro r
    have h := congrFun (congrFun hsub r) i
    simpa [Matrix.one_apply] using h
  rw [Finset.sum_eq_single i] at hi
  · simpa [hentry i] using hi
  · intro r _ hri; simp [hentry r, hri]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma qrm15HZ_row_linearIndependent :
    LinearIndependent (ZMod 2) qrm15HZ.row := by
  let cols : Fin 10 → Fin 15 := ![0, 1, 3, 7, 2, 4, 8, 5, 9, 11]
  let sub : Matrix (Fin 10) (Fin 10) (ZMod 2) := Matrix.of fun r c ↦ qrm15HZ r (cols c)
  let inv : Matrix (Fin 10) (Fin 10) (ZMod 2) := Matrix.of fun r c ↦
    if r = c then 1
    else if r.1 < 4 ∧ 4 ≤ c.1 then
      let p := qrm15Pairs ⟨c.1 - 4, by omega⟩
      if r.1 = p.1.1 ∨ r.1 = p.2.1 then 1 else 0
    else 0
  have hmul : sub * inv = 1 := by decide
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hvec : a ᵥ* sub = 0 := by
    ext c
    have hc := congrFun ha (cols c)
    simpa [Matrix.vecMul, dotProduct, sub] using hc
  have ha0 : a = 0 := by
    have h1 := congrArg (fun v ↦ v ᵥ* inv) hvec
    rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one] at h1
    exact h1
  intro i; exact congrFun ha0 i

theorem finrank_qrm15_xStabilizer :
    Module.finrank (ZMod 2) qrm15CSSCode.xStabilizer = 4 := by
  rw [CSSCode.xStabilizer_def, Matrix.generatedBy_eq_span_rows]
  change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range qrm15HX.row)) = 4
  simpa using finrank_span_eq_card qrm15HX_row_linearIndependent

theorem finrank_qrm15_zStabilizer :
    Module.finrank (ZMod 2) qrm15CSSCode.zStabilizer = 10 := by
  rw [CSSCode.zStabilizer_def, Matrix.generatedBy_eq_span_rows]
  change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range qrm15HZ.row)) = 10
  simpa using finrank_span_eq_card qrm15HZ_row_linearIndependent

theorem logicalDim_qrm15CSSCode : qrm15CSSCode.logicalDim = 1 := by
  have hdu := Submodule.finrank_add_finrank_euclideanDual qrm15CSSCode.zStabilizer
  rw [qrm15CSSCode.euclideanDual_zStabilizer, finrank_qrm15_zStabilizer,
    Fintype.card_fin] at hdu
  have hx := finrank_qrm15_xStabilizer
  change Module.finrank (ZMod 2) qrm15CSSCode.zCode -
    Module.finrank (ZMod 2) qrm15CSSCode.xStabilizer = 1
  omega

theorem three_le_minDistance_qrm15CSSCode : 3 ≤ qrm15CSSCode.minDistance := by
  have hnzX : ∀ j : Fin 15, ∃ i : Fin 4, qrm15HX i j ≠ 0 := by decide
  have hdistX : ∀ j₁ j₂ : Fin 15, j₁ ≠ j₂ → ∃ i : Fin 4, qrm15HX i j₁ ≠ qrm15HX i j₂ := by
    decide
  have hnzZ : ∀ j : Fin 15, ∃ i : Fin 10, qrm15HZ i j ≠ 0 := by decide
  have hdistZ : ∀ j₁ j₂ : Fin 15, j₁ ≠ j₂ → ∃ i : Fin 10, qrm15HZ i j₁ ≠ qrm15HZ i j₂ := by
    decide
  exact three_le_minDistance_of_distinct_nonzero_cols qrm15CSSCode
    (by rw [logicalDim_qrm15CSSCode]; omega) hnzX hdistX hnzZ hdistZ

/-- **Counterexample to `main.tex:1057` (`prop:no-global-CZ` proof step)**:
On two copies of the `⟦15, 1, 3⟧` quantum Reed–Muller code `qrm15CSSCode`, `globalCZ (ZMod 2) 1`
is a logical operator, yet `π(B₁) ⊆ A₂` (`zStabilizer ⊆ xStabilizer`) fails (`dim 10 > 4`). -/
theorem counterexample_globalCZ_stabilizer_inclusion :
    IsLogicalOp (cssCodespace (twoBlockCSSCode qrm15CSSCode qrm15CSSCode))
      (globalCZ (ZMod 2) (1 : Equiv.Perm (Fin 15))) ∧
    ¬ (∀ b ∈ qrm15CSSCode.zStabilizer,
        b ∘ (1 : Equiv.Perm (Fin 15)) ∈ qrm15CSSCode.xStabilizer) := by
  constructor
  · rw [isLogicalOp_globalCZ_iff]
    exact ⟨fun a ha ↦ qrm15_xStabilizer_le_zStabilizer ha,
      fun a ha ↦ qrm15_xStabilizer_le_zStabilizer ha⟩
  · intro hsub
    have hle : qrm15CSSCode.zStabilizer ≤ qrm15CSSCode.xStabilizer := fun b hb ↦ hsub b hb
    have hfr := Submodule.finrank_mono hle
    rw [finrank_qrm15_xStabilizer, finrank_qrm15_zStabilizer] at hfr
    omega

/-- **Counterexample to `main.tex:1034` (`prop:no-global-cnot` proof step)**:
`qrm15CSSCode` and `qrm15CSSCode.swapXZ` share identical `⟦15, 1, 3⟧` parameters and admit
logical `globalCNOT (ZMod 2) 1`, yet `dim Q₁.xStabilizer = 4 ≠ 10 = dim Q₂.xStabilizer` so `π = 1`
is not a permutation isomorphism between their `X`-stabilizer groups. -/
theorem counterexample_globalCNOT_unequal_stabilizer_dim :
    qrm15CSSCode.logicalDim = qrm15CSSCode.swapXZ.logicalDim ∧
    qrm15CSSCode.minDistance = qrm15CSSCode.swapXZ.minDistance ∧
    3 ≤ qrm15CSSCode.minDistance ∧
    IsLogicalOp (cssCodespace (twoBlockCSSCode qrm15CSSCode qrm15CSSCode.swapXZ))
      (globalCNOT (ZMod 2) (1 : Equiv.Perm (Fin 15))) ∧
    Module.finrank (ZMod 2) qrm15CSSCode.xStabilizer ≠
      Module.finrank (ZMod 2) qrm15CSSCode.swapXZ.xStabilizer ∧
    ¬ IsLinearCodePermIso qrm15CSSCode.xStabilizer qrm15CSSCode.swapXZ.xStabilizer 1 := by
  refine ⟨qrm15CSSCode.logicalDim_swapXZ.symm, qrm15CSSCode.minDistance_swapXZ.symm,
    three_le_minDistance_qrm15CSSCode, ?_, ?_, ?_⟩
  · rw [isLogicalOp_globalCNOT_iff]
    rw [qrm15CSSCode.swapXZ_xStabilizer, qrm15CSSCode.swapXZ_zStabilizer]
    exact ⟨fun a ha ↦ qrm15_xStabilizer_le_zStabilizer ha,
      fun b hb ↦ qrm15_xStabilizer_le_zStabilizer hb⟩
  · rw [qrm15CSSCode.swapXZ_xStabilizer, finrank_qrm15_xStabilizer, finrank_qrm15_zStabilizer]
    omega
  · intro hiso
    have hle : qrm15CSSCode.zStabilizer ≤ qrm15CSSCode.xStabilizer := by
      intro v hv
      exact (hiso v).mpr (by rwa [qrm15CSSCode.swapXZ_xStabilizer])
    have hfr := Submodule.finrank_mono hle
    rw [finrank_qrm15_xStabilizer, finrank_qrm15_zStabilizer] at hfr
    omega

end QuantumReedMuller15

/-! ### 4. The `⟦10, 1, 3⟧` non-splitting no-`P` code and Section 4/5/6 witnesses -/

section CliffordHierarchyWitness

/-- `4 × 10` `X`-stabilizer matrix of the `⟦10, 1, 3⟧` non-splitting, non-self-dual, no-`P` CSS
code `noPCode10`. -/
def noPCode10HX : Matrix (Fin 4) (Fin 10) (ZMod 2) :=
  !![0, 0, 0, 1, 0, 1, 0, 1, 1, 1;
     1, 1, 0, 1, 0, 0, 1, 0, 1, 1;
     0, 1, 1, 0, 0, 1, 1, 0, 1, 0;
     1, 0, 1, 1, 1, 0, 1, 0, 0, 0]

/-- `5 × 10` `Z`-stabilizer matrix of `noPCode10`. -/
def noPCode10HZ : Matrix (Fin 5) (Fin 10) (ZMod 2) :=
  !![1, 0, 0, 0, 0, 0, 1, 0, 1, 1;
     0, 0, 1, 0, 1, 0, 0, 0, 1, 1;
     0, 0, 1, 1, 0, 1, 0, 1, 0, 1;
     0, 1, 0, 0, 1, 1, 1, 1, 1, 1;
     0, 0, 1, 1, 1, 0, 1, 1, 0, 0]

/-- Concrete `⟦10, 1, 3⟧` binary CSS code that is non-splitting, non-self-dual, has distance `≥ 3`,
and admits no non-Pauli `{I, P, PHP}` 1-local Clifford stabilizer-preserving operators. -/
def noPCode10 : CSSCode (ZMod 2) (Fin 4) (Fin 5) (Fin 10) where
  hX := noPCode10HX
  hZ := noPCode10HZ
  comm := by decide

private def noPCode10CX : Matrix (Fin 6) (Fin 10) (ZMod 2) :=
  !![0, 0, 0, 0, 0, 1, 0, 1, 1, 1;
     0, 0, 0, 0, 1, 0, 1, 1, 1, 0;
     0, 0, 0, 1, 0, 0, 1, 1, 1, 1;
     0, 0, 1, 0, 0, 0, 1, 1, 0, 1;
     0, 1, 0, 0, 0, 0, 0, 1, 1, 0;
     1, 0, 0, 0, 0, 0, 1, 0, 1, 1]

private def noPCode10CZ : Matrix (Fin 5) (Fin 10) (ZMod 2) :=
  !![0, 0, 0, 0, 1, 1, 1, 0, 0, 1;
     0, 0, 0, 1, 0, 1, 0, 1, 1, 1;
     0, 0, 1, 0, 0, 0, 1, 0, 0, 1;
     0, 1, 0, 0, 0, 1, 0, 0, 1, 1;
     1, 0, 0, 0, 0, 0, 1, 1, 1, 1]

private lemma noPCode10CX_mem_xCode (j : Fin 6) : noPCode10CX j ∈ noPCode10.xCode := by
  have h : noPCode10HX * noPCode10CXᵀ = 0 := by decide
  rw [CSSCode.xCode_def, Matrix.mem_checkedBy_iff]
  ext i
  have hi := congrFun (congrFun h i) j
  change ∑ x, noPCode10HX i x * noPCode10CX j x = 0
  simpa [Matrix.mul_apply] using hi

private lemma noPCode10CZ_mem_zCode (j : Fin 5) : noPCode10CZ j ∈ noPCode10.zCode := by
  have h : noPCode10HZ * noPCode10CZᵀ = 0 := by decide
  rw [CSSCode.zCode_def, Matrix.mem_checkedBy_iff]
  ext i
  have hi := congrFun (congrFun h i) j
  change ∑ x, noPCode10HZ i x * noPCode10CZ j x = 0
  simpa [Matrix.mul_apply] using hi

theorem logicalDim_noPCode10 : noPCode10.logicalDim = 1 := by
  have hX_li : LinearIndependent (ZMod 2) noPCode10HX.row := by
    let sub : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
      Matrix.of fun r c ↦ noPCode10HX r (![0, 1, 3, 4] c)
    let inv : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
      !![1, 1, 1, 0; 0, 0, 1, 0; 1, 0, 0, 0; 0, 1, 1, 1]
    have hmul : sub * inv = 1 := by decide
    rw [Fintype.linearIndependent_iff]; intro a ha
    have hv : a ᵥ* sub = 0 := by
      ext c; simpa [Matrix.vecMul, dotProduct, sub] using congrFun ha (![0, 1, 3, 4] c)
    have ha0 : a = 0 := by
      have h1 := congrArg (fun v ↦ v ᵥ* inv) hv
      rwa [Matrix.zero_vecMul, Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one] at h1
    intro i; exact congrFun ha0 i
  have hZ_li : LinearIndependent (ZMod 2) noPCode10HZ.row := by
    let sub : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
      Matrix.of fun r c ↦ noPCode10HZ r (![0, 1, 2, 3, 4] c)
    let inv : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
      !![1, 0, 0, 0, 0; 0, 0, 1, 1, 1; 0, 1, 1, 0, 1; 0, 1, 0, 0, 1; 0, 0, 1, 0, 1]
    have hmul : sub * inv = 1 := by decide
    rw [Fintype.linearIndependent_iff]; intro a ha
    have hv : a ᵥ* sub = 0 := by
      ext c; simpa [Matrix.vecMul, dotProduct, sub] using congrFun ha (![0, 1, 2, 3, 4] c)
    have ha0 : a = 0 := by
      have h1 := congrArg (fun v ↦ v ᵥ* inv) hv
      rwa [Matrix.zero_vecMul, Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one] at h1
    intro i; exact congrFun ha0 i
  have hfrX : Module.finrank (ZMod 2) noPCode10.xStabilizer = 4 := by
    rw [CSSCode.xStabilizer_def, Matrix.generatedBy_eq_span_rows]
    change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range noPCode10HX.row)) = 4
    simpa using finrank_span_eq_card hX_li
  have hfrZ : Module.finrank (ZMod 2) noPCode10.zStabilizer = 5 := by
    rw [CSSCode.zStabilizer_def, Matrix.generatedBy_eq_span_rows]
    change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range noPCode10HZ.row)) = 5
    simpa using finrank_span_eq_card hZ_li
  have hdu := Submodule.finrank_add_finrank_euclideanDual noPCode10.zStabilizer
  rw [noPCode10.euclideanDual_zStabilizer, hfrZ, Fintype.card_fin] at hdu
  change Module.finrank (ZMod 2) noPCode10.zCode -
    Module.finrank (ZMod 2) noPCode10.xStabilizer = 1
  omega

theorem three_le_minDistance_noPCode10 : 3 ≤ noPCode10.minDistance := by
  have hnzX : ∀ j : Fin 10, ∃ i : Fin 4, noPCode10HX i j ≠ 0 := by decide
  have hdistX : ∀ j₁ j₂ : Fin 10, j₁ ≠ j₂ → ∃ i : Fin 4, noPCode10HX i j₁ ≠ noPCode10HX i j₂ := by
    decide
  have hnzZ : ∀ j : Fin 10, ∃ i : Fin 5, noPCode10HZ i j ≠ 0 := by decide
  have hdistZ : ∀ j₁ j₂ : Fin 10, j₁ ≠ j₂ → ∃ i : Fin 5, noPCode10HZ i j₁ ≠ noPCode10HZ i j₂ := by
    decide
  exact three_le_minDistance_of_distinct_nonzero_cols noPCode10
    (by rw [logicalDim_noPCode10]; omega) hnzX hdistX hnzZ hdistZ

theorem xStabilizer_ne_zStabilizer_noPCode10 :
    noPCode10.xStabilizer ≠ noPCode10.zStabilizer := by
  intro heq
  have hrow : noPCode10HX 0 ∈ noPCode10.zStabilizer :=
    heq ▸ Matrix.row_mem_generatedBy noPCode10HX 0
  have horth : noPCode10HX 0 ⬝ᵥ noPCode10CZ 1 = 0 := by
    have hmem := noPCode10CZ_mem_zCode 1
    rw [← noPCode10.euclideanDual_zStabilizer, Submodule.mem_euclideanDual] at hmem
    exact hmem _ hrow
  have hne : noPCode10HX 0 ⬝ᵥ noPCode10CZ 1 = 1 := by decide
  rw [hne] at horth
  exact one_ne_zero horth

private lemma dot_hadamard_eq_zero_of_restrict_mem {S : Finset (Fin 10)}
    {C : LinearCode (ZMod 2) (Fin 10)} {a c : Fin 10 → ZMod 2}
    (ha : restrictVec S a ∈ C) (hc : c ∈ C.euclideanDual) :
    (fun j ↦ a j * c j) ⬝ᵥ (fun j ↦ if j ∈ S then (1 : ZMod 2) else 0) = 0 := by
  calc (fun j ↦ a j * c j) ⬝ᵥ (fun j ↦ if j ∈ S then (1 : ZMod 2) else 0)
      = restrictVec S a ⬝ᵥ c := by
        simp only [dotProduct, restrictVec_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j ∈ S <;> simp [hj]
    _ = 0 := (Submodule.mem_euclideanDual.mp hc) _ ha

theorem isNonSplittingCSS_noPCode10 : IsNonSplittingCSS noPCode10 := by
  rw [isNonSplittingCSS_iff]
  intro S hsplit
  let s : Fin 10 → ZMod 2 := fun j ↦ if j ∈ S then 1 else 0
  let eqs : Fin 9 → Fin 4 × Fin 6 :=
    ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 4), (1, 5), (2, 3), (3, 1)]
  let M : Matrix (Fin 10) (Fin 10) (ZMod 2) := Matrix.of fun r j ↦
    if hr : r.1 < 9 then
      let p := eqs ⟨r.1, hr⟩
      noPCode10HX p.1 j * noPCode10CX p.2 j
    else if j = 0 then 1 else 0
  let invM : Matrix (Fin 10) (Fin 10) (ZMod 2) :=
    !![0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
       0, 1, 0, 1, 1, 1, 1, 0, 0, 1;
       0, 1, 0, 1, 0, 0, 1, 1, 0, 1;
       0, 1, 1, 0, 1, 0, 1, 0, 0, 1;
       0, 1, 0, 1, 0, 0, 1, 0, 1, 1;
       1, 1, 0, 0, 1, 0, 1, 0, 0, 1;
       0, 1, 0, 1, 0, 0, 1, 0, 0, 1;
       0, 0, 0, 1, 1, 0, 1, 0, 0, 1;
       0, 1, 0, 1, 1, 0, 1, 0, 0, 1;
       0, 0, 0, 0, 1, 0, 1, 0, 0, 1]
  have hmul : invM * M = 1 := by decide
  have hMs : M.mulVec s = Pi.single 9 (s 0) := by
    ext r
    by_cases hr : r.1 < 9
    · have hr9 : r ≠ 9 := fun h ↦ by subst h; omega
      rw [Pi.single_eq_of_ne hr9]
      let p := eqs ⟨r.1, hr⟩
      have ha : restrictVec S (noPCode10HX p.1) ∈ noPCode10.xStabilizer :=
        hsplit.1 _ (Matrix.row_mem_generatedBy noPCode10HX p.1)
      have hc : noPCode10CX p.2 ∈ noPCode10.xStabilizer.euclideanDual := by
        rw [noPCode10.euclideanDual_xStabilizer]
        exact noPCode10CX_mem_xCode p.2
      have hdot := dot_hadamard_eq_zero_of_restrict_mem ha hc
      change ∑ j : Fin 10, M r j * s j = 0
      simp only [M, Matrix.of_apply, hr, ↓reduceDIte]
      exact hdot
    · have hr9 : r = 9 := Fin.ext (by omega)
      subst hr9
      rw [Pi.single_eq_same]
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply,
        show ¬ ((9 : Fin 10).1 < 9) by omega, ↓reduceDIte]
      rw [Finset.sum_eq_single (0 : Fin 10)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hs_eq : s = fun _ ↦ s 0 := by
    have h1 := congrArg (fun v ↦ invM.mulVec v) hMs
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] at h1
    ext j
    have hj := congrFun h1 j
    have hcol : invM j 9 = 1 := by fin_cases j <;> decide
    rw [hj]
    change ∑ k : Fin 10, invM j k * (Pi.single (9 : Fin 10) (s 0) : Fin 10 → ZMod 2) k = s 0
    rw [Finset.sum_eq_single (9 : Fin 10)]
    · simp [hcol]
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  by_cases h0 : (0 : Fin 10) ∈ S
  · right; ext j
    have hj := congrFun hs_eq j
    simp only [s, h0, ↓reduceIte] at hj
    have hjS : j ∈ S := by
      by_contra hnot; simp [hnot] at hj
    simp [hjS]
  · left; ext j
    have hj := congrFun hs_eq j
    simp only [s, h0, ↓reduceIte] at hj
    have hjS : j ∉ S := by
      intro hin; simp [hin] at hj
    simp [hjS]

theorem noP_noPCode10 :
    ∀ (v : SmallCliffordCircuit (Fin 10)) (c : ℂ) (hc : ‖c‖ = 1) (a b : Fin 10 → ZMod 2),
      (∀ i, v i = .I ∨ v i = .P ∨ v i = .PHP) →
      IsLogicalOp (cssCodespace noPCode10)
        (smulUnitary c hc (compUnitary v.toUnitary (stdQuditPauliUnitary a b))) →
      ∀ i, v i = .I := by
  intro v c hc a b hv hlog
  have hpres := smallClifford_isLogicalOp_imp_preservesUpToPhase noPCode10 v c hc a b hlog
  obtain ⟨hP_stab, _, hPHP_stab, _⟩ := clifford_split_taxonomy_of_preserves noPCode10 hpres
  have hSP_eq : gateSupport v {.P, .HP, .PH, .H} = gateSupport v {.P} := by
    ext i; simp only [mem_gateSupport_iff,
      Finset.mem_insert, Finset.mem_singleton]
    rcases hv i with h | h | h <;> simp [h]
  have hSPHP_eq : gateSupport v {.HP, .PHP, .PH, .H} = gateSupport v {.PHP} := by
    ext i; simp only [mem_gateSupport_iff,
      Finset.mem_insert, Finset.mem_singleton]
    rcases hv i with h | h | h <;> simp [h]
  rw [hSP_eq] at hP_stab
  rw [hSPHP_eq] at hPHP_stab
  have hSP_empty : gateSupport v {.P} = ∅ := by
    let S := gateSupport v {.P}
    let s : Fin 10 → ZMod 2 := fun j ↦ if j ∈ S then 1 else 0
    let pairsP : Fin 10 → Fin 4 × Fin 5 :=
      ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 3), (1, 4), (2, 2), (3, 0)]
    let MP : Matrix (Fin 10) (Fin 10) (ZMod 2) := Matrix.of fun r j ↦
      noPCode10HX (pairsP r).1 j * noPCode10CZ (pairsP r).2 j
    let invP : Matrix (Fin 10) (Fin 10) (ZMod 2) :=
      !![1, 0, 0, 1, 0, 1, 0, 1, 0, 0;
         1, 0, 1, 1, 0, 0, 1, 0, 0, 0;
         0, 0, 1, 0, 0, 1, 0, 0, 1, 0;
         1, 1, 1, 0, 1, 0, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 1, 0, 0, 0, 1;
         1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 1, 0, 0, 0, 0;
         1, 0, 1, 1, 1, 0, 0, 0, 0, 0;
         1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
    have hmul : invP * MP = 1 := by decide
    have hMs : MP.mulVec s = 0 := by
      ext r
      have ha : restrictVec S (noPCode10HX (pairsP r).1) ∈ noPCode10.zStabilizer :=
        hP_stab _ (Matrix.row_mem_generatedBy noPCode10HX (pairsP r).1)
      have hc' : noPCode10CZ (pairsP r).2 ∈ noPCode10.zStabilizer.euclideanDual := by
        rw [noPCode10.euclideanDual_zStabilizer]
        exact noPCode10CZ_mem_zCode (pairsP r).2
      exact dot_hadamard_eq_zero_of_restrict_mem ha hc'
    have hs0 : s = 0 := by
      have h1 := congrArg (fun u ↦ invP.mulVec u) hMs
      rwa [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    ext j; simp only [Finset.notMem_empty, iff_false]
    intro hj
    have hjS : j ∈ S := hj
    have h0 := congrFun hs0 j
    simp only [s, hjS, ↓reduceIte, Pi.zero_apply] at h0
    exact one_ne_zero h0
  have hSPHP_empty : gateSupport v {.PHP} = ∅ := by
    let S := gateSupport v {.PHP}
    let s : Fin 10 → ZMod 2 := fun j ↦ if j ∈ S then 1 else 0
    let pairsPHP : Fin 10 → Fin 5 × Fin 6 :=
      ![(0, 0), (0, 1), (0, 2), (0, 5), (1, 1), (1, 3), (2, 0), (2, 1), (2, 2), (3, 4)]
    let MPHP : Matrix (Fin 10) (Fin 10) (ZMod 2) := Matrix.of fun r j ↦
      noPCode10HZ (pairsPHP r).1 j * noPCode10CX (pairsPHP r).2 j
    let invPHP : Matrix (Fin 10) (Fin 10) (ZMod 2) :=
      !![0, 0, 1, 1, 0, 0, 0, 0, 0, 0;
         1, 1, 1, 0, 0, 0, 0, 1, 0, 1;
         0, 1, 1, 0, 0, 1, 0, 0, 0, 0;
         0, 1, 1, 0, 0, 0, 0, 1, 1, 0;
         1, 1, 1, 0, 1, 0, 0, 0, 0, 0;
         0, 1, 1, 0, 0, 0, 1, 1, 0, 0;
         1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
         1, 1, 1, 0, 0, 0, 0, 0, 0, 0;
         0, 1, 1, 0, 0, 0, 0, 0, 0, 0]
    have hmul : invPHP * MPHP = 1 := by decide
    have hMs : MPHP.mulVec s = 0 := by
      ext r
      have ha : restrictVec S (noPCode10HZ (pairsPHP r).1) ∈ noPCode10.xStabilizer :=
        hPHP_stab _ (Matrix.row_mem_generatedBy noPCode10HZ (pairsPHP r).1)
      have hc' : noPCode10CX (pairsPHP r).2 ∈ noPCode10.xStabilizer.euclideanDual := by
        rw [noPCode10.euclideanDual_xStabilizer]
        exact noPCode10CX_mem_xCode (pairsPHP r).2
      exact dot_hadamard_eq_zero_of_restrict_mem ha hc'
    have hs0 : s = 0 := by
      have h1 := congrArg (fun u ↦ invPHP.mulVec u) hMs
      rwa [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    ext j; simp only [Finset.notMem_empty, iff_false]
    intro hj
    have hjS : j ∈ S := hj
    have h0 := congrFun hs0 j
    simp only [s, hjS, ↓reduceIte, Pi.zero_apply] at h0
    exact one_ne_zero h0
  intro i
  rcases hv i with h | h | h
  · exact h
  · exfalso
    have hi : i ∈ gateSupport v {.P} := by simp [mem_gateSupport_iff, h]
    rw [hSP_empty] at hi; exact Finset.notMem_empty i hi
  · exfalso
    have hi : i ∈ gateSupport v {.PHP} := by simp [mem_gateSupport_iff, h]
    rw [hSPHP_empty] at hi; exact Finset.notMem_empty i hi

/-- **Joint non-vacuity witness for Corollary `cor:P-or-nothing-Clifford-hierarchy` and
Proposition `prop:no-h-cnot`** on the concrete `⟦10, 1, 3⟧` CSS code `noPCode10`. -/
theorem witness_cor_P_or_nothing_clifford_hierarchy :
    noPCode10.logicalDim = 1 ∧
    3 ≤ noPCode10.minDistance ∧
    (∀ m ≥ 2, ∀ C : UnitaryOp (ZMod 2) (Fin 10), IsOneLocal C →
      C ∈ cliffordHierarchy (Fin 10) m → C ∉ cliffordHierarchy (Fin 10) 1 →
      ¬ IsLogicalOp (cssCodespace noPCode10) C) ∧
    (∀ B : CSSLogicalBasis noPCode10,
      ¬ IsPartialAddressable B (oneLocalCliffordSet (Fin 10)) gateH1 ∧
      ¬ IsPartialAddressable B (oneLocalCliffordSet (Fin 10)) gatePH1 ∧
      ¬ IsPartialAddressable B (oneLocalCliffordSet (Fin 10)) gateHP1 ∧
      ¬ IsPartialAddressable B (oneLocalCliffordSet (Fin 10)) gateCNOT) := by
  refine ⟨logicalDim_noPCode10, three_le_minDistance_noPCode10, ?_, ?_⟩
  · exact no_higher_cliffordHierarchy_of_nonSplitting_notSelfDual_noP
      isNonSplittingCSS_noPCode10
      (le_trans (by omega : 2 ≤ 3) three_le_minDistance_noPCode10)
      xStabilizer_ne_zStabilizer_noPCode10
      noP_noPCode10
  · intro B
    obtain ⟨hH, hPH, hHP⟩ := not_partialAddressable_H_PH_HP isNonSplittingCSS_noPCode10 B
    exact ⟨hH, hPH, hHP, not_partialAddressable_CNOT B⟩

/-- **Joint non-vacuity witness for Theorem `thm:logical-permutation-count` (`Permutations.lean`)**
on the `⟦7, 1, 3⟧` Steane code. -/
theorem witness_steane_permutation_bound :
    Nat.card (permLogicalActions steaneCSSCode) ≤
      (Fintype.card (Fin 7)).factorial /
        (max (Module.finrank (ZMod 2) steaneCSSCode.xCode)
          (Module.finrank (ZMod 2) steaneCSSCode.zCode)).factorial :=
  card_permLogicalActions_le steaneCSSCode (by rw [minDistance_steaneCSSCode])

/-- **Joint non-vacuity witness for Algorithms 2–4 (`SplitAlgos.lean`)** on the splitting
`⟦14, 2, 3⟧` code `twoBlockCSSCode steaneCSSCode steaneCSSCode`. -/
theorem witness_twoBlock_steane_decomposition :
    IsSplittingCSS (twoBlockCSSCode steaneCSSCode steaneCSSCode) ∧
    ∃ (blocks : Finset (Finset (Fin 7 ⊕ Fin 7)))
      (hs : ∀ b ∈ blocks, CSSCodeSplitsOn (twoBlockCSSCode steaneCSSCode steaneCSSCode) b),
      (∀ b ∈ blocks, b.Nonempty) ∧
      (∀ b₁ ∈ blocks, ∀ b₂ ∈ blocks, b₁ ≠ b₂ → Disjoint b₁ b₂) ∧
      (∀ i : Fin 7 ⊕ Fin 7, ∃ b ∈ blocks, i ∈ b) ∧
      (∀ (b : Finset (Fin 7 ⊕ Fin 7)) (hb : b ∈ blocks),
        IsNonSplittingCSS
          (restrictCSSCode (twoBlockCSSCode steaneCSSCode steaneCSSCode) b (hs b hb))) ∧
      (∑ b ∈ blocks, b.card = Fintype.card (Fin 7 ⊕ Fin 7)) ∧
      (∑ b ∈ blocks,
        (if hb : b ∈ blocks then
          (restrictCSSCode (twoBlockCSSCode steaneCSSCode steaneCSSCode) b (hs b hb)).logicalDim
        else 0) = (twoBlockCSSCode steaneCSSCode steaneCSSCode).logicalDim) := by
  constructor
  · refine ⟨Finset.univ.image Sum.inl, Finset.univ_nonempty.image _, ?_, ?_⟩
    · intro heq
      have hmem : (Sum.inr (0 : Fin 7) : Fin 7 ⊕ Fin 7) ∈ Finset.univ.image Sum.inl := by
        rw [heq]; exact Finset.mem_univ _
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hmem
      cases h
    · constructor
      · intro a ha
        rw [mem_xStabilizer_twoBlock_iff] at ha ⊢
        refine ⟨?_, ?_⟩
        · convert ha.1 using 1; ext i; simp [restrictVec_apply]
        · convert steaneCSSCode.xStabilizer.zero_mem using 1
          ext i
          have hnot : (Sum.inr i : Fin 7 ⊕ Fin 7) ∉ Finset.univ.image Sum.inl := by
            intro hm; obtain ⟨_, _, h⟩ := Finset.mem_image.mp hm; cases h
          simp [restrictVec_apply, hnot]
      · intro b hb
        rw [mem_zStabilizer_twoBlock_iff] at hb ⊢
        refine ⟨?_, ?_⟩
        · convert hb.1 using 1; ext i; simp [restrictVec_apply]
        · convert steaneCSSCode.zStabilizer.zero_mem using 1
          ext i
          have hnot : (Sum.inr i : Fin 7 ⊕ Fin 7) ∉ Finset.univ.image Sum.inl := by
            intro hm; obtain ⟨_, _, h⟩ := Finset.mem_image.mp hm; cases h
          simp [restrictVec_apply, hnot]
  · exact exists_irreducible_css_decomposition (twoBlockCSSCode steaneCSSCode steaneCSSCode)

end CliffordHierarchyWitness

end

end Papers.arxiv_2502_13889
