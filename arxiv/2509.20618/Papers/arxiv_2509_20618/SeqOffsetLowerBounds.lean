module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Jia, Yury Polyanskiy, Alexander
   Rakhlin, "A Gapped Scale-Sensitive Dimension and Lower Bounds for Offset Rademacher
   Complexity", arXiv:2509.20618 (v1), https://arxiv.org/abs/2509.20618. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20618.OffsetLowerBounds

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Offset Rademacher Lower Bounds (Theorem 2)

Formalization of Theorem 2 (`\label{thm: offset-lower-bound}`, `natarajan.tex:375-379`, proof
Appendix B.3 `L871-942`) for `arXiv:2509.20618v1`:

- **Recursive predictable block-tree construction**: `branchAfterSum` builds depth-`(m + r)`
  `ProbabilityTheory.MistakeTree`s that repeat a query/center `a` for `r` rounds and then branch
  on the running sign sum `0 ≤ acc + ∑ j, rademacherPM (δ j)` into two depth-`m` continuation
  subtrees `tNeg` and `tPos`, while `seqOffsetRademacher_lower_ind` pairs each block with recursive
  continuation subtrees and adaptive leaf padding `f(x₀)`.
- **Finite-`n` Theorem 2**: `seqOffsetRademacher_lower_of_hasSeqRealGappedDimGe` establishes
  `(d : ℝ) / 50 ≤ expectedSeqOffsetRademacher F C μ x` whenever `C ≥ 2`, `α ∈ (0, 2]`,
  `1 ≤ d`, `4 * d / α^2 ≤ n`, `β ≤ α / 20`, and `HasSeqRealGappedDimGe (fun a b ↦ |a - b|) F α β d`.
- **Asymptotic Theorem 2 for all `0 ≤ p`**: `tildeOmegaNat_seqOffsetRademacher_of_enat` and
  `tildeOmegaNat_seqOffsetRademacher` handle both `p = 0` (`tildeOmegaNat_of_large`, depth-1 pair
  positivity, and the `d = 1` block bound) and `0 < p` (`tildeOmegaNat_of_enat_block_bound`).

## Main declarations

- `Papers.arxiv_2509_20618.seqOffsetRademacher_lower_of_hasSeqRealGappedDimGe`
- `Papers.arxiv_2509_20618.tildeOmegaNat_seqOffsetRademacher_of_enat`
- `Papers.arxiv_2509_20618.tildeOmegaNat_seqOffsetRademacher`

## Source correspondence

- `natarajan.tex` (`arXiv:2509.20618v1`):
  `\label{thm: offset-lower-bound}` (`L375-379`, proof Appendix B.3 `L871-942`):
  `seqOffsetRademacher_lower_of_hasSeqRealGappedDimGe`,
  `tildeOmegaNat_seqOffsetRademacher_of_enat`, `tildeOmegaNat_seqOffsetRademacher`.

## Formalization Notes

None for the `0 ≤ p` statement of Theorem 2 (`tildeOmegaNat_seqOffsetRademacher` holds for all
`0 ≤ p`, because the adaptive tree `μ` cancels the padding rounds at each shattered leaf). The
literal global `∀ α > 0` scale quantification in `\tilde{\Omega}` (`natarajan.tex:102, 376`)
collapses for bounded classes at `α > 2`, so `TildeOmegaScale` restricts `α` to `(0, α₀]` with
`α₀ ≤ 2` and uses `log(2 * exp 1 * n / α)` (see `GlobalScaleGuards.lean`); Appendix B.3
typographical index glitches (`natarajan.tex:910, 930`) are corrected directly in the proof.
-/

public section
noncomputable section

namespace Papers.arxiv_2509_20618

open Finset ProbabilityTheory Real Set

/-! ### 1. Predictable Block Trees and Sequential Induction -/

section SeqBlockConstruction

private lemma two_lt_exp_one_seq : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private def branchAfterSum {α : Type*} (a : α) :
    ∀ (r : ℕ) (_acc : ℤ) {m : ℕ} (_tNeg _tPos : MistakeTree α m), MistakeTree α (m + r)
  | 0, acc, _, tNeg, tPos => if 0 ≤ acc then tPos else tNeg
  | r + 1, acc, _, tNeg, tPos =>
    .node a (branchAfterSum a r (acc - 1) tNeg tPos) (branchAfterSum a r (acc + 1) tNeg tPos)

private lemma queryAt_branchAfterSum_lt {α : Type*} (a : α) :
    ∀ (r : ℕ) (acc : ℤ) {m : ℕ} (tNeg tPos : MistakeTree α m)
      (ε : Fin (m + r) → Bool) (t : Fin (m + r)),
      t.1 < r → (branchAfterSum a r acc tNeg tPos).queryAt ε t = a
  | 0, _, _, _, _, _, t, ht => False.elim (Nat.not_lt_zero _ ht)
  | r + 1, acc, m, tNeg, tPos, ε, t, ht => by
    rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨j, rfl⟩
    · simp [branchAfterSum]
    · rw [branchAfterSum, MistakeTree.queryAt_node_succ]
      cases ε 0
      · exact queryAt_branchAfterSum_lt a r (acc - 1) tNeg tPos (fun s ↦ ε s.succ) j
          (by simpa using ht)
      · exact queryAt_branchAfterSum_lt a r (acc + 1) tNeg tPos (fun s ↦ ε s.succ) j
          (by simpa using ht)

private lemma queryAt_branchAfterSum_add {α : Type*} (a : α) :
    ∀ (r : ℕ) (acc : ℤ) {m : ℕ} (tNeg tPos : MistakeTree α m)
      (ε : Fin (m + r) → Bool) (i : Fin m),
      (branchAfterSum a r acc tNeg tPos).queryAt ε ⟨r + i.1, by omega⟩ =
        (if 0 ≤ acc + ∑ j : Fin r, (if ε ⟨j.1, by omega⟩ then (1 : ℤ) else -1)
          then tPos else tNeg).queryAt (fun u : Fin m ↦ ε ⟨r + u.1, by omega⟩) i
  | 0, acc, m, tNeg, tPos, ε, i => by
    simp only [branchAfterSum, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.zero_add]
    have hidx : (⟨i.1, i.isLt⟩ : Fin m) = i := Fin.eta i i.isLt
    have hpath : (fun u : Fin m ↦ ε ⟨u.1, by omega⟩) = ε := by
      ext u; exact congrArg ε (Fin.ext rfl)
    rw [hidx, hpath]
  | r + 1, acc, m, tNeg, tPos, ε, i => by
    have hsucc : (⟨(r + 1) + i.1, by omega⟩ : Fin ((m + r) + 1)) =
        (⟨r + i.1, by omega⟩ : Fin (m + r)).succ := Fin.ext (by dsimp; omega)
    rw [hsucc, branchAfterSum, MistakeTree.queryAt_node_succ]
    have hpath : (fun u : Fin m ↦ (fun s : Fin (m + r) ↦ ε s.succ) ⟨r + u.1, by omega⟩) =
        fun u : Fin m ↦ ε ⟨(r + 1) + u.1, by omega⟩ := by
      ext u; exact congrArg ε (Fin.ext (by dsimp; omega))
    have hsum : ∑ j : Fin (r + 1), (if ε ⟨j.1, by omega⟩ then (1 : ℤ) else -1) =
        (if ε 0 then (1 : ℤ) else -1) +
          ∑ j : Fin r, (if ε ⟨j.1 + 1, by omega⟩ then (1 : ℤ) else -1) := by
      rw [Fin.sum_univ_succ]
      have h0 : (⟨(0 : Fin (r + 1)).1, by omega⟩ : Fin (m + (r + 1))) = 0 := Fin.ext rfl
      rw [h0]
      rfl
    have hsum' :
        (∑ j : Fin r, (if (fun s : Fin (m + r) ↦ ε s.succ) ⟨j.1, by omega⟩
          then (1 : ℤ) else -1)) =
        ∑ j : Fin r, (if ε ⟨j.1 + 1, by omega⟩ then (1 : ℤ) else -1) := rfl
    cases hε0 : ε 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec := queryAt_branchAfterSum_add a r (acc - 1) tNeg tPos (fun s ↦ ε s.succ) i
      rw [hpath, hsum'] at hrec
      change (branchAfterSum a r (acc - 1) tNeg tPos).queryAt (fun s ↦ ε s.succ)
          ⟨r + i.1, by omega⟩ = _
      rw [hrec, hsum, hε0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hacc : acc - 1 + ∑ j : Fin r, (if ε ⟨j.1 + 1, by omega⟩ then (1 : ℤ) else -1) =
          acc + (-1 + ∑ j : Fin r,
            (if ε ⟨j.1 + 1, by omega⟩ then (1 : ℤ) else -1)) := by ring
      simpa using congrArg (fun c ↦ (if 0 ≤ c then tPos else tNeg).queryAt
        (fun u ↦ ε ⟨r + 1 + u.1, by omega⟩) i) hacc
    · simp only [↓reduceIte]
      have hrec := queryAt_branchAfterSum_add a r (acc + 1) tNeg tPos (fun s ↦ ε s.succ) i
      rw [hpath, hsum'] at hrec
      change (branchAfterSum a r (acc + 1) tNeg tPos).queryAt (fun s ↦ ε s.succ)
          ⟨r + i.1, by omega⟩ = _
      rw [hrec, hsum, hε0]
      simp only [↓reduceIte]
      have hacc : acc + 1 + ∑ j : Fin r, (if ε ⟨j.1 + 1, by omega⟩ then (1 : ℤ) else -1) =
          acc + (1 + ∑ j : Fin r,
            (if ε ⟨j.1 + 1, by omega⟩ then (1 : ℤ) else -1)) := by ring
      simpa using congrArg (fun c ↦ (if 0 ≤ c then tPos else tNeg).queryAt
        (fun u ↦ ε ⟨r + 1 + u.1, by omega⟩) i) hacc

private lemma queryAt_branchAfterSum_mem {α : Type*} {a : α} {S : Set α} (ha : a ∈ S)
    {r : ℕ} (acc : ℤ) {m : ℕ} {tNeg tPos : MistakeTree α m}
    (htNeg : ∀ b i, tNeg.queryAt b i ∈ S) (htPos : ∀ b i, tPos.queryAt b i ∈ S)
    (b : Fin (m + r) → Bool) (t : Fin (m + r)) :
    (branchAfterSum a r acc tNeg tPos).queryAt b t ∈ S := by
  by_cases hlt : t.1 < r
  · rw [queryAt_branchAfterSum_lt a r acc tNeg tPos b t hlt]; exact ha
  · have hge : r ≤ t.1 := Nat.le_of_not_lt hlt
    let i : Fin m := ⟨t.1 - r, by omega⟩
    have ht_eq : (⟨r + i.1, by omega⟩ : Fin (m + r)) = t := Fin.ext (by dsimp [i]; omega)
    rw [← ht_eq, queryAt_branchAfterSum_add]
    split_ifs
    · exact htPos _ i
    · exact htNeg _ i

private lemma sum_fin_add_prefix_suffix {k m : ℕ} (g : Fin (m + k) → ℝ) :
    ∑ t : Fin (m + k), g t =
      (∑ j : Fin k, g ⟨j.1, by omega⟩) + ∑ i : Fin m, g ⟨k + i.1, by omega⟩ := by
  let e : Fin k ⊕ Fin m ≃ Fin (m + k) :=
    { toFun := Sum.elim (fun j ↦ ⟨j.1, by omega⟩) (fun i ↦ ⟨k + i.1, by omega⟩)
      invFun := fun t ↦
        if ht : t.1 < k then Sum.inl ⟨t.1, ht⟩ else Sum.inr ⟨t.1 - k, by omega⟩
      left_inv := fun s ↦ by
        rcases s with j | i
        · simp [j.isLt]
        · dsimp; split_ifs with h
          · omega
          · exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      right_inv := fun t ↦ by
        dsimp; split_ifs with ht
        · exact Fin.ext rfl
        · exact Fin.ext (by dsimp; omega) }
  rw [← Fintype.sum_equiv e (fun s ↦ g (e s)) g fun _ ↦ rfl, Fintype.sum_sum_type]
  rfl

private lemma expectedSeqOffsetRademacher_cast {X : Type*} (F : Set (X → ℝ)) (C : ℝ)
    {m n : ℕ} (h : m = n) (μ : MistakeTree ℝ m) (x : MistakeTree X m) :
    expectedSeqOffsetRademacher F C (h ▸ μ) (h ▸ x) = expectedSeqOffsetRademacher F C μ x := by
  subst h; rfl

private lemma queryAt_cast_mem {α : Type*} {S : Set α} {m n : ℕ} (h : m = n)
    {μ : MistakeTree α m} (hμ : ∀ b t, μ.queryAt b t ∈ S) :
    ∀ b t, (h ▸ μ).queryAt b t ∈ S := by
  subst h; exact hμ

private lemma int_radSum_eq_real (k : ℕ) (δ : Fin k → Bool) :
    ((∑ j : Fin k, (if δ j then (1 : ℤ) else -1) : ℤ) : ℝ) =
      ∑ j : Fin k, rademacherPM (δ j) := by
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases δ j <;> simp

private lemma seqOffsetRademacher_lower_ind (d : ℕ) {X : Type*} (x₀ : X) (F : Set (X → ℝ))
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {C α β : ℝ} (hC : 2 ≤ C)
    (hα : 0 < α) (_hα2 : α ≤ 2) (hβ : β ≤ α / 20) (n : ℕ)
    (hbudget : (4 : ℝ) * (d : ℝ) / α ^ 2 ≤ (n : ℝ))
    (hshat : HasSeqRealGappedDimGe (fun a b ↦ |a - b|) F α β d) :
    ∃ (μ : MistakeTree ℝ n) (x : MistakeTree X n),
      (∀ b t, μ.queryAt b t ∈ Set.Icc (-1 : ℝ) 1) ∧
      (d : ℝ) / 50 ≤ expectedSeqOffsetRademacher F C μ x := by
  induction d generalizing F n with
  | zero =>
    obtain ⟨f₀, hf₀⟩ := hasSeqRealGappedDimGe_zero_iff.mp hshat
    refine ⟨tupleMistakeTree fun _ ↦ f₀ x₀, tupleMistakeTree fun _ ↦ x₀,
      fun b t ↦ by rw [queryAt_tupleMistakeTree]; exact hFbdd f₀ hf₀ x₀, ?_⟩
    rw [Nat.cast_zero, zero_div, expectedSeqOffsetRademacher_def]
    refine div_nonneg (Finset.sum_nonneg fun ε _ ↦ ?_) (by positivity)
    have h0 : ∑ t : Fin n, (C * rademacherPM (ε t) *
        (f₀ ((tupleMistakeTree fun _ ↦ x₀).queryAt ε t) -
          (tupleMistakeTree fun _ ↦ f₀ x₀).queryAt ε t) -
        (f₀ ((tupleMistakeTree fun _ ↦ x₀).queryAt ε t) -
          (tupleMistakeTree fun _ ↦ f₀ x₀).queryAt ε t) ^ 2) = 0 := by
      simp
    exact h0 ▸ le_seqOffsetRademacher C _ _ ε hf₀
  | succ d ih =>
    obtain ⟨xRoot, s₀, hs₀I, hs₀α, hL, hR⟩ := hasSeqRealGappedDimGe_succ_iff.mp hshat
    let sLo : ℝ := min s₀.1 s₀.2
    let sHi : ℝ := max s₀.1 s₀.2
    let gap : ℝ := sHi - sLo
    have hsLo_Icc : sLo ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨le_min hs₀I.1.1 hs₀I.2.1, min_le_of_left_le hs₀I.1.2⟩
    have hsHi_Icc : sHi ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨le_max_of_le_left hs₀I.1.1, max_le hs₀I.1.2 hs₀I.2.2⟩
    have hgap_eq : gap = |s₀.2 - s₀.1| := by
      dsimp [gap, sHi, sLo]; rcases le_total s₀.1 s₀.2 with hle | hle
      · rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      · rw [max_eq_left hle, min_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    have hgap_ge : α ≤ gap := hs₀α.trans_eq hgap_eq.symm
    have hgap_le : gap ≤ 2 := by dsimp [gap]; linarith [hsLo_Icc.1, hsHi_Icc.2]
    let muRoot : ℝ := (sLo + sHi) / 2
    have hmuRoot_Icc : muRoot ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by dsimp [muRoot]; linarith [hsLo_Icc.1, hsHi_Icc.1],
       by dsimp [muRoot]; linarith [hsLo_Icc.2, hsHi_Icc.2]⟩
    let k : ℕ := max (Nat.floor (1 / gap ^ 2)) 1
    have hk_props := rademacherBlockLen_bounds hα hgap_ge hgap_le
    have hk_ge1 : 1 ≤ k := hk_props.1
    have hk_le_α : (k : ℝ) ≤ 4 / α ^ 2 := hk_props.2.1
    have hkn : k ≤ n := by
      have h1 : (k : ℝ) ≤ (n : ℝ) := by
        have h4d : (0 : ℝ) ≤ 4 * (d : ℝ) / α ^ 2 := by positivity
        have hstep : 4 / α ^ 2 ≤ 4 * ((d + 1 : ℕ) : ℝ) / α ^ 2 := by
          push_cast
          have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
          have h41 : 4 * (1 : ℝ) / α ^ 2 ≤ 4 * ((d : ℝ) + 1) / α ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (sq_nonneg α)
          simpa using h41
        exact hk_le_α.trans (hstep.trans hbudget)
      exact_mod_cast h1
    let m : ℕ := n - k
    have hm_budget : (4 : ℝ) * (d : ℝ) / α ^ 2 ≤ (m : ℝ) := by
      rw [Nat.cast_sub hkn]
      have hstep : (k : ℝ) + 4 * (d : ℝ) / α ^ 2 ≤ 4 * ((d + 1 : ℕ) : ℝ) / α ^ 2 := by
        push_cast
        have hadd : (k : ℝ) + 4 * (d : ℝ) / α ^ 2 ≤ 4 / α ^ 2 + 4 * (d : ℝ) / α ^ 2 :=
          add_le_add_left hk_le_α _
        linarith [show 4 / α ^ 2 + 4 * (d : ℝ) / α ^ 2 = 4 * ((d : ℝ) + 1) / α ^ 2 by ring]
      linarith
    have hm_k_eq : m + k = n := Nat.sub_add_cancel hkn
    let FNeg : Set (X → ℝ) := {f ∈ F | |f xRoot - sLo| ≤ β}
    let FPos : Set (X → ℝ) := {f ∈ F | |f xRoot - sHi| ≤ β}
    have hFNeg_dim : HasSeqRealGappedDimGe (fun a b ↦ |a - b|) FNeg α β d := by
      rcases le_total s₀.1 s₀.2 with hle | hle
      · simpa [FNeg, sLo, min_eq_left hle] using hL
      · simpa [FNeg, sLo, min_eq_right hle] using hR
    have hFPos_dim : HasSeqRealGappedDimGe (fun a b ↦ |a - b|) FPos α β d := by
      rcases le_total s₀.1 s₀.2 with hle | hle
      · simpa [FPos, sHi, max_eq_right hle] using hR
      · simpa [FPos, sHi, max_eq_left hle] using hL
    have hFNeg_bdd : ∀ f ∈ FNeg, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1 :=
      fun f hf z ↦ hFbdd f hf.1 z
    have hFPos_bdd : ∀ f ∈ FPos, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1 :=
      fun f hf z ↦ hFbdd f hf.1 z
    obtain ⟨μNeg, xNeg, hμNeg_Icc, hNeg_low⟩ :=
      ih FNeg hFNeg_bdd m hm_budget hFNeg_dim
    obtain ⟨μPos, xPos, hμPos_Icc, hPos_low⟩ :=
      ih FPos hFPos_bdd m hm_budget hFPos_dim
    let μ0 : MistakeTree ℝ (m + k) := branchAfterSum muRoot k 0 μNeg μPos
    let x0 : MistakeTree X (m + k) := branchAfterSum xRoot k 0 xNeg xPos
    have hμ0_Icc : ∀ b t, μ0.queryAt b t ∈ Set.Icc (-1 : ℝ) 1 :=
      queryAt_branchAfterSum_mem hmuRoot_Icc 0 hμNeg_Icc hμPos_Icc
    refine ⟨hm_k_eq ▸ μ0, hm_k_eq ▸ x0, queryAt_cast_mem hm_k_eq hμ0_Icc, ?_⟩
    rw [expectedSeqOffsetRademacher_cast F C hm_k_eq μ0 x0, expectedSeqOffsetRademacher_def,
      avg_finBool_eq_prefix_suffix (show k ≤ m + k by omega)]
    have hm_sub : m + k - k = m := Nat.add_sub_cancel m k
    have hFNeg_ne : FNeg.Nonempty := hFNeg_dim.nonempty
    have hFPos_ne : FPos.Nonempty := hFPos_dim.nonempty
    let blockScore : (Fin k → Bool) → ℝ := fun δ ↦ (k : ℝ) *
      (C * |(∑ j : Fin k, rademacherPM (δ j)) / (k : ℝ)| * (9 / 10) * (gap / 2) -
        (121 / 100) * (gap / 2) ^ 2)
    have havg_block : ∀ δ : Fin k → Bool,
        blockScore δ + (d : ℝ) / 50 ≤
          (∑ εTail : Fin (m + k - k) → Bool, seqOffsetRademacher F C μ0 x0
            ((finBoolTwoSplitEquiv (show k ≤ m + k by omega)).symm (δ, εTail))) /
            (2 : ℝ) ^ (m + k - k) := fun δ ↦ by
      let b : Bool := decide (0 ≤ ∑ j : Fin k, (if δ j then (1 : ℤ) else -1))
      let Fb : Set (X → ℝ) := if b then FPos else FNeg
      let μb : MistakeTree ℝ m := if b then μPos else μNeg
      let xb : MistakeTree X m := if b then xPos else xNeg
      have hFb_sub : Fb ⊆ F := fun f hf ↦ by dsimp [Fb] at hf; split_ifs at hf <;> exact hf.1
      have hFb_ne : Fb.Nonempty := by dsimp [Fb]; split_ifs; exacts [hFPos_ne, hFNeg_ne]
      have hFb_low : (d : ℝ) / 50 ≤ expectedSeqOffsetRademacher Fb C μb xb := by
        dsimp [Fb, μb, xb]; split_ifs; exacts [hPos_low, hNeg_low]
      have hpt : ∀ εTail : Fin (m + k - k) → Bool,
          let εTail' : Fin m → Bool := fun i ↦ εTail ⟨i.1, by omega⟩
          blockScore δ + seqOffsetRademacher Fb C μb xb εTail' ≤
            seqOffsetRademacher F C μ0 x0
              ((finBoolTwoSplitEquiv (show k ≤ m + k by omega)).symm (δ, εTail)) := by
        intro εTail εTail'
        let ε := (finBoolTwoSplitEquiv (show k ≤ m + k by omega)).symm (δ, εTail)
        suffices h : seqOffsetRademacher Fb C μb xb εTail' ≤
            seqOffsetRademacher F C μ0 x0 ε - blockScore δ by linarith
        refine (seqOffsetRademacher_le_iff hFb_ne C μb xb εTail' _).mpr fun f hfFb ↦ ?_
        have hfF : f ∈ F := hFb_sub hfFb
        have hsup := le_seqOffsetRademacher C μ0 x0 ε hfF
        rw [sum_fin_add_prefix_suffix] at hsup
        have hpref : ∑ j : Fin k, (C * rademacherPM (ε ⟨j.1, by omega⟩) *
              (f (x0.queryAt ε ⟨j.1, by omega⟩) - μ0.queryAt ε ⟨j.1, by omega⟩) -
              (f (x0.queryAt ε ⟨j.1, by omega⟩) - μ0.queryAt ε ⟨j.1, by omega⟩) ^ 2) =
            ∑ j : Fin k, (C * rademacherPM (δ j) * (f xRoot - muRoot) -
              (f xRoot - muRoot) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hεj : ε ⟨j.1, by omega⟩ = δ j :=
            finBoolTwoSplitEquiv_symm_of_lt _ δ εTail j.isLt
          have hxj : x0.queryAt ε ⟨j.1, by omega⟩ = xRoot :=
            queryAt_branchAfterSum_lt xRoot k 0 xNeg xPos ε _ j.isLt
          have hμj : μ0.queryAt ε ⟨j.1, by omega⟩ = muRoot :=
            queryAt_branchAfterSum_lt muRoot k 0 μNeg μPos ε _ j.isLt
          rw [hεj, hxj, hμj]
        have hsuf : ∑ i : Fin m, (C * rademacherPM (ε ⟨k + i.1, by omega⟩) *
              (f (x0.queryAt ε ⟨k + i.1, by omega⟩) - μ0.queryAt ε ⟨k + i.1, by omega⟩) -
              (f (x0.queryAt ε ⟨k + i.1, by omega⟩) - μ0.queryAt ε ⟨k + i.1, by omega⟩) ^ 2) =
            ∑ i : Fin m, (C * rademacherPM (εTail' i) *
              (f (xb.queryAt εTail' i) - μb.queryAt εTail' i) -
              (f (xb.queryAt εTail' i) - μb.queryAt εTail' i) ^ 2) := by
          have hb_sum : (∑ j : Fin k, if ε ⟨j.1, by omega⟩ then (1 : ℤ) else -1) =
              ∑ j : Fin k, if δ j then (1 : ℤ) else -1 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hεj : ε ⟨j.1, by omega⟩ = δ j :=
              finBoolTwoSplitEquiv_symm_of_lt _ δ εTail j.isLt
            rw [hεj]
          have hpath : (fun u : Fin m ↦ ε ⟨k + u.1, by omega⟩) = εTail' := by
            ext u
            dsimp [ε, εTail']
            rw [finBoolTwoSplitEquiv_symm_of_le _ δ εTail (Nat.le_add_right k u.1)]
            exact congrArg εTail (Fin.ext (by dsimp; omega))
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hεi : ε ⟨k + i.1, by omega⟩ = εTail' i := by
            dsimp [ε, εTail']
            rw [finBoolTwoSplitEquiv_symm_of_le _ δ εTail (Nat.le_add_right k i.1)]
            exact congrArg εTail (Fin.ext (by dsimp; omega))
          have hxi : x0.queryAt ε ⟨k + i.1, by omega⟩ = xb.queryAt εTail' i := by
            dsimp [x0, xb, b]
            rw [queryAt_branchAfterSum_add, zero_add, hb_sum, hpath]
            by_cases hcond : 0 ≤ ∑ j : Fin k, (if δ j then (1 : ℤ) else -1)
            · simp [hcond]
            · simp [hcond]
          have hμi : μ0.queryAt ε ⟨k + i.1, by omega⟩ = μb.queryAt εTail' i := by
            dsimp [μ0, μb, b]
            rw [queryAt_branchAfterSum_add, zero_add, hb_sum, hpath]
            by_cases hcond : 0 ≤ ∑ j : Fin k, (if δ j then (1 : ℤ) else -1)
            · simp [hcond]
            · simp [hcond]
          rw [hεi, hxi, hμi]
        have hb_real : (if 0 ≤ (∑ j : Fin k, rademacherPM (δ j)) / (k : ℝ) then sHi else sLo) =
            if b then sHi else sLo := by
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_ge1
          have hiff : 0 ≤ (∑ j : Fin k, rademacherPM (δ j)) / (k : ℝ) ↔
              0 ≤ ∑ j : Fin k, (if δ j then (1 : ℤ) else -1) := by
            rw [div_nonneg_iff]
            constructor
            · rintro (⟨hnum, _⟩ | ⟨_, hden⟩)
              · rw [← int_radSum_eq_real] at hnum; exact_mod_cast hnum
              · linarith
            · intro hint
              left
              exact ⟨by rw [← int_radSum_eq_real]; exact_mod_cast hint, hk_pos.le⟩
          by_cases hcond : 0 ≤ ∑ j : Fin k, (if δ j then (1 : ℤ) else -1)
          · have hb_t : b = true := decide_eq_true hcond
            rw [hb_t, ite_eq_left_iff.mpr fun h ↦ False.elim (h (hiff.mpr hcond)),
              ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
          · have hb_f : b = false := decide_eq_false hcond
            rw [hb_f, ite_eq_right_iff.mpr fun h ↦ False.elim (hcond (hiff.mp h)),
              ite_eq_right_iff.mpr fun h ↦ False.elim (Bool.false_ne_true h)]
        have hclose : |f xRoot -
            (if 0 ≤ (∑ j : Fin k, rademacherPM (δ j)) / (k : ℝ) then sHi else sLo)| ≤ β := by
          rw [hb_real]
          dsimp [Fb] at hfFb
          cases hb_eq : b
          · rw [hb_eq] at hfFb; exact hfFb.2
          · rw [hb_eq] at hfFb; exact hfFb.2
        have hβ_gap : β ≤ gap / 20 := hβ.trans (by linarith)
        have hblk_pt := rademacherBlock_pointwise_lower (show 0 ≤ C by linarith [hC])
          (lt_of_lt_of_le hα hgap_ge) hβ_gap rfl rfl hk_ge1 δ hclose
        rw [hpref, hsuf] at hsup
        dsimp [blockScore]
        linarith
      let eTail : (Fin (m + k - k) → Bool) ≃ (Fin m → Bool) :=
        Equiv.piCongrLeft' (fun _ ↦ Bool) (finCongr hm_sub)
      have hsum_tail :
          (∑ εTail : Fin (m + k - k) → Bool, seqOffsetRademacher Fb C μb xb
            (fun i ↦ εTail ⟨i.1, by omega⟩)) / (2 : ℝ) ^ (m + k - k) =
            expectedSeqOffsetRademacher Fb C μb xb := by
        rw [expectedSeqOffsetRademacher_def]
        have heq_num : (∑ εTail : Fin (m + k - k) → Bool, seqOffsetRademacher Fb C μb xb
            (fun i ↦ εTail ⟨i.1, by omega⟩)) =
            ∑ εTail' : Fin m → Bool, seqOffsetRademacher Fb C μb xb εTail' :=
          Fintype.sum_equiv eTail
            (fun εTail ↦ seqOffsetRademacher Fb C μb xb (fun i ↦ εTail ⟨i.1, by omega⟩))
            (fun εTail' ↦ seqOffsetRademacher Fb C μb xb εTail') fun _ ↦ rfl
        rw [heq_num, hm_sub]
      have hsum_add : blockScore δ + (d : ℝ) / 50 ≤
          (∑ εTail : Fin (m + k - k) → Bool,
            (blockScore δ + seqOffsetRademacher Fb C μb xb
              (fun i ↦ εTail ⟨i.1, by omega⟩))) / (2 : ℝ) ^ (m + k - k) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          add_div, mul_div_cancel_left₀ _ (by positivity), hsum_tail]
        exact add_le_add_right hFb_low _
      exact hsum_add.trans (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun εTail _ ↦ hpt εTail) (by positivity))
    have hdrift : (1 : ℝ) / 50 ≤ (∑ δ : Fin k → Bool, blockScore δ) / (2 : ℝ) ^ k :=
      rademacherBlock_avg_drift hC hk_ge1 hk_props.2.2.2.2.1 hk_props.2.2.2.2.2
    have hfinal : ((d + 1 : ℕ) : ℝ) / 50 ≤
        (∑ δ : Fin k → Bool, (blockScore δ + (d : ℝ) / 50)) / (2 : ℝ) ^ k := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        add_div, mul_div_cancel_left₀ _ (by positivity)]
      push_cast; linarith
    exact hfinal.trans (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun δ _ ↦ havg_block δ) (by positivity))

/-- **Finite-Sample Sequential Offset Lower Bound**: if `F ⊆ [-1, 1]^X`, `C ≥ 2`, `α ∈ (0, 2]`,
`1 ≤ d`, `β ≤ α / 20`, `4 * d / α^2 ≤ n`, and
`HasSeqRealGappedDimGe (fun a b ↦ |a - b|) F α β d`, then there exist depth-`n` trees `μ` in
`[-1, 1]` and `x` in `X` with `(d : ℝ) / 50 ≤ expectedSeqOffsetRademacher F C μ x`. -/
theorem seqOffsetRademacher_lower_of_hasSeqRealGappedDimGe {X : Type*} {F : Set (X → ℝ)}
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {C α β : ℝ} (hC : 2 ≤ C)
    (hα : 0 < α) (hα2 : α ≤ 2) {d n : ℕ} (hd : 1 ≤ d) (hβ : β ≤ α / 20)
    (hbudget : (4 : ℝ) * (d : ℝ) / α ^ 2 ≤ (n : ℝ))
    (hshat : HasSeqRealGappedDimGe (fun a b ↦ |a - b|) F α β d) :
    ∃ (μ : MistakeTree ℝ n) (x : MistakeTree X n),
      (∀ b t, μ.queryAt b t ∈ Set.Icc (-1 : ℝ) 1) ∧
      (d : ℝ) / 50 ≤ expectedSeqOffsetRademacher F C μ x := by
  obtain ⟨x_tree, _⟩ := hasSeqRealGappedDimGe_iff.mp hshat
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  cases x_tree with
  | node x₀ _ _ =>
    exact seqOffsetRademacher_lower_ind (k + 1) x₀ F hFbdd hC hα hα2 hβ n hbudget hshat

/-- **Asymptotic Sequential Offset Lower Bound (`ENat`-Witness Form for `0 ≤ p`)**: for
`F ⊆ [-1, 1]^X`, `C ≥ 2`, and `0 ≤ p`, if there exist `α₀ ∈ (0, 2]` and `c, r > 0` such that for
all `1 ≤ n` and `α ∈ (0, α₀]` with `α ^ (-p) ≤ n` there is `d : ℕ` satisfying
`c * α ^ (-p) / (Real.log (2 * Real.exp 1 * n / α)) ^ r ≤ d` and
`(d : ℕ∞) ≤ seqRealGappedDim (fun a b ↦ |a - b|) F α (α / 20)`, then the supremum of
`expectedSeqOffsetRademacher F C μ x` over depth-`n` trees `x` in `X` and `μ` in `[-1, 1]` is
`TildeOmegaNat · (p / (p + 2))`. -/
theorem tildeOmegaNat_seqOffsetRademacher_of_enat {X : Type*} {F : Set (X → ℝ)}
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {C p : ℝ} (hC : 2 ≤ C) (hp : 0 ≤ p)
    (hdim : ∃ α₀ ∈ Set.Ioc (0 : ℝ) 2, ∃ c > 0, ∃ r > (0 : ℝ),
      ∀ n : ℕ, 1 ≤ n → ∀ α ∈ Set.Ioc (0 : ℝ) α₀, α ^ (-p) ≤ (n : ℝ) →
        ∃ d : ℕ, c * α ^ (-p) / (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r ≤ (d : ℝ) ∧
          (d : ℕ∞) ≤ seqRealGappedDim (fun a b ↦ |a - b|) F α (α / 20)) :
    TildeOmegaNat (fun n ↦ sSup { v : ℝ | ∃ (x : MistakeTree X n) (μ : MistakeTree ℝ n),
      (∀ b t, μ.queryAt b t ∈ Set.Icc (-1 : ℝ) 1) ∧ v = expectedSeqOffsetRademacher F C μ x })
      (p / (p + 2)) := by
  obtain ⟨α₀, ⟨hα₀_pos, hα₀_le2⟩, c₁, hc₁, r₁, hr₁, hdim_spec⟩ := hdim
  let G : ℕ → ℝ := fun n ↦ sSup { v : ℝ | ∃ (x : MistakeTree X n) (μ : MistakeTree ℝ n),
    (∀ b t, μ.queryAt b t ∈ Set.Icc (-1 : ℝ) 1) ∧ v = expectedSeqOffsetRademacher F C μ x }
  let n₁ : ℕ := Nat.ceil (α₀ ^ (-p)) + 1
  have hn₁ : 1 ≤ n₁ := by omega
  obtain ⟨d₁, hd₁_lo, hd₁_dim⟩ := hdim_spec n₁ hn₁ α₀ ⟨hα₀_pos, le_rfl⟩
    ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  have hlog_pos : 0 < Real.log (2 * Real.exp 1 * (n₁ : ℝ) / α₀) := by
    have hexp2 := two_lt_exp_one_seq
    have hn1R : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
    exact Real.log_pos ((lt_div_iff₀ hα₀_pos).mpr (by nlinarith))
  have hd₁_posR : (0 : ℝ) < d₁ := lt_of_lt_of_le (by positivity) hd₁_lo
  have hd₁_pos : 1 ≤ d₁ := by
    by_contra hlt; have h0 : d₁ = 0 := by omega
    rw [h0, Nat.cast_zero] at hd₁_posR; exact lt_irrefl _ hd₁_posR
  have hshat₁ : HasSeqRealGappedDimGe (fun a b ↦ |a - b|) F α₀ (α₀ / 20) 1 :=
    (natCast_le_seqRealGappedDim_iff le_rfl).mp ((Nat.cast_le.mpr hd₁_pos).trans hd₁_dim)
  have hpair : ∃ (f₀ f₁ : X → ℝ) (x₀ : X) (δ : ℝ),
      f₀ ∈ F ∧ f₁ ∈ F ∧ 0 < δ ∧ δ ≤ |f₁ x₀ - f₀ x₀| := by
    obtain ⟨x₁, hx₁⟩ := hasSeqRealGappedDimGe_iff.mp hshat₁
    cases x₁ with
    | node x₀ _ _ =>
      obtain ⟨s₀, hs₀I, hs₀α, hL, hR⟩ := seqRealGappedShatters_node.mp hx₁
      obtain ⟨f₀, hf₀⟩ := hL.nonempty
      obtain ⟨f₁, hf₁⟩ := hR.nonempty
      have h0 : |f₀ x₀ - s₀.1| ≤ α₀ / 20 := (Set.mem_sep_iff.mp hf₀).2
      have h1 : |f₁ x₀ - s₀.2| ≤ α₀ / 20 := (Set.mem_sep_iff.mp hf₁).2
      have htri : |s₀.2 - s₀.1| ≤ |f₁ x₀ - s₀.2| + |f₁ x₀ - f₀ x₀| + |f₀ x₀ - s₀.1| := by
        rw [abs_sub_comm (f₁ x₀) s₀.2]
        have h12 := abs_sub_le s₀.2 (f₁ x₀) (f₀ x₀)
        have h23 := abs_sub_le s₀.2 (f₀ x₀) s₀.1
        linarith
      exact ⟨f₀, f₁, x₀, α₀ / 2, (Set.mem_sep_iff.mp hf₀).1, (Set.mem_sep_iff.mp hf₁).1,
        by positivity, by linarith⟩
  obtain ⟨f₀, f₁, x₀, δ, hf₀, hf₁, hδ, hgap⟩ := hpair
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < G n := fun n hn ↦ by
    obtain ⟨μ, x, hμ, hpos⟩ :=
      expectedSeqOffsetRademacher_pos_of_pair hFbdd hC hn hf₀ hf₁ hδ hgap
    exact lt_of_lt_of_le hpos
      (le_csSup (bddAbove_expectedSeqOffsetRademacher_set F C n) ⟨x, μ, hμ, rfl⟩)
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · let n₀ : ℕ := Nat.ceil ((4 : ℝ) / α₀ ^ 2) + 1
    rw [zero_div]
    refine tildeOmegaNat_of_large (n₀ := n₀) (fun n hn _ ↦ hpos n hn)
      (by norm_num : (0 : ℝ) < 1 / 50) zero_lt_one fun n hn ↦ ?_
    have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ n₀) hn
    have h1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hlog1 : 1 ≤ Real.log (Real.exp 1 * (n : ℝ)) := by
      have hexp_le : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) :=
        le_mul_of_one_le_right (Real.exp_pos 1).le h1R
      linarith [Real.log_exp (1 : ℝ), Real.log_le_log (Real.exp_pos 1) hexp_le]
    have hbudget : (4 : ℝ) * ((1 : ℕ) : ℝ) / α₀ ^ 2 ≤ (n : ℝ) := by
      have hceil : (4 : ℝ) / α₀ ^ 2 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hn)
      simpa using hceil
    obtain ⟨μ, x, hμ, hlow⟩ := seqOffsetRademacher_lower_of_hasSeqRealGappedDimGe hFbdd
      hC hα₀_pos hα₀_le2 le_rfl le_rfl hbudget hshat₁
    have hlow' : (1 : ℝ) / 50 ≤ expectedSeqOffsetRademacher F C μ x := by simpa using hlow
    have hGn : (1 : ℝ) / 50 ≤ G n := hlow'.trans
      (le_csSup (bddAbove_expectedSeqOffsetRademacher_set F C n) ⟨x, μ, hμ, rfl⟩)
    have hdiv : ((1 : ℝ) / 50) * (n : ℝ) ^ (0 : ℝ) / (Real.log (Real.exp 1 * (n : ℝ))) ^ (1 : ℝ) ≤
        1 / 50 := by
      rw [Real.rpow_zero, Real.rpow_one, mul_one]
      exact div_le_self (by norm_num) hlog1
    exact hdiv.trans hGn
  · refine tildeOmegaNat_of_enat_block_bound G
      (fun α _ ↦ seqRealGappedDim (fun a b ↦ |a - b|) F α (α / 20)) hp_pos hpos
      ⟨α₀, ⟨hα₀_pos, hα₀_le2⟩, c₁, hc₁, r₁, hr₁, hdim_spec⟩
      fun α hα d n hd _ hbudget hdim_d ↦ ?_
    have hshat_d := (natCast_le_seqRealGappedDim_iff hd).mp hdim_d
    obtain ⟨μ, x, hμ, hlow⟩ := seqOffsetRademacher_lower_of_hasSeqRealGappedDimGe hFbdd
      hC hα.1 hα.2 hd le_rfl hbudget hshat_d
    have hweak : ((d : ℝ) - 1) / 50 - 4 ≤ (d : ℝ) / 50 := by linarith
    exact hweak.trans (hlow.trans
      (le_csSup (bddAbove_expectedSeqOffsetRademacher_set F C n) ⟨x, μ, hμ, rfl⟩))

/-- **Asymptotic Sequential Offset Lower Bound (`TildeOmegaScale` Form for `0 ≤ p`)**: for all
`0 ≤ p`, `C ≥ 2`, and `F ⊆ [-1, 1]^X`, if
`(seqRealGappedDim (fun a b ↦ |a - b|) F α (α / 20)).toNat` is `TildeOmegaScale · p`, then the
supremum of `expectedSeqOffsetRademacher F C μ x` over depth-`n` trees `x` in `X` and `μ` in
`[-1, 1]` is `TildeOmegaNat · (p / (p + 2))`. -/
theorem tildeOmegaNat_seqOffsetRademacher {X : Type*} {F : Set (X → ℝ)}
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {C p : ℝ} (hC : 2 ≤ C) (hp : 0 ≤ p)
    (hdim : TildeOmegaScale (fun α _ ↦
      ((seqRealGappedDim (fun a b ↦ |a - b|) F α (α / 20)).toNat : ℝ)) p) :
    TildeOmegaNat (fun n ↦ sSup { v : ℝ | ∃ (x : MistakeTree X n) (μ : MistakeTree ℝ n),
      (∀ b t, μ.queryAt b t ∈ Set.Icc (-1 : ℝ) 1) ∧ v = expectedSeqOffsetRademacher F C μ x })
      (p / (p + 2)) := by
  obtain ⟨α₀, hα₀, c, hc, r, hr, hspec⟩ := tildeOmegaScale_iff.mp hdim
  refine tildeOmegaNat_seqOffsetRademacher_of_enat hFbdd hC hp ⟨α₀, hα₀, c, hc, r, hr, ?_⟩
  intro n hn α hα _
  exact ⟨(seqRealGappedDim (fun a b ↦ |a - b|) F α (α / 20)).toNat,
    hspec n hn α hα, ENat.natCast_toNat_le_self _⟩

end SeqBlockConstruction

end Papers.arxiv_2509_20618
