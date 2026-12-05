module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamika Singh, Abhay Kumar Singh, Eitan
   Yaakobi, "Function-Correcting Codes for b-Symbol Read Channels", arXiv:2503.12894 (v1),
   https://arxiv.org/abs/2503.12894. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2503_12894.Basic
public import Papers.arxiv_2503_12894.Defs
public import Papers.arxiv_2503_12894.FunctionBounds
public import Papers.arxiv_2503_12894.ThreeSymbolBall

/-!
# $b$-Symbol Weight Distribution Functions, Redundancy Comparison & Binary Graph Examples
(`arXiv:2503.12894v1`, Sections 7–8 & Figures 2–3)

This module formalizes Sections 7–8 and the explicit binary graph witnesses in Figures 2–3 of
Anamika Singh, Abhay Kumar Singh, and Eitan Yaakobi, *"Function-Correcting Codes for $b$-Symbol
Read Channels"* (`arXiv:2503.12894v1`), inside `namespace Papers.«arxiv-2503.12894»`.

## Main declarations

* `bSymbolWeightDist`: the $b$-symbol weight distribution step function
  `Δ_b^T(x) = ⌊wt_b(x) / T⌋` (Section 7).
* `smod`, `weightDistCodeword`, `weightDistRedundancy`, `weightDistEncoder`: explicit
  construction of function-correcting $b$-symbol codes for `Δ_b^T` (Construction 7.1).
* `bSymbolDist_mkSystematicEncoder_ge_left`: monotonicity of $b$-symbol distance under systematic
  redundancy extension.
* `lem_7_1`, `cor_7_1_upper`, `cor_7_1`, `cor_7_1_nat`, `cor_7_1_counterexample_T_eq_k_add_one`:
  correctness of Construction 7.1 (Lemma 7.1), unconditional upper bound
  `r_b^{Δ_b^T}(k, t) ≤ 2 * t`, two-sided bounds `2 * (t - b + 1) ≤ r_b^{Δ_b^T}(k, t) ≤ 2 * t`
  when `T ≤ k` (Corollary 7.1), and the `T = k + 1` single-step counterexample at
  `(b, k, t, T) = (3, 6, 3, 7)`.
* `sec8_singleton_redundancy_lower`, `sec8_spherePacking_product_le`,
  `sec8_comparison_when_dvd`, `sec8_comparison_general`, `sec8_comparison_counterexample_not_dvd`:
  classical vs. function-correcting $b$-symbol code redundancy comparison and `b ∤ t`
  counterexample (Section 8).
* `fig_2_function`, `fig_2_isIndepSet`, `fig_2_ncard`, `fig_3_isIndepSet`, `fig_3_ncard`:
  verified size-16 independent sets in `functionDepGraph` for `(k, t, r, b, q) = (4, 2, 2, 3, 2)`
  (Figures 2–3).
-/

public section

namespace Papers.arxiv_2503_12894

open Finset

/-! ### 1. $b$-Symbol Weight Distribution Functions & Construction 7.1 (Section 7) -/

section WeightDistribution

/-- **Section 7 Definition**: The $b$-symbol weight distribution step function
`Δ_b^T(x) = ⌊wt_b(x) / T⌋` on `Fin k → α`. -/
def bSymbolWeightDist (b k T : ℕ) {α : Type*} [Zero α] [DecidableEq α] (x : Fin k → α) : ℕ :=
  TauCeti.bSymbolWeight b x / T

theorem bSymbolWeightDist_def (b k T : ℕ) {α : Type*} [Zero α] [DecidableEq α] (x : Fin k → α) :
    bSymbolWeightDist b k T x = TauCeti.bSymbolWeight b x / T := by
  simp [bSymbolWeightDist]

/-- **Sections 6–7 Shifted Modulo (`smod`)**: `c smod d = ((c - 1) mod d) + 1`. -/
def smod (c d : ℕ) : ℕ :=
  (c - 1) % d + 1

theorem smod_def (c d : ℕ) : smod c d = (c - 1) % d + 1 := by
  simp [smod]

theorem smod_mul_add_succ (m w T : ℕ) (hw : w < T) :
    smod (m * T + w + 1) T = w + 1 := by
  rw [smod_def, Nat.add_sub_cancel, Nat.mul_add_mod_of_lt hw]

/-- **Construction 7.1 (Redundancy Codewords)**: For `1 ≤ i ≤ T`, `weightDistCodeword t a i`
is `(a^{i-1} 0^{2t - i + 1})` when `1 ≤ i ≤ 2t + 1` and `(a^{2t})` when `2t + 2 ≤ i ≤ T`. -/
def weightDistCodeword (t : ℕ) {α : Type*} [Field α] (a : α) (i : ℕ) : Fin (2 * t) → α :=
  fun j ↦ if j.1 + 1 < i then a else 0

theorem weightDistCodeword_apply (t : ℕ) {α : Type*} [Field α] (a : α) (i : ℕ)
    (j : Fin (2 * t)) :
    weightDistCodeword t a i j = if j.1 + 1 < i then a else 0 := by
  simp [weightDistCodeword]

/-- **Construction 7.1 (Redundancy Map)**: Assigns `p_{(wt_b(x) + 1) smod T} ∈ F^{2t}` to `x`. -/
def weightDistRedundancy (b k t T : ℕ) {α : Type*} [Field α] [DecidableEq α]
    (a : α) (x : Fin k → α) : Fin (2 * t) → α :=
  weightDistCodeword t a (smod (TauCeti.bSymbolWeight b x + 1) T)

/-- **Construction 7.1 (Encoder)**: Systematic encoder `Enc_f(x) = (x, p_{(wt_b(x)+1) smod T})`. -/
def weightDistEncoder (b k t T : ℕ) {α : Type*} [Field α] [DecidableEq α]
    (a : α) (x : Fin k → α) : Fin (k + 2 * t) → α :=
  TauCeti.mkSystematicEncoder (weightDistRedundancy b k t T a) x

private lemma shift_pow_val {m : ℕ} [NeZero m] (idx : Fin m) (s : ℕ) :
    (((TauCeti.cyclicShiftPerm m) ^ s) idx).1 = (idx.1 + s) % m := by
  induction s with
  | zero => simp [Nat.mod_eq_of_lt idx.2]
  | succ s ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih,
      Nat.mod_add_mod, Nat.add_assoc]

/-- Appending one coordinate at the end cannot decrease $b$-symbol distance when `b ≤ m`. -/
private theorem bSymbolDist_snoc_ge {b m : ℕ} {α : Type*} [DecidableEq α]
    (hb1 : 1 ≤ b) (hbm : b ≤ m) (u v : Fin m → α) (a c : α) :
    TauCeti.bSymbolDist b u v ≤
      TauCeti.bSymbolDist b (Fin.snoc (α := fun _ ↦ α) u a) (Fin.snoc (α := fun _ ↦ α) v c) := by
  have : NeZero m := ⟨by omega⟩
  let S_m := Finset.univ.filter fun i : Fin m ↦
    TauCeti.bSymbolRead b m u i ≠ TauCeti.bSymbolRead b m v i
  let S_m1 := Finset.univ.filter fun i : Fin (m + 1) ↦
    TauCeti.bSymbolRead b (m + 1) (Fin.snoc (α := fun _ ↦ α) u a) i ≠
      TauCeti.bSymbolRead b (m + 1) (Fin.snoc (α := fun _ ↦ α) v c) i
  have hcast_mem : ∀ i : Fin m, i.1 + b ≤ m → i ∈ S_m → i.castSucc ∈ S_m1 := by
    intro i hib hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ (Finset.mem_filter.mp hi).2 ?_⟩
    ext r
    have hr := congrFun heq r
    rw [TauCeti.bSymbolRead_apply, TauCeti.bSymbolRead_apply] at hr ⊢
    have hlt_m : i.1 + r.1 < m := by have := r.2; omega
    have hidx1 : (((TauCeti.cyclicShiftPerm (m + 1)) ^ r.1) i.castSucc).1 = i.1 + r.1 := by
      rw [shift_pow_val, Fin.val_castSucc]
      exact Nat.mod_eq_of_lt (by omega)
    have hidx0 : (((TauCeti.cyclicShiftPerm m) ^ r.1) i).1 = i.1 + r.1 := by
      rw [shift_pow_val]
      exact Nat.mod_eq_of_lt hlt_m
    have hsnoc_u :
        Fin.snoc (α := fun _ ↦ α) u a (((TauCeti.cyclicShiftPerm (m + 1)) ^ r.1) i.castSucc) =
          u (((TauCeti.cyclicShiftPerm m) ^ r.1) i) := by
      have heq_f : ((TauCeti.cyclicShiftPerm (m + 1)) ^ r.1) i.castSucc =
          (⟨i.1 + r.1, hlt_m⟩ : Fin m).castSucc := Fin.ext hidx1
      rw [heq_f, Fin.snoc_castSucc]
      congr 1
      exact Fin.ext hidx0.symm
    have hsnoc_v :
        Fin.snoc (α := fun _ ↦ α) v c (((TauCeti.cyclicShiftPerm (m + 1)) ^ r.1) i.castSucc) =
          v (((TauCeti.cyclicShiftPerm m) ^ r.1) i) := by
      have heq_f : ((TauCeti.cyclicShiftPerm (m + 1)) ^ r.1) i.castSucc =
          (⟨i.1 + r.1, hlt_m⟩ : Fin m).castSucc := Fin.ext hidx1
      rw [heq_f, Fin.snoc_castSucc]
      congr 1
      exact Fin.ext hidx0.symm
    rwa [hsnoc_u, hsnoc_v] at hr
  let W_m := S_m.filter fun i : Fin m ↦ m < i.1 + b
  let W_m1 := S_m1.filter fun i : Fin (m + 1) ↦ m < i.1 + b
  have hW_le : W_m.card ≤ W_m1.card := by
    by_cases hac : a = c
    · have hunique : ∀ j₁ ∈ W_m, ∀ j₂ ∈ W_m,
          j₁.castSucc ∉ W_m1 → j₂.castSucc ∉ W_m1 → j₁ = j₂ := by
        intro j₁ hj₁ j₂ hj₂ h1 h2
        have hstep (j : Fin m) (hj : j ∈ W_m) (hn : j.castSucc ∉ W_m1) :
            u ⟨j.1 + b - 1 - m, by have := j.2; have := (Finset.mem_filter.mp hj).2; omega⟩ ≠
            v ⟨j.1 + b - 1 - m, by have := j.2; have := (Finset.mem_filter.mp hj).2; omega⟩ ∧
            ∀ d : ℕ, (hd : d < j.1 + b - 1 - m) →
              u ⟨d, by have := j.2; have := (Finset.mem_filter.mp hj).2; omega⟩ =
              v ⟨d, by have := j.2; have := (Finset.mem_filter.mp hj).2; omega⟩ := by
          have hjS : j ∈ S_m := (Finset.mem_filter.mp hj).1
          have hjb : m < j.1 + b := (Finset.mem_filter.mp hj).2
          have heq_m1 :
              TauCeti.bSymbolRead b (m + 1) (Fin.snoc (α := fun _ ↦ α) u a) j.castSucc =
                TauCeti.bSymbolRead b (m + 1) (Fin.snoc (α := fun _ ↦ α) v c) j.castSucc := by
            by_contra hne
            exact hn (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, hjb⟩)
          have hagree_range : ∀ r : Fin b,
              Fin.snoc (α := fun _ ↦ α) u a
                  (((TauCeti.cyclicShiftPerm (m + 1)) ^ r.1) j.castSucc) =
                Fin.snoc (α := fun _ ↦ α) v c
                  (((TauCeti.cyclicShiftPerm (m + 1)) ^ r.1) j.castSucc) := by
            intro r
            have hr := congrFun heq_m1 r
            rw [TauCeti.bSymbolRead_apply, TauCeti.bSymbolRead_apply] at hr
            exact hr
          have hagree_lo : ∀ d : ℕ, (hd : d < j.1 + b - 1 - m) →
              u ⟨d, by have := j.2; omega⟩ = v ⟨d, by have := j.2; omega⟩ := by
            intro d hd
            let r : Fin b := ⟨m + 1 - j.1 + d, by omega⟩
            have hr := hagree_range r
            have hmod : ((j.castSucc).1 + r.1) % (m + 1) = d := by
              rw [Fin.val_castSucc]
              have hsum : j.1 + r.1 = (m + 1) + d := by dsimp [r]; omega
              rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := j.2; omega)]
            have hidx : ((TauCeti.cyclicShiftPerm (m + 1)) ^ r.1) j.castSucc =
                (⟨d, by have := j.2; omega⟩ : Fin m).castSucc :=
              Fin.ext ((shift_pow_val j.castSucc r.1).trans hmod)
            rw [hidx, Fin.snoc_castSucc, Fin.snoc_castSucc] at hr
            exact hr
          refine ⟨fun heq_end ↦ (Finset.mem_filter.mp hjS).2 (funext fun r ↦ ?_), hagree_lo⟩
          rw [TauCeti.bSymbolRead_apply, TauCeti.bSymbolRead_apply]
          by_cases hjm : j.1 + r.1 < m
          · have hr := hagree_range r
            have hmod1 : ((j.castSucc).1 + r.1) % (m + 1) = j.1 + r.1 := by
              rw [Fin.val_castSucc]; exact Nat.mod_eq_of_lt (by omega)
            have hmod0 : (((TauCeti.cyclicShiftPerm m) ^ r.1) j).1 = j.1 + r.1 := by
              rw [shift_pow_val]; exact Nat.mod_eq_of_lt hjm
            have h1' : ((TauCeti.cyclicShiftPerm (m + 1)) ^ r.1) j.castSucc =
                (⟨j.1 + r.1, hjm⟩ : Fin m).castSucc :=
              Fin.ext ((shift_pow_val j.castSucc r.1).trans hmod1)
            have h0' : ((TauCeti.cyclicShiftPerm m) ^ r.1) j = ⟨j.1 + r.1, hjm⟩ := Fin.ext hmod0
            rw [h1', Fin.snoc_castSucc, Fin.snoc_castSucc] at hr
            rwa [h0']
          · have hmod0 : (((TauCeti.cyclicShiftPerm m) ^ r.1) j).1 = j.1 + r.1 - m := by
              rw [shift_pow_val]
              have hlt : j.1 + r.1 - m < m := by have := r.2; omega
              conv_lhs => rw [show j.1 + r.1 = m + (j.1 + r.1 - m) by omega]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
            have h0' : ((TauCeti.cyclicShiftPerm m) ^ r.1) j =
                ⟨j.1 + r.1 - m, by have := r.2; omega⟩ := Fin.ext hmod0
            rw [h0']
            by_cases hend : j.1 + r.1 - m = j.1 + b - 1 - m
            · have hf : (⟨j.1 + r.1 - m, by have := r.2; omega⟩ : Fin m) =
                  ⟨j.1 + b - 1 - m, by have := j.2; omega⟩ := Fin.ext hend
              rw [hf]
              exact heq_end
            · exact hagree_lo (j.1 + r.1 - m) (by have := r.2; omega)
        obtain ⟨hne1, hlo1⟩ := hstep j₁ hj₁ h1
        obtain ⟨hne2, hlo2⟩ := hstep j₂ hj₂ h2
        have hj1b : m < j₁.1 + b := (Finset.mem_filter.mp hj₁).2
        have hj2b : m < j₂.1 + b := (Finset.mem_filter.mp hj₂).2
        have heq_val : j₁.1 + b - 1 - m = j₂.1 + b - 1 - m := by
          by_contra hne_v
          rcases Nat.lt_or_gt_of_ne hne_v with hlt | hgt
          · exact hne1 (hlo2 _ hlt)
          · exact hne2 (hlo1 _ hgt)
        exact Fin.ext (by omega)
      have hlast_mem : ∀ j ∈ W_m, j.castSucc ∉ W_m1 → Fin.last m ∈ W_m1 := by
        intro j hj hn
        have hjS : j ∈ S_m := (Finset.mem_filter.mp hj).1
        have hjb : m < j.1 + b := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ ?_⟩,
          by simp; omega⟩
        let r_last : Fin b := ⟨j.1 + b - m, by have := j.2; omega⟩
        have hrl := congrFun heq r_last
        rw [TauCeti.bSymbolRead_apply, TauCeti.bSymbolRead_apply] at hrl
        have hmod : ((Fin.last m).1 + r_last.1) % (m + 1) = j.1 + b - 1 - m := by
          rw [Fin.val_last]
          have hsum : m + r_last.1 = (m + 1) + (j.1 + b - 1 - m) := by dsimp [r_last]; omega
          rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := j.2; omega)]
        have hidx : ((TauCeti.cyclicShiftPerm (m + 1)) ^ r_last.1) (Fin.last m) =
            (⟨j.1 + b - 1 - m, by have := j.2; omega⟩ : Fin m).castSucc :=
          Fin.ext ((shift_pow_val (Fin.last m) r_last.1).trans hmod)
        rw [hidx, Fin.snoc_castSucc, Fin.snoc_castSucc] at hrl
        refine hn (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun heq_j ↦ (Finset.mem_filter.mp hjS).2 (funext fun r ↦ ?_)⟩, hjb⟩)
        rw [TauCeti.bSymbolRead_apply, TauCeti.bSymbolRead_apply]
        by_cases hjm : j.1 + r.1 < m
        · have hr := congrFun heq_j r
          rw [TauCeti.bSymbolRead_apply, TauCeti.bSymbolRead_apply] at hr
          have hmod1 : ((j.castSucc).1 + r.1) % (m + 1) = j.1 + r.1 := by
            rw [Fin.val_castSucc]; exact Nat.mod_eq_of_lt (by omega)
          have hmod0 : (((TauCeti.cyclicShiftPerm m) ^ r.1) j).1 = j.1 + r.1 := by
            rw [shift_pow_val]; exact Nat.mod_eq_of_lt hjm
          have h1' : ((TauCeti.cyclicShiftPerm (m + 1)) ^ r.1) j.castSucc =
              (⟨j.1 + r.1, hjm⟩ : Fin m).castSucc :=
            Fin.ext ((shift_pow_val j.castSucc r.1).trans hmod1)
          have h0' : ((TauCeti.cyclicShiftPerm m) ^ r.1) j = ⟨j.1 + r.1, hjm⟩ := Fin.ext hmod0
          rw [h1', Fin.snoc_castSucc, Fin.snoc_castSucc] at hr
          rwa [h0']
        · have hmod0 : (((TauCeti.cyclicShiftPerm m) ^ r.1) j).1 = j.1 + r.1 - m := by
            rw [shift_pow_val]
            have hlt : j.1 + r.1 - m < m := by have := r.2; omega
            conv_lhs => rw [show j.1 + r.1 = m + (j.1 + r.1 - m) by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
          have h0' : ((TauCeti.cyclicShiftPerm m) ^ r.1) j =
              ⟨j.1 + r.1 - m, by have := r.2; omega⟩ := Fin.ext hmod0
          rw [h0']
          by_cases hend : j.1 + r.1 - m = j.1 + b - 1 - m
          · have hf : (⟨j.1 + r.1 - m, by have := r.2; omega⟩ : Fin m) =
                ⟨j.1 + b - 1 - m, by have := j.2; omega⟩ := Fin.ext hend
            rw [hf]
            exact hrl
          · let r' : Fin b := ⟨m + 1 - j.1 + (j.1 + r.1 - m), by have := r.2; omega⟩
            have hr' := congrFun heq_j r'
            rw [TauCeti.bSymbolRead_apply, TauCeti.bSymbolRead_apply] at hr'
            have hmod' : ((j.castSucc).1 + r'.1) % (m + 1) = j.1 + r.1 - m := by
              rw [Fin.val_castSucc]
              have hsum : j.1 + r'.1 = (m + 1) + (j.1 + r.1 - m) := by dsimp [r']; omega
              rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := r.2; omega)]
            have h1' : ((TauCeti.cyclicShiftPerm (m + 1)) ^ r'.1) j.castSucc =
                (⟨j.1 + r.1 - m, by have := r.2; omega⟩ : Fin m).castSucc :=
              Fin.ext ((shift_pow_val j.castSucc r'.1).trans hmod')
            rw [h1', Fin.snoc_castSucc, Fin.snoc_castSucc] at hr'
            exact hr'
      let φ : Fin m → Fin (m + 1) := fun j ↦ if j.castSucc ∈ W_m1 then j.castSucc else Fin.last m
      refine Finset.card_le_card_of_injOn φ (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      · dsimp [φ]
        split_ifs with hmem
        · exact hmem
        · exact hlast_mem j hj hmem
      · dsimp [φ] at h
        split_ifs at h with h1 h2 h2
        · exact Fin.castSucc_inj.mp h
        · exfalso; have := congrArg Fin.val h; simp at this; omega
        · exfalso; have := congrArg Fin.val h; simp at this; omega
        · exact hunique j₁ hj₁ j₂ hj₂ h1 h2
    · have hsub_all : ((Finset.univ : Finset (Fin (m + 1))).filter fun i : Fin (m + 1) ↦
          m < i.1 + b) ⊆ W_m1 := by
        intro i hi
        have hmb : m < i.1 + b := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ ?_⟩, hmb⟩
        let r : Fin b := ⟨m - i.1, by omega⟩
        have hr := congrFun heq r
        rw [TauCeti.bSymbolRead_apply, TauCeti.bSymbolRead_apply] at hr
        have hmod : (i.1 + r.1) % (m + 1) = m := by
          have hsum : i.1 + r.1 = m := by dsimp [r]; omega
          rw [hsum, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
        have hidx : ((TauCeti.cyclicShiftPerm (m + 1)) ^ r.1) i = Fin.last m :=
          Fin.ext ((shift_pow_val i r.1).trans hmod)
        simp only [hidx, Fin.snoc_last] at hr
        exact hac hr
      have hWm_sub : W_m ⊆ Finset.univ.filter fun i : Fin m ↦ m < i.1 + b :=
        fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      have hcard_hi : ((Finset.univ : Finset (Fin (m + 1))).filter fun i : Fin (m + 1) ↦
          m < i.1 + b).card = b := by
        let g : Fin b → Fin (m + 1) := fun r ↦ ⟨m + 1 - b + r.1, by omega⟩
        have hg_eq : ((Finset.univ : Finset (Fin (m + 1))).filter fun i : Fin (m + 1) ↦
            m < i.1 + b) = Finset.univ.image g := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          refine ⟨fun hmb ↦ ⟨⟨i.1 - (m + 1 - b), by have := i.2; omega⟩, ?_⟩, ?_⟩
          · ext; dsimp [g]; omega
          · rintro ⟨r, rfl⟩; dsimp [g]; omega
        rw [hg_eq, Finset.card_image_of_injective _ (fun r₁ r₂ h ↦
          Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)),
          Finset.card_univ, Fintype.card_fin]
      have hcard_lo : ((Finset.univ : Finset (Fin m)).filter fun i : Fin m ↦
          m < i.1 + b).card = b - 1 := by
        let g : Fin (b - 1) → Fin m := fun r ↦ ⟨m - (b - 1) + r.1, by omega⟩
        have hg_eq : ((Finset.univ : Finset (Fin m)).filter fun i : Fin m ↦
            m < i.1 + b) = Finset.univ.image g := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          refine ⟨fun hmb ↦ ⟨⟨i.1 - (m - (b - 1)), by have := i.2; omega⟩, ?_⟩, ?_⟩
          · ext; dsimp [g]; omega
          · rintro ⟨r, rfl⟩; dsimp [g]; omega
        rw [hg_eq, Finset.card_image_of_injective _ (fun r₁ r₂ h ↦
          Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)),
          Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_card hWm_sub).trans
        (le_trans (by rw [hcard_lo]; omega) (hcard_hi ▸ Finset.card_le_card hsub_all))
  have hsplit_m : S_m.card = (S_m.filter fun i : Fin m ↦ i.1 + b ≤ m).card + W_m.card := by
    have hW_eq : S_m \ (S_m.filter fun i : Fin m ↦ i.1 + b ≤ m) = W_m := by
      ext i
      simp only [W_m, Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
      exact ⟨fun ⟨hi, hgt⟩ ↦ ⟨hi, hgt hi⟩, fun ⟨hi, hgt⟩ ↦ ⟨hi, fun _ ↦ hgt⟩⟩
    have hsdiff := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun i : Fin m ↦ i.1 + b ≤ m) S_m)
    rw [hW_eq] at hsdiff
    omega
  have hsplit_m1 : S_m1.card =
      (S_m1.filter fun i : Fin (m + 1) ↦ i.1 + b ≤ m).card + W_m1.card := by
    have hW_eq : S_m1 \ (S_m1.filter fun i : Fin (m + 1) ↦ i.1 + b ≤ m) = W_m1 := by
      ext i
      simp only [W_m1, Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
      exact ⟨fun ⟨hi, hgt⟩ ↦ ⟨hi, hgt hi⟩, fun ⟨hi, hgt⟩ ↦ ⟨hi, fun _ ↦ hgt⟩⟩
    have hsdiff := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun i : Fin (m + 1) ↦ i.1 + b ≤ m) S_m1)
    rw [hW_eq] at hsdiff
    omega
  have hnonwrap : (S_m.filter fun i : Fin m ↦ i.1 + b ≤ m).card ≤
      (S_m1.filter fun i : Fin (m + 1) ↦ i.1 + b ≤ m).card := by
    refine Finset.card_le_card_of_injOn Fin.castSucc
      (fun i hi ↦ by
        rcases Finset.mem_filter.mp hi with ⟨hiS, hib⟩
        exact Finset.mem_filter.mpr ⟨hcast_mem i hib hiS, hib⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
  rw [TauCeti.bSymbolDist_def, TauCeti.bSymbolDist_def, hammingDist, hammingDist]
  change S_m.card ≤ S_m1.card
  omega

/-- **Monotonicity under Systematic Extension**: Appending any redundancy map `p : (Fin k → α) →
(Fin r → α)` never decreases $b$-symbol distance when `1 ≤ b ≤ k`. -/
theorem bSymbolDist_mkSystematicEncoder_ge_left {b k r : ℕ} {α : Type*} [DecidableEq α]
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (p : (Fin k → α) → (Fin r → α)) (x y : Fin k → α) :
    TauCeti.bSymbolDist b x y ≤
      TauCeti.bSymbolDist b (TauCeti.mkSystematicEncoder p x)
        (TauCeti.mkSystematicEncoder p y) := by
  induction r with
  | zero =>
    have : NeZero k := ⟨by omega⟩
    have : NeZero (k + 0) := ⟨by omega⟩
    rw [TauCeti.bSymbolDist_def, TauCeti.bSymbolDist_def, hammingDist, hammingDist]
    refine Finset.card_le_card_of_injOn (fun i : Fin k ↦ Fin.castAdd 0 i)
      (fun i hi ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ (Finset.mem_filter.mp hi).2 ?_⟩
        ext s
        have hs := congrFun heq s
        rw [TauCeti.bSymbolRead_apply, TauCeti.bSymbolRead_apply] at hs ⊢
        have hidx : ((TauCeti.cyclicShiftPerm (k + 0)) ^ s.1) (Fin.castAdd 0 i) =
            Fin.castAdd 0 (((TauCeti.cyclicShiftPerm k) ^ s.1) i) := by
          ext
          rw [shift_pow_val, Fin.val_castAdd, Fin.val_castAdd, shift_pow_val]
          simp
        rw [hidx, TauCeti.mkSystematicEncoder_castAdd, TauCeti.mkSystematicEncoder_castAdd] at hs
        exact hs)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
  | succ r ih =>
    let p' : (Fin k → α) → (Fin r → α) := fun z j ↦ p z j.castSucc
    have hstep (z : Fin k → α) : TauCeti.mkSystematicEncoder p z =
        Fin.snoc (α := fun _ ↦ α) (TauCeti.mkSystematicEncoder p' z) (p z (Fin.last r)) := by
      ext i
      induction i using Fin.addCases with
      | left j =>
        have hcast : Fin.castAdd (r + 1) j = (Fin.castAdd r j).castSucc := rfl
        rw [TauCeti.mkSystematicEncoder_castAdd, hcast, Fin.snoc_castSucc,
          TauCeti.mkSystematicEncoder_castAdd]
      | right j =>
        induction j using Fin.lastCases with
        | last =>
          have hlast : Fin.natAdd k (Fin.last r) = Fin.last (k + r) := by ext; simp
          rw [TauCeti.mkSystematicEncoder_natAdd, hlast]
          exact (Fin.snoc_last (α := fun _ ↦ α) (p z (Fin.last r))
            (TauCeti.mkSystematicEncoder p' z)).symm
        | cast m =>
          have hcast : Fin.natAdd k m.castSucc = (Fin.natAdd k m).castSucc := by ext; simp
          rw [TauCeti.mkSystematicEncoder_natAdd, hcast, Fin.snoc_castSucc,
            TauCeti.mkSystematicEncoder_natAdd]
    rw [hstep x, hstep y]
    exact (ih p').trans (bSymbolDist_snoc_ge hb1 (by omega) _ _ _ _)

/-- Lower bound on the $b$-symbol distance between two codewords of Construction 7.1. -/
theorem bSymbolDist_weightDistCodeword_ge {b t u₁ u₂ : ℕ} {α : Type*} [Field α] [DecidableEq α]
    {a : α} (hb1 : 1 ≤ b) (hbt : b ≤ 2 * t) (ha : a ≠ 0) (hu_lt : u₂ < u₁) (hu_le : u₁ ≤ 2 * t) :
    min (2 * t) (u₁ - u₂ + b - 1) ≤
      TauCeti.bSymbolDist b (weightDistCodeword t a (u₁ + 1))
        (weightDistCodeword t a (u₂ + 1)) := by
  have : NeZero (2 * t) := ⟨by omega⟩
  let L := min (2 * t) (u₁ - u₂ + b - 1)
  let base := u₂ + 2 * t - (b - 1)
  let g : Fin L → Fin (2 * t) := fun s ↦ ⟨(base + s.1) % (2 * t), Nat.mod_lt _ (by omega)⟩
  have hg_inj : Function.Injective g := by
    intro s₁ s₂ h
    have hv := congrArg Fin.val h
    dsimp [g] at hv
    have hL : L ≤ 2 * t := Nat.min_le_left _ _
    have ht2_pos : 0 < 2 * t := by omega
    have hdiff : ∀ x y : ℕ, x < 2 * t → y < 2 * t → (base + x) % (2 * t) = (base + y) % (2 * t) →
        x = y := by
      intro x y hx hy heq
      have hdiv_x := Nat.div_add_mod' (base + x) (2 * t)
      have hdiv_y := Nat.div_add_mod' (base + y) (2 * t)
      have hmod_lt : (base + x) % (2 * t) < 2 * t := Nat.mod_lt _ ht2_pos
      by_cases hq : (base + x) / (2 * t) = (base + y) / (2 * t)
      · rw [hq, heq] at hdiv_x
        omega
      · rcases Nat.lt_or_gt_of_ne hq with hlt | hgt
        · have hmul : ((base + x) / (2 * t) + 1) * (2 * t) ≤ ((base + y) / (2 * t)) * (2 * t) :=
            Nat.mul_le_mul_right _ hlt
          have hexp : ((base + x) / (2 * t) + 1) * (2 * t) =
              ((base + x) / (2 * t)) * (2 * t) + 2 * t := Nat.add_mul _ 1 _ |>.trans (by simp)
          omega
        · have hmul : ((base + y) / (2 * t) + 1) * (2 * t) ≤ ((base + x) / (2 * t)) * (2 * t) :=
            Nat.mul_le_mul_right _ hgt
          have hexp : ((base + y) / (2 * t) + 1) * (2 * t) =
              ((base + y) / (2 * t)) * (2 * t) + 2 * t := Nat.add_mul _ 1 _ |>.trans (by simp)
          omega
    exact Fin.ext (hdiff s₁.1 s₂.1 (lt_of_lt_of_le s₁.2 hL) (lt_of_lt_of_le s₂.2 hL) hv)
  have hsub : (Finset.univ : Finset (Fin L)).image g ⊆
      Finset.univ.filter fun i : Fin (2 * t) ↦
        TauCeti.bSymbolRead b (2 * t) (weightDistCodeword t a (u₁ + 1)) i ≠
          TauCeti.bSymbolRead b (2 * t) (weightDistCodeword t a (u₂ + 1)) i := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨s, -, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ ?_⟩
    by_cases hsb : s.1 < b - 1
    · let r : Fin b := ⟨b - 1 - s.1, by omega⟩
      have hr := congrFun heq r
      rw [TauCeti.bSymbolRead_apply, TauCeti.bSymbolRead_apply] at hr
      have hmod : ((g s).1 + r.1) % (2 * t) = u₂ := by
        dsimp [g]
        rw [Nat.mod_add_mod]
        have hsum : base + s.1 + r.1 = 2 * t + u₂ := by dsimp [base, r]; omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hidx : ((TauCeti.cyclicShiftPerm (2 * t)) ^ r.1) (g s) =
          ⟨u₂, by omega⟩ := Fin.ext ((shift_pow_val (g s) r.1).trans hmod)
      rw [hidx, weightDistCodeword_apply, weightDistCodeword_apply] at hr
      simp only [Nat.add_lt_add_iff_right, hu_lt, ↓reduceIte, lt_irrefl] at hr
      exact ha hr
    · let r : Fin b := ⟨0, by omega⟩
      have hr := congrFun heq r
      rw [TauCeti.bSymbolRead_apply, TauCeti.bSymbolRead_apply] at hr
      simp only [r, pow_zero, Equiv.Perm.coe_one, id_eq, weightDistCodeword_apply] at hr
      have hsL : s.1 < u₁ - u₂ + b - 1 := lt_of_lt_of_le s.2 (Nat.min_le_right _ _)
      have hmod : (g s).1 = u₂ + (s.1 - (b - 1)) := by
        dsimp [g]
        have hsum : base + s.1 = 2 * t + (u₂ + (s.1 - (b - 1))) := by dsimp [base]; omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hr
      have hlt1 : u₂ + (s.1 - (b - 1)) < u₁ := by omega
      have hnot2 : ¬ u₂ + (s.1 - (b - 1)) < u₂ := by omega
      simp only [Nat.add_lt_add_iff_right, hlt1, hnot2, ↓reduceIte] at hr
      exact ha hr
  rw [TauCeti.bSymbolDist_def, hammingDist]
  calc L = ((Finset.univ : Finset (Fin L)).image g).card := by
          rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.card_le_card hsub

/-- **Lemma 7.1**: For `1 ≤ b ≤ k`, `2 * t + 1 ≤ T`, and any nonzero `a : α`, Construction 7.1
(`weightDistEncoder b k t T a`) defines a function-correcting $b$-symbol code for
`bSymbolWeightDist b k T` with redundancy `2 * t`. -/
theorem lem_7_1 {b k t T : ℕ} {α : Type*} [Field α] [DecidableEq α]
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (hT_ge : 2 * t + 1 ≤ T) {a : α} (ha : a ≠ 0) :
    IsBSymbolFCC (bSymbolWeightDist b k T) b t (weightDistEncoder b k t T a) := by
  rw [isBSymbolFCC_iff]
  refine ⟨TauCeti.isSystematicEncoder_mkSystematicEncoder _, fun x₁ x₂ hne ↦ ?_⟩
  by_cases hd_hi : 2 * t + 1 ≤ TauCeti.bSymbolDist b x₁ x₂
  · exact hd_hi.trans (bSymbolDist_mkSystematicEncoder_ge_left hb1 hbk _ x₁ x₂)
  · have hd_le : TauCeti.bSymbolDist b x₁ x₂ ≤ 2 * t := by omega
    have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (congrArg _ h)
    have hdb_ge_b_aux : ∀ u v : Fin k → α, u ≠ v → b ≤ TauCeti.bSymbolDist b u v := by
      intro u v huv
      have hpos : 0 < hammingDist u v := hammingDist_pos.mpr huv
      rcases lemma_2_1 hb1 hbk u v with ⟨h1, h2, -⟩
      by_cases hle : hammingDist u v ≤ k - (b - 1)
      · have := (h1 hpos hle).1
        omega
      · have hk_eq := h2 (by omega)
        omega
    have hdb_ge_b : b ≤ TauCeti.bSymbolDist b x₁ x₂ := hdb_ge_b_aux x₁ x₂ hx_ne
    have hbt : b ≤ 2 * t := hdb_ge_b.trans hd_le
    suffices hdir : ∀ y₁ y₂ : Fin k → α,
        TauCeti.bSymbolDist b y₁ y₂ ≤ 2 * t →
        TauCeti.bSymbolWeight b y₁ < TauCeti.bSymbolWeight b y₂ →
        bSymbolWeightDist b k T y₁ ≠ bSymbolWeightDist b k T y₂ →
        2 * t + 1 ≤ TauCeti.bSymbolDist b (weightDistEncoder b k t T a y₁)
          (weightDistEncoder b k t T a y₂) by
      rw [bSymbolWeightDist_def, bSymbolWeightDist_def] at hne
      rcases Nat.lt_trichotomy (TauCeti.bSymbolWeight b x₁) (TauCeti.bSymbolWeight b x₂) with
        hlt | heq | hgt
      · exact hdir x₁ x₂ hd_le hlt hne
      · exact absurd (congrArg (· / T) heq) hne
      · rw [TauCeti.bSymbolDist_comm]
        exact hdir x₂ x₁ (by rwa [TauCeti.bSymbolDist_comm]) hgt hne.symm
    intro y₁ y₂ hd_y hwt_lt hdist_ne
    have hT_pos : 0 < T := by omega
    have hwt_tri : TauCeti.bSymbolWeight b y₂ ≤
        TauCeti.bSymbolWeight b y₁ + TauCeti.bSymbolDist b y₁ y₂ := by
      have h0_1 : TauCeti.bSymbolDist b y₁ 0 = TauCeti.bSymbolWeight b y₁ := by
        simp [TauCeti.bSymbolDist_def, TauCeti.bSymbolWeight_def, hammingDist, hammingNorm]; rfl
      have h0_2 : TauCeti.bSymbolDist b y₂ 0 = TauCeti.bSymbolWeight b y₂ := by
        simp [TauCeti.bSymbolDist_def, TauCeti.bSymbolWeight_def, hammingDist, hammingNorm]; rfl
      rw [← h0_2, ← h0_1]
      exact (TauCeti.bSymbolDist_triangle b y₂ y₁ 0).trans
        (by rw [TauCeti.bSymbolDist_comm b y₂ y₁, add_comm])
    let m₁ := TauCeti.bSymbolWeight b y₁ / T
    let w₁ := TauCeti.bSymbolWeight b y₁ % T
    let m₂ := TauCeti.bSymbolWeight b y₂ / T
    let w₂ := TauCeti.bSymbolWeight b y₂ % T
    have hdiv1 : m₁ * T + w₁ = TauCeti.bSymbolWeight b y₁ := Nat.div_add_mod' _ _
    have hdiv2 : m₂ * T + w₂ = TauCeti.bSymbolWeight b y₂ := Nat.div_add_mod' _ _
    have hw1_lt : w₁ < T := Nat.mod_lt _ hT_pos
    have hw2_lt : w₂ < T := Nat.mod_lt _ hT_pos
    have hm1_lt_m2 : m₁ < m₂ := by
      rw [bSymbolWeightDist_def, bSymbolWeightDist_def] at hdist_ne
      have hle : m₁ ≤ m₂ := Nat.div_le_div_right (le_of_lt hwt_lt)
      exact lt_of_le_of_ne hle hdist_ne
    have hm2_eq : m₂ = m₁ + 1 := by
      by_contra hne_s
      have hm_ge : m₁ + 2 ≤ m₂ := by omega
      have hmul_ge : (m₁ + 2) * T ≤ m₂ * T := Nat.mul_le_mul_right T hm_ge
      have hmul_exp : (m₁ + 2) * T = m₁ * T + 2 * T := Nat.add_mul m₁ 2 T
      omega
    have hdist_lower : T - w₁ + w₂ ≤ TauCeti.bSymbolDist b y₁ y₂ := by
      have hm2_mul : m₂ * T = m₁ * T + T := by
        rw [hm2_eq, Nat.add_mul, one_mul]
      dsimp only [w₁, w₂] at hdiv1 hdiv2 hw1_lt ⊢
      omega
    have hw2_lt_w1 : w₂ < w₁ := by
      dsimp only [w₁, w₂] at hdist_lower hw1_lt ⊢
      omega
    have hw2_lt_2t : w₂ < 2 * t := by
      dsimp only [w₁, w₂] at hdist_lower hw1_lt ⊢
      omega
    have hsmod1 : smod (TauCeti.bSymbolWeight b y₁ + 1) T = w₁ + 1 := by
      rw [← hdiv1]
      exact smod_mul_add_succ m₁ w₁ T hw1_lt
    have hsmod2 : smod (TauCeti.bSymbolWeight b y₂ + 1) T = w₂ + 1 := by
      rw [← hdiv2]
      exact smod_mul_add_succ m₂ w₂ T hw2_lt
    have hred1 : weightDistRedundancy b k t T a y₁ =
        weightDistCodeword t a (min w₁ (2 * t) + 1) := by
      ext j
      simp only [weightDistRedundancy, hsmod1, weightDistCodeword_apply]
      have : j.1 < 2 * t := j.2
      by_cases h1 : j.1 + 1 < w₁ + 1 <;> by_cases h2 : j.1 + 1 < min w₁ (2 * t) + 1 <;>
        simp [h1, h2] <;> omega
    have hred2 : weightDistRedundancy b k t T a y₂ =
        weightDistCodeword t a (w₂ + 1) := by
      simp [weightDistRedundancy, hsmod2]
    have hp_dist : min (2 * t) (min w₁ (2 * t) - w₂ + b - 1) ≤
        TauCeti.bSymbolDist b (weightDistRedundancy b k t T a y₁)
          (weightDistRedundancy b k t T a y₂) := by
      rw [hred1, hred2]
      exact bSymbolDist_weightDistCodeword_ge hb1 hbt ha (by omega) (Nat.min_le_right _ _)
    have happend_ge : TauCeti.bSymbolDist b y₁ y₂ +
        TauCeti.bSymbolDist b (weightDistRedundancy b k t T a y₁)
          (weightDistRedundancy b k t T a y₂) - (b - 1) ≤
        TauCeti.bSymbolDist b (weightDistEncoder b k t T a y₁)
          (weightDistEncoder b k t T a y₂) := by
      have hle := le_isSystematicEncoder_bSymbolDist hb1 hbk
        (TauCeti.isSystematicEncoder_mkSystematicEncoder (weightDistRedundancy b k t T a)) y₁ y₂
      have hr1 : TauCeti.redundancyPart
          (TauCeti.mkSystematicEncoder (weightDistRedundancy b k t T a)) y₁ =
          weightDistRedundancy b k t T a y₁ := by
        ext j
        rw [TauCeti.redundancyPart_apply, TauCeti.mkSystematicEncoder_natAdd]
      have hr2 : TauCeti.redundancyPart
          (TauCeti.mkSystematicEncoder (weightDistRedundancy b k t T a)) y₂ =
          weightDistRedundancy b k t T a y₂ := by
        ext j
        rw [TauCeti.redundancyPart_apply, TauCeti.mkSystematicEncoder_natAdd]
      rw [hr1, hr2] at hle
      dsimp only [weightDistEncoder]
      omega
    -- Combine `hdist_lower`, `hp_dist`, and `happend_ge`.
    by_cases hw1_ge : 2 * t ≤ w₁
    · have hmin1 : min w₁ (2 * t) = 2 * t := Nat.min_eq_right hw1_ge
      rw [hmin1] at hp_dist
      by_cases hw2_b : b - 1 ≤ w₂
      · have hmin2 : min (2 * t) (2 * t - w₂ + b - 1) = 2 * t - w₂ + b - 1 :=
          Nat.min_eq_right (by omega)
        rw [hmin2] at hp_dist
        omega
      · have hmin2 : min (2 * t) (2 * t - w₂ + b - 1) = 2 * t :=
          Nat.min_eq_left (by omega)
        rw [hmin2] at hp_dist
        have hd_y_b : b ≤ TauCeti.bSymbolDist b y₁ y₂ :=
          hdb_ge_b_aux y₁ y₂ (fun h ↦ by subst h; exact lt_irrefl _ hwt_lt)
        omega
    · have hmin1 : min w₁ (2 * t) = w₁ := Nat.min_eq_left (by omega)
      rw [hmin1] at hp_dist
      by_cases hsum_le : w₁ - w₂ + b - 1 ≤ 2 * t
      · have hmin2 : min (2 * t) (w₁ - w₂ + b - 1) = w₁ - w₂ + b - 1 :=
          Nat.min_eq_right hsum_le
        rw [hmin2] at hp_dist
        omega
      · have hmin2 : min (2 * t) (w₁ - w₂ + b - 1) = 2 * t :=
          Nat.min_eq_left (by omega)
        rw [hmin2] at hp_dist
        have hd_y_b : b ≤ TauCeti.bSymbolDist b y₁ y₂ :=
          hdb_ge_b_aux y₁ y₂ (fun h ↦ by subst h; exact lt_irrefl _ hwt_lt)
        omega

/-- **Corollary 7.1 (Upper Bound)**: For `1 ≤ b ≤ k` and `2 * t + 1 ≤ T`, the optimal redundancy
of a function-correcting $b$-symbol code for `bSymbolWeightDist b k T` satisfies
`r_b^{Δ_b^T}(k, t) ≤ 2 * t`. -/
theorem cor_7_1_upper {b k t T : ℕ} {α : Type*} [Field α] [DecidableEq α]
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (hT_ge : 2 * t + 1 ≤ T) :
    optimalBSymbolFCCRedundancy (F := α) (bSymbolWeightDist b k T) b t ≤ 2 * t :=
  optimalBSymbolFCCRedundancy_le (lem_7_1 hb1 hbk hT_ge (one_ne_zero : (1 : α) ≠ 0))

/-- **Corollary 7.1 (`ℕ` Form)**: For `1 ≤ b ≤ k` and `2 * t + 1 ≤ T ≤ k` (ensuring `Δ_b^T` takes
at least two distinct values `0` and `1`), the optimal redundancy of a function-correcting
$b$-symbol code for `bSymbolWeightDist b k T` satisfies
`2 * (t + 1 - b) ≤ r_b^{Δ_b^T}(k, t) ≤ 2 * t`. -/
theorem cor_7_1_nat {b k t T : ℕ} {α : Type*} [Field α] [Finite α] [DecidableEq α]
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (hT_ge : 2 * t + 1 ≤ T) (hTk : T ≤ k) :
    2 * (t + 1 - b) ≤ optimalBSymbolFCCRedundancy (F := α) (bSymbolWeightDist b k T) b t ∧
      optimalBSymbolFCCRedundancy (F := α) (bSymbolWeightDist b k T) b t ≤ 2 * t := by
  refine ⟨?_, cor_7_1_upper hb1 hbk hT_ge⟩
  by_cases ht : b - 1 < t
  · have hT_pos : 0 < T := by omega
    have h0 : bSymbolWeightDist b k T (0 : Fin k → α) = 0 := by
      rw [bSymbolWeightDist_def]
      have hw0 : TauCeti.bSymbolWeight b (0 : Fin k → α) = 0 := by
        simp [TauCeti.bSymbolWeight_def, hammingNorm]
      rw [hw0, Nat.zero_div]
    have h1 : 1 ≤ bSymbolWeightDist b k T (fun _ : Fin k ↦ (1 : α)) := by
      rw [bSymbolWeightDist_def]
      have hw1 : TauCeti.bSymbolWeight b (fun _ : Fin k ↦ (1 : α)) = k := by
        simp only [TauCeti.bSymbolWeight_def, hammingNorm]
        have hall : (Finset.univ.filter fun i : Fin k ↦
            TauCeti.bSymbolRead b k (fun _ : Fin k ↦ (1 : α)) i ≠ 0) = Finset.univ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.ne_iff,
            TauCeti.bSymbolRead_apply]
          exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨0, hb1⟩, one_ne_zero⟩⟩
        rw [hall, Finset.card_univ, Fintype.card_fin]
      rw [hw1]
      exact Nat.le_div_iff_mul_le hT_pos |>.mpr (by omega)
    have hnt : (Set.range (bSymbolWeightDist (α := α) b k T)).Nontrivial :=
      ⟨bSymbolWeightDist b k T 0, ⟨0, rfl⟩,
        bSymbolWeightDist b k T (fun _ ↦ 1), ⟨fun _ ↦ 1, rfl⟩, by omega⟩
    have hlow := corollary_3_3_part2 inferInstance hb1 hbk _ hnt ht
    have heq : t + 1 - b = t - b + 1 := by omega
    rwa [heq]
  · have hz : 2 * (t + 1 - b) = 0 := by omega
    rw [hz]; exact Nat.zero_le _

/-- **Corollary 7.1 (Two-Sided Optimal Redundancy Bounds)**: For `1 ≤ b ≤ k` and
`2 * t + 1 ≤ T ≤ k` (ensuring `Δ_b^T` takes at least two distinct values `0` and `1`), the optimal
redundancy of a function-correcting $b$-symbol code for `bSymbolWeightDist b k T` satisfies
`2 * ((t : ℤ) - b + 1) ≤ (r_b^{Δ_b^T}(k, t) : ℤ)` and `r_b^{Δ_b^T}(k, t) ≤ 2 * t` for all `t : ℕ`
(with zero `b - 1 < t` restriction). -/
theorem cor_7_1 {b k t T : ℕ} {α : Type*} [Field α] [Finite α] [DecidableEq α]
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (hT_ge : 2 * t + 1 ≤ T) (hTk : T ≤ k) :
    2 * ((t : ℤ) - b + 1) ≤
        (optimalBSymbolFCCRedundancy (F := α) (bSymbolWeightDist b k T) b t : ℤ) ∧
      optimalBSymbolFCCRedundancy (F := α) (bSymbolWeightDist b k T) b t ≤ 2 * t := by
  obtain ⟨hlow, hupp⟩ := cor_7_1_nat (α := α) hb1 hbk hT_ge hTk
  refine ⟨?_, hupp⟩
  have hcast : ((2 * (t + 1 - b) : ℕ) : ℤ) ≤
      (optimalBSymbolFCCRedundancy (F := α) (bSymbolWeightDist b k T) b t : ℤ) :=
    Int.ofNat_le.mpr hlow
  omega

/-- **Counterexample for Corollary 7.1 when `T = k + 1`**: Over `ZMod 2` (`q = 2`), with `b = 3`,
`k = 6`, `t = 3`, and `T = 7` (satisfying standing `2 < 3 < 6`, `t = 3 > ⌊(3 - 1)/2⌋ = 1`, plus
`T = 7 ≥ ⌊(3 + 2)/2⌋ = 2`, `7 ∣ 6 + 1`, and `7 ≥ 2 * 3 + 1`), every word `x : Fin 6 → ZMod 2` has
`bSymbolWeight 3 x ≤ 6 < 7`, so `bSymbolWeightDist 3 6 7 x = 0` is constant and
`optimalBSymbolFCCRedundancy = 0`, contradicting the lower bound `2 * (3 - 3 + 1) = 2`. -/
theorem cor_7_1_counterexample_T_eq_k_add_one :
    2 < 3 ∧ 3 < 6 ∧ (3 - 1) / 2 < 3 ∧ (3 + 2) / 2 ≤ 7 ∧ (7 ∣ 6 + 1) ∧ 2 * 3 + 1 ≤ 7 ∧
      optimalBSymbolFCCRedundancy (F := ZMod 2) (bSymbolWeightDist 3 6 7) 3 3 = 0 ∧
      ¬ (2 * ((3 : ℤ) - 3 + 1) ≤
        (optimalBSymbolFCCRedundancy (F := ZMod 2) (bSymbolWeightDist 3 6 7) 3 3 : ℤ)) := by
  have hconst : ∀ x : Fin 6 → ZMod 2, bSymbolWeightDist 3 6 7 x = 0 := fun x ↦ by
    rw [bSymbolWeightDist_def]
    have hle : TauCeti.bSymbolWeight 3 x ≤ 6 := by
      rw [← TauCeti.bSymbolDist_zero_right]
      exact TauCeti.bSymbolDist_le 3 x 0
    exact Nat.div_eq_of_lt (by omega)
  have hsub : (Set.range (bSymbolWeightDist (α := ZMod 2) 3 6 7)).Subsingleton := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [hconst x, hconst y]
  have hzero : optimalBSymbolFCCRedundancy (F := ZMod 2) (bSymbolWeightDist 3 6 7) 3 3 = 0 :=
    optimalBSymbolFCCRedundancy_eq_zero_of_subsingleton_range hsub 3 3
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, hzero, ?_⟩
  rw [hzero]; decide

end WeightDistribution

/-! ### 2. Redundancy Comparison with Classical $b$-Symbol Codes (Section 8) -/

section RedundancyComparison

/-- **Section 8 Singleton Redundancy Lower Bound**: Any classical $q$-ary $b$-symbol code
`C ⊆ Fin n → α` of cardinality `q ^ k` (`2 ≤ q`, `1 ≤ b ≤ n`, `b ≤ 2 * t + 1`, `1 ≤ k`) and
$b$-symbol minimum distance at least `2 * t + 1` satisfies `k + 2 * t + 1 - b ≤ n`. -/
theorem sec8_singleton_redundancy_lower {q b n k t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hq : Fintype.card α = q) (hq2 : 2 ≤ q) (hb1 : 1 ≤ b) (hbn : b ≤ n) (hbt : b ≤ 2 * t + 1)
    (hk1 : 1 ≤ k) (C : Finset (Fin n → α)) (hC_card : C.card = q ^ k)
    (hC_dist : 2 * t + 1 ≤ TauCeti.bSymbolMinDist b (C : Set (Fin n → α))) :
    k + 2 * t + 1 - b ≤ n := by
  have hC_nontriv : (C : Set (Fin n → α)).Nontrivial := by
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by
      rw [hC_card]
      calc 1 < 2 ^ 1 := by omega
        _ ≤ q ^ 1 := Nat.pow_le_pow_left hq2 1
        _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk1)
    exact ⟨x, hx, y, hy, hne⟩
  have h2t_n : 2 * t + 1 ≤ n := by
    obtain ⟨x, hx, y, hy, hne⟩ := hC_nontriv
    exact (hC_dist.trans (TauCeti.bSymbolMinDist_le hx hy hne)).trans (TauCeti.bSymbolDist_le b x y)
  have hsing := bSymbol_singleton_bound hb1 hbn hbt hq hC_nontriv hC_dist
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hC_card] at hsing
  have hexp_le : k ≤ n - (2 * t + 1) + b := (Nat.pow_le_pow_iff_right (by omega)).mp hsing
  omega

/-- **Section 8 Sphere-Packing Redundancy Inequality**: For any classical $q$-ary $b$-symbol code
`C ⊆ Fin n → α` of cardinality `q ^ k` and $b$-symbol minimum distance at least `2 * t + 1`,
`q ^ k * bSymbolBallVolume b q n t ≤ q ^ n`. -/
theorem sec8_spherePacking_product_le {q b n k t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hq : Fintype.card α = q) (C : Finset (Fin n → α)) (hC_card : C.card = q ^ k)
    (hC_dist : 2 * t + 1 ≤ TauCeti.bSymbolMinDist b (C : Set (Fin n → α))) :
    q ^ k * TauCeti.bSymbolBallVolume b q n t ≤ q ^ n := by
  have hdisj : (C : Set (Fin n → α)).PairwiseDisjoint (fun c ↦ TauCeti.bSymbolBall b c t) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    have hd1 : TauCeti.bSymbolDist b c₁ y ≤ t := TauCeti.mem_bSymbolBall.mp hy₁
    have hd2 : TauCeti.bSymbolDist b y c₂ ≤ t := by
      rw [TauCeti.bSymbolDist_comm]
      exact TauCeti.mem_bSymbolBall.mp hy₂
    have htri := TauCeti.bSymbolDist_triangle b c₁ y c₂
    have hsep : 2 * t + 1 ≤ TauCeti.bSymbolDist b c₁ c₂ :=
      hC_dist.trans (TauCeti.bSymbolMinDist_le hc₁ hc₂ hne)
    omega
  calc q ^ k * TauCeti.bSymbolBallVolume b q n t
      = ∑ c ∈ C, (TauCeti.bSymbolBall b c t).card := by
        simp [TauCeti.card_bSymbolBall, hq, hC_card]
    _ = (C.biUnion fun c ↦ TauCeti.bSymbolBall b c t).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin n → α)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = q ^ n := by simp [Fintype.card_pi, hq]

/-- **Section 8 Asymptotic Advantage (`b ∣ t` case)**: Over `q = 2`, whenever `1 ≤ b`, `1 ≤ t`,
`b ∣ t`, and `k > 2 ^ (2 * b) - 2 * t - 1 + b` (written `2 ^ (2 * b) + b < k + 2 * t + 1`),
`2 * t - 1 < ⌊t / b⌋ * log_2(k + 2 * t + 1 - b)`. -/
theorem sec8_comparison_when_dvd {b k t : ℕ}
    (hb1 : 1 ≤ b) (ht1 : 1 ≤ t) (hbdvd : b ∣ t)
    (hk : 2 ^ (2 * b) + b < k + 2 * t + 1) :
    (2 * (t : ℝ) - 1) < ((t / b : ℕ) : ℝ) * Real.logb 2 ((k + 2 * t + 1 - b : ℕ) : ℝ) := by
  have hpow_pos : 0 < 2 ^ (2 * b) := Nat.two_pow_pos (2 * b)
  have hlog_gt : (2 * (b : ℝ)) < Real.logb 2 ((k + 2 * t + 1 - b : ℕ) : ℝ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast (by omega : 0 < k + 2 * t + 1 - b))]
    have hpow_nat : (2 : ℝ) ^ (2 * (b : ℝ)) = ((2 ^ (2 * b) : ℕ) : ℝ) := by
      have : (2 * (b : ℝ)) = ((2 * b : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
      norm_cast
    rw [hpow_nat]
    exact_mod_cast (by omega : 2 ^ (2 * b) < k + 2 * t + 1 - b)
  have htb_pos : (0 : ℝ) < ((t / b : ℕ) : ℝ) := by
    have : 1 ≤ t / b := Nat.div_pos (Nat.le_of_dvd ht1 hbdvd) hb1
    exact_mod_cast (by omega : 0 < t / b)
  have hmul : ((t / b : ℕ) : ℝ) * (2 * (b : ℝ)) <
      ((t / b : ℕ) : ℝ) * Real.logb 2 ((k + 2 * t + 1 - b : ℕ) : ℝ) :=
    mul_lt_mul_of_pos_left hlog_gt htb_pos
  have htb_eq : ((t / b : ℕ) : ℝ) * (2 * (b : ℝ)) = 2 * (t : ℝ) := by
    have hnat : (t / b) * b = t := Nat.div_mul_cancel hbdvd
    have hcast : ((t / b : ℕ) : ℝ) * (b : ℝ) = (t : ℝ) := by exact_mod_cast hnat
    linarith
  linarith

/-- **Section 8 Asymptotic Advantage (General `b ≤ t`)**: Over `q = 2`, whenever `1 ≤ b ≤ t` and
`2 ^ (2 * t) + b < k + 2 * t + 1`, `2 * t - 1 < ⌊t / b⌋ * log_2(k + 2 * t + 1 - b)`. -/
theorem sec8_comparison_general {b k t : ℕ}
    (hb1 : 1 ≤ b) (hbt : b ≤ t) (hk : 2 ^ (2 * t) + b < k + 2 * t + 1) :
    (2 * (t : ℝ) - 1) < ((t / b : ℕ) : ℝ) * Real.logb 2 ((k + 2 * t + 1 - b : ℕ) : ℝ) := by
  have hpow_pos : 0 < 2 ^ (2 * t) := Nat.two_pow_pos (2 * t)
  have hlog_gt : (2 * (t : ℝ)) < Real.logb 2 ((k + 2 * t + 1 - b : ℕ) : ℝ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast (by omega : 0 < k + 2 * t + 1 - b))]
    have hpow_nat : (2 : ℝ) ^ (2 * (t : ℝ)) = ((2 ^ (2 * t) : ℕ) : ℝ) := by
      have : (2 * (t : ℝ)) = ((2 * t : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
      norm_cast
    rw [hpow_nat]
    exact_mod_cast (by omega : 2 ^ (2 * t) < k + 2 * t + 1 - b)
  have htb_ge1 : (1 : ℝ) ≤ ((t / b : ℕ) : ℝ) := by
    have : 1 ≤ t / b := Nat.div_pos hbt hb1
    exact_mod_cast this
  have hlog_pos : (0 : ℝ) < Real.logb 2 ((k + 2 * t + 1 - b : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ 2 * (t : ℝ) := by positivity
    linarith
  have hmul : 1 * Real.logb 2 ((k + 2 * t + 1 - b : ℕ) : ℝ) ≤
      ((t / b : ℕ) : ℝ) * Real.logb 2 ((k + 2 * t + 1 - b : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right htb_ge1 (le_of_lt hlog_pos)
  linarith

/-- **Counterexample showing `b ∣ t` is required in Section 8's `2 ^ (2 * b)` threshold**: At
`b = 3, t = 5` (`2 < 3`, `t = 5 > ⌊(3 - 1)/2⌋ = 1`, `¬ (3 ∣ 5)`), both `k = 57` and `k = 60`
satisfy `k > 2 ^ (2 * b) - 2 * t - 1 + b` (`2 ^ 6 + 3 = 67 < k + 2 * 5 + 1`), yet
`⌊5 / 3⌋ * log_2(k + 2 * 5 + 1 - 3) = log_2(k + 8) < 7 < 9 = 2 * 5 - 1`. -/
theorem sec8_comparison_counterexample_not_dvd :
    2 < 3 ∧ 3 < 57 ∧ (3 - 1) / 2 < 5 ∧ ¬ (3 ∣ 5) ∧
      (2 ^ (2 * 3) + 3 < 57 + 2 * 5 + 1) ∧
      (((5 / 3 : ℕ) : ℝ) * Real.logb 2 ((57 + 2 * 5 + 1 - 3 : ℕ) : ℝ) < 2 * (5 : ℝ) - 1) ∧
      (2 ^ (2 * 3) + 3 < 60 + 2 * 5 + 1) ∧
      (((5 / 3 : ℕ) : ℝ) * Real.logb 2 ((60 + 2 * 5 + 1 - 3 : ℕ) : ℝ) < 2 * (5 : ℝ) - 1) := by
  have hlog65 : Real.logb 2 65 < 7 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 65)]
    norm_num
  have hlog68 : Real.logb 2 68 < 7 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 68)]
    norm_num
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide, ?_⟩
  · have hdiv : ((5 / 3 : ℕ) : ℝ) = 1 := by norm_num
    have harg : ((57 + 2 * 5 + 1 - 3 : ℕ) : ℝ) = 65 := by norm_num
    rw [hdiv, harg]; linarith
  · have hdiv : ((5 / 3 : ℕ) : ℝ) = 1 := by norm_num
    have harg : ((60 + 2 * 5 + 1 - 3 : ℕ) : ℝ) = 68 := by norm_num
    rw [hdiv, harg]; linarith

end RedundancyComparison

/-! ### 3. Explicit Binary Graph Witnesses (`arXiv:2503.12894v1`, Figures 2 & 3) -/

section BinaryGraphExamples

/-- **Figure 2 Target Function**: 4-bit Boolean OR `x₀ ∨ x₁ ∨ x₂ ∨ x₃` on `Fin 4 → ZMod 2`, taking
value `0` at `0` and `1` on all nonzero binary vectors (`k = 4, b = 3, t = 2, r = 2`). -/
def fig_2_function (x : Fin 4 → ZMod 2) : ZMod 2 :=
  if x = 0 then 0 else 1

private def pair4_2 (u : Fin 4 → ZMod 2) (p : Fin 2 → ZMod 2) (i : Fin 6) : ZMod 2 :=
  if h : i.1 < 4 then u ⟨i.1, h⟩ else p ⟨i.1 - 4, by have := i.2; omega⟩

private theorem pairWord_eq_pair4_2 (u : Fin 4 → ZMod 2) (p : Fin 2 → ZMod 2) :
    pairWord (u, p) = pair4_2 u p := by
  ext i
  induction i using Fin.addCases with
  | left j =>
    rw [pairWord_castAdd]
    simp [pair4_2]
  | right j =>
    rw [pairWord_natAdd]
    simp [pair4_2]

private def bSymbolDist3_6 (w₁ w₂ : Fin 6 → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin 6 ↦
    ∃ r : Fin 3,
      w₁ ⟨(i.1 + r.1) % 6, Nat.mod_lt _ (by omega)⟩ ≠
        w₂ ⟨(i.1 + r.1) % 6, Nat.mod_lt _ (by omega)⟩).card

private theorem bSymbolDist_eq_bSymbolDist3_6 (w₁ w₂ : Fin 6 → ZMod 2) :
    TauCeti.bSymbolDist 3 w₁ w₂ = bSymbolDist3_6 w₁ w₂ := by
  simp only [TauCeti.bSymbolDist_def, hammingDist, bSymbolDist3_6]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.ne_iff,
    TauCeti.bSymbolRead_apply_val]

private def bSymbolWeight3_4 (u : Fin 4 → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 ↦
    ∃ r : Fin 3, u ⟨(i.1 + r.1) % 4, Nat.mod_lt _ (by omega)⟩ ≠ 0).card

private theorem bSymbolWeight_eq_bSymbolWeight3_4 (u : Fin 4 → ZMod 2) :
    TauCeti.bSymbolWeight 3 u = bSymbolWeight3_4 u := by
  simp only [TauCeti.bSymbolWeight_def, hammingNorm, bSymbolWeight3_4]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.ne_iff,
    TauCeti.bSymbolRead_apply_val, Pi.zero_apply]

/-- **Figure 2 Independent Set**: Explicit set of `16 = 2 ^ 4` vertices in
`functionDepGraph fig_2_function 3 2 2` forming a function-correcting `3`-symbol code of
redundancy `r = 2` for `k = 4, t = 2`. -/
def fig_2_witness : Set ((Fin 4 → ZMod 2) × (Fin 2 → ZMod 2)) :=
  Set.range fun x : Fin 4 → ZMod 2 ↦
    (x, if x = 0 then (fun _ : Fin 2 ↦ (0 : ZMod 2)) else (fun _ : Fin 2 ↦ (1 : ZMod 2)))

theorem fig_2_isIndepSet : (functionDepGraph fig_2_function 3 2 2).IsIndepSet fig_2_witness := by
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hne
  have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (by subst h; rfl)
  rw [functionDepGraph_adj]
  rintro ⟨_, h1 | ⟨hf, hd⟩⟩
  · exact hx_ne h1
  · dsimp only at hf hd
    rw [bSymbolDist_eq_bSymbolDist3_6, pairWord_eq_pair4_2, pairWord_eq_pair4_2] at hd
    have hcheck : ∀ u v : Fin 4 → ZMod 2,
        fig_2_function u ≠ fig_2_function v →
        5 ≤ bSymbolDist3_6
          (pair4_2 u (if u = 0 then (fun _ : Fin 2 ↦ (0 : ZMod 2)) else (fun _ ↦ 1)))
          (pair4_2 v (if v = 0 then (fun _ : Fin 2 ↦ (0 : ZMod 2)) else (fun _ ↦ 1))) := by
      decide
    exact absurd (hcheck x₁ x₂ hf) (by omega)

theorem fig_2_ncard : fig_2_witness.ncard = 16 := by
  dsimp only [fig_2_witness]
  have hinj : Function.Injective (fun x : Fin 4 → ZMod 2 ↦
      (x, if x = 0 then (fun _ : Fin 2 ↦ (0 : ZMod 2)) else (fun _ ↦ 1))) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  exact (Set.ncard_range_of_injective hinj).trans (by rw [Nat.card_eq_fintype_card]; decide)

/-- **Figure 3 Repaired Redundancy Assignment**: Explicit `2`-bit redundancy assignment on
`Fin 4 → ZMod 2` (`k = 4, t = 2, r = 2, b = 3` over `ZMod 2`) yielding a valid `16`-vertex
independent set in `G_{wt_3}^3(4, 2, 2)` (whereas the red boxes printed in `fig_3.png` fail
independence; see `fig_3_printed_boxes_not_indep`). -/
def fig_3_red (x : Fin 4 → ZMod 2) : Fin 2 → ZMod 2 :=
  if x 0 = 0 then
    if x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 then ![0, 0]
    else if x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 1 then ![0, 0]
    else if x 1 + x 2 + x 3 = 1 then ![0, 1]
    else ![1, 0]
  else
    if x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 then ![1, 0]
    else if x 1 = 1 ∧ x 2 = 0 ∧ x 3 = 0 then ![1, 1]
    else if x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 1 then ![1, 1]
    else if x 1 + x 2 + x 3 = 1 then ![1, 1]
    else ![0, 0]

/-- **Figure 3 Independent Set**: Explicit set of `16 = 2 ^ 4` vertices in
`functionDepGraph (TauCeti.bSymbolWeight 3) 3 2 2` forming a function-correcting `3`-symbol code
of redundancy `r = 2` for `wt_3` on `Fin 4 → ZMod 2` (`k = 4, t = 2, r = 2, b = 3`). -/
def fig_3_witness : Set ((Fin 4 → ZMod 2) × (Fin 2 → ZMod 2)) :=
  Set.range fun x : Fin 4 → ZMod 2 ↦ (x, fig_3_red x)

theorem fig_3_isIndepSet :
    (functionDepGraph (TauCeti.bSymbolWeight 3 (α := ZMod 2)) 3 2 2).IsIndepSet fig_3_witness := by
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hne
  have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (by subst h; rfl)
  rw [functionDepGraph_adj]
  rintro ⟨_, h1 | ⟨hf, hd⟩⟩
  · exact hx_ne h1
  · dsimp only at hf hd
    rw [bSymbolDist_eq_bSymbolDist3_6, pairWord_eq_pair4_2, pairWord_eq_pair4_2] at hd
    rw [bSymbolWeight_eq_bSymbolWeight3_4, bSymbolWeight_eq_bSymbolWeight3_4] at hf
    have hcheck : ∀ u v : Fin 4 → ZMod 2,
        bSymbolWeight3_4 u ≠ bSymbolWeight3_4 v →
        5 ≤ bSymbolDist3_6 (pair4_2 u (fig_3_red u)) (pair4_2 v (fig_3_red v)) := by
      decide
    exact absurd (hcheck x₁ x₂ hf) (by omega)

theorem fig_3_ncard : fig_3_witness.ncard = 16 := by
  dsimp only [fig_3_witness]
  have hinj : Function.Injective (fun x : Fin 4 → ZMod 2 ↦ (x, fig_3_red x)) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  exact (Set.ncard_range_of_injective hinj).trans (by rw [Nat.card_eq_fintype_card]; decide)

/-- **Figure 3 Printed Red-Box Discrepancy**: In `fig_3.png`, the vertices `000000`
(`(![0, 0, 0, 0], ![0, 0])`) and `000110` (`(![0, 0, 0, 1], ![1, 0])`) are both highlighted in red
(and row `0101` has two red boxes `010100` and `010110` while row `0110` has none); however,
`wt_3(0000) = 0 ≠ 3 = wt_3(0001)` and `d_3(000000, 000110) = 4 < 5 = 2 * 2 + 1`, so `000000` and
`000110` are adjacent in `G_{wt_3}^3(4, 2, 2)`. -/
theorem fig_3_printed_boxes_not_indep :
    let v₀ : (Fin 4 → ZMod 2) × (Fin 2 → ZMod 2) := (![0, 0, 0, 0], ![0, 0])
    let v₁ : (Fin 4 → ZMod 2) × (Fin 2 → ZMod 2) := (![0, 0, 0, 1], ![1, 0])
    TauCeti.bSymbolWeight 3 v₀.1 = 0 ∧
      TauCeti.bSymbolWeight 3 v₁.1 = 3 ∧
      TauCeti.bSymbolDist 3 (pairWord v₀) (pairWord v₁) = 4 ∧
      (functionDepGraph (TauCeti.bSymbolWeight 3 (α := ZMod 2)) 3 2 2).Adj v₀ v₁ := by
  intro v₀ v₁
  have hw0 : TauCeti.bSymbolWeight 3 v₀.1 = 0 := by
    rw [bSymbolWeight_eq_bSymbolWeight3_4]; decide
  have hw1 : TauCeti.bSymbolWeight 3 v₁.1 = 3 := by
    rw [bSymbolWeight_eq_bSymbolWeight3_4]; decide
  have hd : TauCeti.bSymbolDist 3 (pairWord v₀) (pairWord v₁) = 4 := by
    rw [bSymbolDist_eq_bSymbolDist3_6, pairWord_eq_pair4_2, pairWord_eq_pair4_2]
    decide
  have hne : v₀ ≠ v₁ := by
    intro h
    have hx := congrFun (congrArg Prod.fst h) 3
    revert hx; decide
  refine ⟨hw0, hw1, hd, ?_⟩
  rw [functionDepGraph_adj]
  exact ⟨hne, Or.inr ⟨by omega, by omega⟩⟩

end BinaryGraphExamples

end Papers.arxiv_2503_12894

