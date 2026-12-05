module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19470.LLPYBitRref

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Trace-Gram Inversion, Dual Scaling Units, and Systematic Dual Generator (Section 5)

This module constructs three polynomial-time building blocks for the Section 5 code family
`primalBitCode n` / `dualBitCode n` using the unified flat bit-string RREF `bitsRref`:

1. **Trace-Gram inversion** (`llpyTraceGramInvBits`, `llpyDualToPowerBits`): computes the inverse
   of the `t × t` binary trace Gram matrix `T_{a, c} = Tr(α^a α^c)` to convert trace-dual bits
   back to power-basis bits in polynomial time.
2. **Explicit dual nodal scaling units** (`llpyDualUnscaleBits`, `llpyDualScaleBits`): computes
   the barycentric scaling units `FoldedRS.frsDualScale` and their inverses in `llpyField n`.
3. **Systematic RREF generator of `dualBitCode n`** (`llpyDualGenRref`): computes a full-rank
   `(K_⊥ t) × (n m t)` RREF generator matrix and pivot columns for `dualBitCode n`, enabling
   exact zero-ancilla `|C^⊥⟩` state preparation in `LLPYOracle.lean`.

## Main definitions

* `Papers.arxiv_2504_19470.LLPY.llpyDualToPowerBits`: converts trace-dual bits to power bits.
* `Papers.arxiv_2504_19470.LLPY.llpyDualUnscaleBits`, `llpyDualScaleBits`: dual FRS nodal units.
* `Papers.arxiv_2504_19470.LLPY.llpyDualGenRref`: systematic RREF generator for `dualBitCode n`.

## Main results

* `Papers.arxiv_2504_19470.LLPY.llpyDualToPowerBits_spec`: exact inverse of trace-dual coords.
* `Papers.arxiv_2504_19470.LLPY.fieldOfBits_llpyDualScaleBits`: matches `FoldedRS.frsDualScale`.
* `Papers.arxiv_2504_19470.LLPY.llpyDualGenRref_spec`: full-rank systematic basis of
  `dualBitCode n`.
* `Papers.arxiv_2504_19470.LLPY.computableInPolyTime_llpyDualToPowerBits`,
  `computableInPolyTime_llpyDualScaleBits`, `computableInPolyTime_llpyDualGenRref`.
-/

public section

namespace Papers.arxiv_2504_19470

namespace LLPY

open Finset Turing.MultiTapeTM
open scoped BigOperators Polynomial

/-! ### 1. Row-Space Preservation and Full-Rank RREF Lemmas -/

section RrefRowSpace

variable {F : Type*} [Field F] [DecidableEq F]

/-- Elementary row operations in `rrefStep` preserve the row span `Submodule.span F (Set.range)`. -/
theorem span_rows_rrefStep {R C : ℕ} (st : RrefState F R C) (c : Fin C) :
    Submodule.span F (Set.range (rrefStep st c).mat) = Submodule.span F (Set.range st.mat) := by
  rw [rrefStep_eq]
  split_ifs with hnr
  · cases hfp : findPivotRow st.mat st.nextRow c with
    | none => rfl
    | some r₀ =>
      dsimp only
      have hpiv_ne : st.mat r₀ c ≠ 0 := (findPivotRow_some_spec hfp).2
      let rPiv : Fin R := ⟨st.nextRow, hnr⟩
      let mSwap : Fin R → Fin C → F := fun r j =>
        if r = rPiv then st.mat r₀ j else if r = r₀ then st.mat rPiv j else st.mat r j
      let mNorm : Fin R → Fin C → F := fun r j =>
        if r = rPiv then (mSwap rPiv c)⁻¹ * mSwap rPiv j else mSwap r j
      let mElim : Fin R → Fin C → F := fun r j =>
        if r = rPiv then mNorm rPiv j else mNorm r j - mNorm r c * mNorm rPiv j
      have hspan_swap :
          Submodule.span F (Set.range mSwap) = Submodule.span F (Set.range st.mat) := by
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ ⟨r, rfl⟩
          have hr_eq : mSwap r = if r = rPiv then st.mat r₀
              else if r = r₀ then st.mat rPiv else st.mat r := by
            ext j; dsimp only [mSwap]; split_ifs <;> rfl
          rw [hr_eq]
          split_ifs <;> exact Submodule.subset_span ⟨_, rfl⟩
        · rintro _ ⟨r, rfl⟩
          by_cases h1 : r = rPiv
          · subst h1
            have : st.mat rPiv = mSwap r₀ := by
              ext j; dsimp only [mSwap]; by_cases h2 : r₀ = rPiv <;> simp [h2]
            rw [this]; exact Submodule.subset_span ⟨r₀, rfl⟩
          · by_cases h2 : r = r₀
            · have : st.mat r = mSwap rPiv := by ext j; simp [mSwap, h2]
              rw [this]; exact Submodule.subset_span ⟨rPiv, rfl⟩
            · have : st.mat r = mSwap r := by ext j; simp [mSwap, h1, h2]
              rw [this]; exact Submodule.subset_span ⟨r, rfl⟩
      have hmswap_piv : mSwap rPiv c = st.mat r₀ c := by simp [mSwap]
      have hspan_norm :
          Submodule.span F (Set.range mNorm) = Submodule.span F (Set.range mSwap) := by
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ ⟨r, rfl⟩
          by_cases h1 : r = rPiv
          · subst h1
            have : mNorm rPiv = (mSwap rPiv c)⁻¹ • mSwap rPiv := by ext j; simp [mNorm]
            rw [this]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨rPiv, rfl⟩)
          · have : mNorm r = mSwap r := by ext j; simp [mNorm, h1]
            rw [this]; exact Submodule.subset_span ⟨r, rfl⟩
        · rintro _ ⟨r, rfl⟩
          by_cases h1 : r = rPiv
          · subst h1
            have : mSwap rPiv = (mSwap rPiv c) • mNorm rPiv := by
              ext j; simp only [mNorm, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
              rw [← mul_assoc, mul_inv_cancel₀ (hmswap_piv ▸ hpiv_ne), one_mul]
            rw [this]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨rPiv, rfl⟩)
          · have : mSwap r = mNorm r := by ext j; simp [mNorm, h1]
            rw [this]; exact Submodule.subset_span ⟨r, rfl⟩
      have hspan_elim :
          Submodule.span F (Set.range mElim) = Submodule.span F (Set.range mNorm) := by
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ ⟨r, rfl⟩
          by_cases h1 : r = rPiv
          · subst h1
            have : mElim rPiv = mNorm rPiv := by ext j; simp [mElim]
            rw [this]; exact Submodule.subset_span ⟨rPiv, rfl⟩
          · have : mElim r = mNorm r - mNorm r c • mNorm rPiv := by ext j; simp [mElim, h1]
            rw [this]
            exact Submodule.sub_mem _ (Submodule.subset_span ⟨r, rfl⟩)
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨rPiv, rfl⟩))
        · rintro _ ⟨r, rfl⟩
          by_cases h1 : r = rPiv
          · subst h1
            have : mNorm rPiv = mElim rPiv := by ext j; simp [mElim]
            rw [this]; exact Submodule.subset_span ⟨rPiv, rfl⟩
          · have : mNorm r = mElim r + mNorm r c • mElim rPiv := by ext j; simp [mElim, h1]
            rw [this]
            exact Submodule.add_mem _ (Submodule.subset_span ⟨r, rfl⟩)
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨rPiv, rfl⟩))
      exact hspan_elim.trans (hspan_norm.trans hspan_swap)
  · rfl

/-- `matRref` preserves the row span over `F`. -/
theorem span_rows_matRref {R C : ℕ} (mat : Fin R → Fin C → F) (elimCols : ℕ) (he : elimCols ≤ C) :
    Submodule.span F (Set.range (matRref mat elimCols he).mat) =
      Submodule.span F (Set.range mat) := by
  simp only [matRref_eq]
  suffices ∀ (l : List (Fin elimCols)) (init : RrefState F R C),
      Submodule.span F (Set.range (l.foldl (fun s c => rrefStep s (Fin.castLE he c)) init).mat) =
        Submodule.span F (Set.range init.mat) from
    this (List.finRange elimCols) ⟨0, mat, []⟩
  intro l
  induction l with
  | nil => intro _; rfl
  | cons c l ih =>
    intro init
    simp only [List.foldl_cons]
    exact (ih _).trans (span_rows_rrefStep init (Fin.castLE he c))

/-- If the left `R × R` block of an `R × C` matrix `mat` (`R ≤ C`) has trivial kernel, then
`matRref mat R hRC` reduces the left `R × R` block to the exact identity matrix. -/
theorem matRref_left_eq_one_of_ker_eq_bot {R C : ℕ} (mat : Fin R → Fin C → F) (hRC : R ≤ C)
    (hker : ∀ x : Fin R → F, (∀ r : Fin R, ∑ c : Fin R, mat r (Fin.castLE hRC c) * x c = 0) →
      x = 0) :
    ∀ r c : Fin R,
      (matRref mat R hRC).mat r (Fin.castLE hRC c) = if r = c then 1 else 0 := by
  set st := matRref mat R hRC
  have hinv := matRref_inv mat hRC
  -- Every column `c < R` must be a pivot column (else `rrefFreeVec` gives a nonzero kernel vec).
  have hall_piv : ∀ c : Fin R, Fin.castLE hRC c ∈ st.pivots.map Prod.snd := by
    intro c
    by_contra hfree
    have hmem := rrefFreeVec_mem_ker mat hRC (cStar := Fin.castLE hRC c) c.2 hfree
    let x : Fin R → F := fun j => rrefFreeVec st (Fin.castLE hRC c) (Fin.castLE hRC j)
    have hx_ker : ∀ r : Fin R, ∑ j : Fin R, mat r (Fin.castLE hRC j) * x j = 0 := fun r => by
      have hr := hmem r
      have hsplit : ∑ k : Fin C, mat r k * rrefFreeVec st (Fin.castLE hRC c) k =
          ∑ j : Fin R, mat r (Fin.castLE hRC j) * x j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin C => (k : ℕ) < R)]
        have hhi : ∑ k ∈ Finset.univ.filter (fun k : Fin C => ¬(k : ℕ) < R),
            mat r k * rrefFreeVec st (Fin.castLE hRC c) k = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hge : R ≤ (k : ℕ) := by have := (Finset.mem_filter.mp hk).2; omega
          have hne : k ≠ Fin.castLE hRC c := fun h => by
            have := congrArg Fin.val h; simp only [Fin.val_castLE] at this; omega
          have hkf : k ∉ st.pivots.map Prod.snd := fun hm => by
            obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
            have := hinv.pivots_col_lt p hp; subst hpe; omega
          rw [rrefFreeVec_other_free hne hkf, mul_zero]
        rw [hhi, add_zero]
        refine Finset.sum_bij (fun k hk => ⟨(k : ℕ), (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := R)) h))
          (fun j _ => ⟨Fin.castLE hRC j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [← hsplit]; exact hr
    have hx0 := hker x hx_ker
    have hxc : x c = 1 := rrefFreeVec_self st (Fin.castLE hRC c)
    have : (1 : F) = 0 := by rw [← hxc, hx0]; rfl
    exact one_ne_zero this
  -- Since `st.pivots.map Prod.snd` has `Nodup`, length `≤ R`, and contains all `R` cols `< R`,
  -- `st.nextRow = R` and `rrefStep` must increment `nextRow` at every single step `k < R`!
  have hlen_piv : st.pivots.length = R := by
    have hle : st.pivots.length ≤ R := by rw [hinv.pivots_len]; exact hinv.nextRow_le
    have hge : R ≤ (st.pivots.map Prod.snd).length := by
      have hsub : (Finset.univ.image (Fin.castLE hRC)) ⊆ (st.pivots.map Prod.snd).toFinset := by
        intro x hx; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
        exact List.mem_toFinset.mpr (hall_piv c)
      calc R = (Finset.univ : Finset (Fin R)).card := (Fintype.card_fin R).symm
        _ = (Finset.univ.image (Fin.castLE hRC)).card :=
            (Finset.card_image_of_injective _ (Fin.castLE_injective hRC)).symm
        _ ≤ (st.pivots.map Prod.snd).toFinset.card := Finset.card_le_card hsub
        _ ≤ (st.pivots.map Prod.snd).length := List.toFinset_card_le _
    rw [List.length_map] at hge
    omega
  -- Show `(c, Fin.castLE hRC c) ∈ st.pivots` for every `c : Fin R`.
  have hstep_nr : ∀ (s : RrefState F R C) (col : Fin C),
      (rrefStep s col).nextRow ≤ s.nextRow + 1 := fun s col => by
    simp only [rrefStep_eq]
    split_ifs
    · cases findPivotRow s.mat s.nextRow col <;> simp
    · omega
  have hfold_nr : ∀ (l : List (Fin R)) (init : RrefState F R C),
      (l.foldl (fun s col => rrefStep s (Fin.castLE hRC col)) init).nextRow ≤
        init.nextRow + l.length := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a l ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (rrefStep init (Fin.castLE hRC a))
      have h2 := hstep_nr init (Fin.castLE hRC a)
      omega
  have hdiag_mem : ∀ c : Fin R, (c, Fin.castLE hRC c) ∈ st.pivots := by
    -- Split `List.finRange R = pre ++ [c] ++ post`!
    intro c
    have hsplit : List.finRange R =
        (List.finRange c.1).map (Fin.castLE c.2.le) ++ c ::
          (List.finRange (R - c.1 - 1)).map fun j => ⟨c.1 + 1 + j.1, by omega⟩ := by
      refine List.ext_getElem (by simp; omega) fun i hi1 _ => ?_
      simp only [List.length_finRange] at hi1
      simp only [List.getElem_finRange]
      by_cases hi1' : i < c.1
      · rw [List.getElem_append_left (by simp [hi1'])]; simp
      · by_cases hi2' : i = c.1
        · subst hi2'; rw [List.getElem_append_right (by simp)]; simp
        · have hge : ((List.finRange c.1).map (Fin.castLE c.2.le)).length ≤ i := by simp; omega
          rw [List.getElem_append_right hge]
          have hsub : i - ((List.finRange c.1).map (Fin.castLE c.2.le)).length =
              (i - c.1 - 1) + 1 := by simp; omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_map, List.getElem_finRange]
          ext; simp only [Fin.val_cast]; omega
    set pre := (List.finRange c.1).map (Fin.castLE c.2.le)
    set post := (List.finRange (R - c.1 - 1)).map fun j : Fin (R - c.1 - 1) =>
      (⟨c.1 + 1 + j.1, by omega⟩ : Fin R)
    set sPre := pre.foldl (fun s col => rrefStep s (Fin.castLE hRC col)) ⟨0, mat, []⟩
    set sMid := rrefStep sPre (Fin.castLE hRC c)
    have hst_eq : st = post.foldl (fun s col => rrefStep s (Fin.castLE hRC col)) sMid := by
      change (List.finRange R).foldl _ _ = _
      rw [hsplit, List.foldl_append, List.foldl_cons]
    have hpre_le : sPre.nextRow ≤ c.1 := by
      have := hfold_nr pre ⟨0, mat, []⟩
      simp only [pre, List.length_map, List.length_finRange, zero_add] at this
      exact this
    have hmid_le : sMid.nextRow ≤ sPre.nextRow + 1 := hstep_nr sPre (Fin.castLE hRC c)
    have hst_le : st.nextRow ≤ sMid.nextRow + (R - c.1 - 1) := by
      rw [hst_eq]
      have := hfold_nr post sMid
      simp only [post, List.length_map, List.length_finRange] at this
      exact this
    have hst_nr : st.nextRow = R := by rw [← hinv.pivots_len, hlen_piv]
    have hsPre_eq : sPre.nextRow = c.1 := by omega
    have hsMid_eq : sMid.nextRow = c.1 + 1 := by omega
    have hmem_mid : (c, Fin.castLE hRC c) ∈ sMid.pivots := by
      simp only [sMid, rrefStep_eq] at hsMid_eq ⊢
      have hnr : sPre.nextRow < R := by omega
      rw [dite_eq_left hnr] at hsMid_eq ⊢
      cases hfp : findPivotRow sPre.mat sPre.nextRow (Fin.castLE hRC c) with
      | none => rw [hfp] at hsMid_eq; dsimp only at hsMid_eq; omega
      | some r0 =>
        simp only [List.mem_append, List.mem_singleton]
        right
        exact Prod.ext (Fin.ext hsPre_eq.symm) rfl
    -- Pivots list only grows during `post`!
    have hmono : ∀ (l : List (Fin R)) (init : RrefState F R C) (p : Fin R × Fin C),
        p ∈ init.pivots →
        p ∈ (l.foldl (fun s col => rrefStep s (Fin.castLE hRC col)) init).pivots := by
      intro l
      induction l with
      | nil => intro _ _ hp; exact hp
      | cons a l ih =>
        intro init p hp
        simp only [List.foldl_cons]
        refine ih _ p ?_
        simp only [rrefStep_eq]
        split_ifs
        · cases findPivotRow init.mat init.nextRow (Fin.castLE hRC a) with
          | none => exact hp
          | some _ => exact List.mem_append_left _ hp
        · exact hp
    rw [hst_eq]
    exact hmono post sMid _ hmem_mid
  intro r c
  exact hinv.pivot_unit (c, Fin.castLE hRC c) (hdiag_mem c) r

end RrefRowSpace

/-! ### 2. Trace-Gram Inversion (`llpyDualToPowerBits`) -/

/-- Flat `t × (2t)` binary augmented matrix `[T | I_t]` where `T_{a, c} = Tr(α^a α^c)`. -/
@[expose] def llpyTraceGramAug (n : ℕ) : List Bool :=
  let t := llpyT n
  let p := llpyIrredBits n
  matBuild t (2 * t) fun r c =>
    if c < t then [gf2TraceBit p (gf2FieldMul p (gf2Monomial t r) (gf2Monomial t c))]
    else [decide (c - t = r)]

/-- RREF of `[T | I_t]`, whose right `t × t` block is `T⁻¹` over `𝔽_2`. -/
@[expose] def llpyTraceGramInvBits (n : ℕ) : List Bool :=
  let t := llpyT n
  (bitsRref [false] t (2 * t) t (llpyTraceGramAug n)).1

/-- Convert trace-dual-basis bits `w` of length `t` to power-basis bits via `T⁻¹ * w`. -/
@[expose] def llpyDualToPowerBits (n : ℕ) (w : List Bool) : List Bool :=
  let t := llpyT n
  let inv := llpyTraceGramInvBits n
  (List.range t).map fun c =>
    (List.range t).foldl
      (fun acc a => xor acc ((matSlice inv (2 * t) 1 c (t + a)).getD 0 false && w.getD a false))
      false

theorem length_llpyDualToPowerBits (n : ℕ) (w : List Bool) :
    (llpyDualToPowerBits n w).length = llpyT n := by
  simp [llpyDualToPowerBits]

theorem llpyDualToPowerBits_spec (n : ℕ) {w : List Bool} {y : llpyField n}
    (hw : ∀ a : Fin (llpyT n), bitToZ2 (w.getD a.1 false) = (llpyDualBasis n).repr y a) :
    fieldOfBits n (llpyDualToPowerBits n w) = y := by
  let t := llpyT n
  have haug_len : (llpyTraceGramAug n).length = t * (2 * t) := by
    have h1 := length_matBuild (R := t) (C := 2 * t) (t := 1)
      (f := fun r c =>
        if c < t then
          [gf2TraceBit (llpyIrredBits n)
            (gf2FieldMul (llpyIrredBits n) (gf2Monomial t r) (gf2Monomial t c))]
        else [decide (c - t = r)])
      (fun _ _ _ _ => by split_ifs <;> rfl)
    simpa [llpyTraceGramAug, t] using h1
  have hspec := bitsRref_spec_zmod2 t (2 * t) t (by omega) (llpyTraceGramAug n) haug_len
  set mat : Fin t → Fin (2 * t) → ZMod 2 :=
    fun r c => bitToZ2 ((llpyTraceGramAug n).getD (r.1 * (2 * t) + c.1) false)
  set st := matRref mat t (by omega)
  have hmat_entry : ∀ (r : Fin t) (c : Fin (2 * t)),
      mat r c = if hc : (c : ℕ) < t then
          Algebra.trace (ZMod 2) (llpyField n)
            (llpyPowerBasis n r * llpyPowerBasis n ⟨c.1, hc⟩)
        else if (c : ℕ) - t = (r : ℕ) then 1 else 0 := fun r c => by
    have hcell_len : ∀ r' < t, ∀ c' < 2 * t,
        ((if c' < t then
          [gf2TraceBit (llpyIrredBits n)
            (gf2FieldMul (llpyIrredBits n) (gf2Monomial t r') (gf2Monomial t c'))]
        else [decide (c' - t = r')]) : List Bool).length = 1 :=
      fun _ _ _ _ => by split_ifs <;> rfl
    have hms := matSlice_matBuild hcell_len r.2 c.2
    have hget : (llpyTraceGramAug n).getD (r.1 * (2 * t) + c.1) false =
        (matSlice (llpyTraceGramAug n) (2 * t) 1 r.1 c.1).getD 0 false := by
      simp only [matSlice_eq]
      rw [mul_one, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
        ite_eq_left (by omega), List.getElem?_drop, add_zero]
    dsimp only [mat]
    rw [hget]
    change bitToZ2 ((matSlice (matBuild t (2 * t) _) (2 * t) 1 r.1 c.1).getD 0 false) = _
    rw [hms]
    by_cases hc : (c : ℕ) < t
    · rw [ite_eq_left hc, dite_eq_left hc, List.getD_cons_zero]
      have h1 := fieldOfBits_gf2Monomial n r
      have h2 := fieldOfBits_gf2Monomial n ⟨c.1, hc⟩
      rw [bitToZ2_gf2TraceBit, fieldOfBits_gf2FieldMul]
      dsimp only [t]
      rw [h1, h2]
    · rw [ite_eq_right hc, dite_eq_right hc, List.getD_cons_zero]
      by_cases he : (c : ℕ) - t = (r : ℕ) <;> simp [he, bitToZ2_eq]
  -- Left `t × t` block has trivial kernel because `llpyDualBasis n` is a basis.
  have hker : ∀ x : Fin t → ZMod 2,
      (∀ r : Fin t, ∑ c : Fin t, mat r (Fin.castLE (by omega) c) * x c = 0) → x = 0 := by
    intro x hx
    let z : llpyField n := ∑ c : Fin t, x c • llpyPowerBasis n c
    have hz_dual : ∀ r : Fin t, (llpyDualBasis n).repr z r = 0 := fun r => by
      have htr := sum_power_mul_dual_eq_trace n (llpyPowerBasis n r) z
      have hlhs : ∑ a : Fin t, (llpyPowerBasis n).repr (llpyPowerBasis n r) a *
          (llpyDualBasis n).repr z a = (llpyDualBasis n).repr z r := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro a _ har; simp [har]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hlhs, htr, show z = ∑ c : Fin t, x c • llpyPowerBasis n c from rfl,
        Finset.mul_sum, map_sum]
      have hterm : ∀ c : Fin t,
          Algebra.trace (ZMod 2) (llpyField n) (llpyPowerBasis n r * (x c • llpyPowerBasis n c)) =
          mat r (Fin.castLE (by omega) c) * x c := fun c => by
        have hc_lt : (Fin.castLE (by omega : t ≤ 2 * t) c : ℕ) < t := c.2
        rw [mul_smul_comm, map_smul, smul_eq_mul, hmat_entry r (Fin.castLE (by omega) c),
          dite_eq_left hc_lt, mul_comm]
        simp only [Fin.val_castLE, Fin.eta]
      simp_rw [hterm]
      exact hx r
    have hz0 : z = 0 := (llpyDualBasis n).repr.injective (by rw [map_zero]; ext r; exact hz_dual r)
    ext c
    have hrep := congrArg (fun u => (llpyPowerBasis n).repr u c) hz0
    dsimp only [z] at hrep
    rw [map_sum, map_zero,
      show (∑ i : Fin t, (llpyPowerBasis n).repr (x i • llpyPowerBasis n i)) c =
        ∑ i : Fin t, ((llpyPowerBasis n).repr (x i • llpyPowerBasis n i)) c from
      map_sum (Finsupp.applyAddHom c) _ _] at hrep
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul] at hrep
    rw [Finset.sum_eq_single c] at hrep
    · simpa using hrep
    · intro a _ hac; simp [hac]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hleft_id := matRref_left_eq_one_of_ker_eq_bot mat (by omega) hker
  -- Vector `u = [powRepr y | dualRepr y]` lies in `ker mat`, hence in `ker st.mat`!
  let u : Fin (2 * t) → ZMod 2 := fun k =>
    if hk : (k : ℕ) < t then (llpyPowerBasis n).repr y ⟨k.1, hk⟩
    else (llpyDualBasis n).repr y ⟨k.1 - t, by omega⟩
  have hu_ker : ∀ r : Fin t, ∑ k : Fin (2 * t), mat r k * u k = 0 := fun r => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (2 * t) => (k : ℕ) < t)]
    have hL : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * t) => (k : ℕ) < t), mat r k * u k =
        (llpyDualBasis n).repr y r := by
      have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * t) => (k : ℕ) < t), mat r k * u k =
          ∑ c : Fin t, Algebra.trace (ZMod 2) (llpyField n)
            (llpyPowerBasis n r * ((llpyPowerBasis n).repr y c • llpyPowerBasis n c)) := by
        refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := t)) h))
          (fun c _ => ⟨⟨c.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
          fun k hk => ?_
        have hkt : (k : ℕ) < t := (Finset.mem_filter.mp hk).2
        rw [hmat_entry r k, dite_eq_left hkt, mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
        simp [u, hkt]
      rw [hbij, ← map_sum, ← Finset.mul_sum, (llpyPowerBasis n).sum_repr y,
        mul_comm (llpyPowerBasis n r) y]
      exact (llpyDualBasis_repr_apply n y r).symm
    have hR : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * t) => ¬(k : ℕ) < t), mat r k * u k =
        (llpyDualBasis n).repr y r := by
      rw [Finset.sum_eq_single (⟨t + r.1, by omega⟩ : Fin (2 * t))]
      · rw [hmat_entry r ⟨t + r.1, by omega⟩,
          dite_eq_right (by dsimp only; omega),
          ite_eq_left (by dsimp only; omega : (⟨t + r.1, by omega⟩ : Fin (2 * t)).1 - t = r.1),
          one_mul]
        simp [u]
      · intro k hk hne
        have hge : t ≤ (k : ℕ) := by have := (Finset.mem_filter.mp hk).2; omega
        rw [hmat_entry r k, dite_eq_right (by omega),
          ite_eq_right (fun h => hne (Fin.ext (by dsimp only; omega))), zero_mul]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩) hnot
    rw [hL, hR]
    exact CharTwo.add_self_eq_zero _
  have hst_ker := (matRref_hom_iff (elimCols := t) mat (by omega) u).mpr hu_ker
  -- Deduce `powRepr y c = ∑ a, st.mat c (t + a) * dualRepr y a` for every `c : Fin t`!
  have hpow_eq : ∀ c : Fin t,
      (llpyPowerBasis n).repr y c =
        ∑ a : Fin t, st.mat c ⟨t + a.1, by omega⟩ * (llpyDualBasis n).repr y a := fun c => by
    have hr := hst_ker c
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (2 * t) => (k : ℕ) < t)]
      at hr
    have hL : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * t) => (k : ℕ) < t), st.mat c k * u k =
        (llpyPowerBasis n).repr y c := by
      rw [Finset.sum_eq_single (Fin.castLE (by omega) c)]
      · rw [hleft_id c c, ite_eq_left rfl, one_mul]; simp [u, c.2]
      · intro k hk hne
        have hkt : (k : ℕ) < t := (Finset.mem_filter.mp hk).2
        have hce : k = Fin.castLE (by omega) ⟨k.1, hkt⟩ := rfl
        rw [hce, hleft_id c ⟨k.1, hkt⟩, ite_eq_right (fun h => hne (Fin.ext (by
          simpa using congrArg Fin.val h.symm))), zero_mul]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (Fin.castLE (by omega) c), c.2⟩) hnot
    have hR : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * t) => ¬(k : ℕ) < t), st.mat c k * u k =
        ∑ a : Fin t, st.mat c ⟨t + a.1, by omega⟩ * (llpyDualBasis n).repr y a := by
      refine Finset.sum_bij (fun k hk => ⟨k.1 - t, by have := k.2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ h => by
          have h1 : t ≤ (k₁ : ℕ) := by have := (Finset.mem_filter.mp hk₁).2; omega
          have h2 : t ≤ (k₂ : ℕ) := by have := (Finset.mem_filter.mp hk₂).2; omega
          exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        (fun a _ => ⟨⟨t + a.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
        fun k hk => by
          have hge : t ≤ (k : ℕ) := by have := (Finset.mem_filter.mp hk).2; omega
          have hke : (⟨t + (k.1 - t), by omega⟩ : Fin (2 * t)) = k := Fin.ext (by dsimp only; omega)
          rw [hke]; simp [u, show ¬(k : ℕ) < t by omega]
    rw [hL, hR] at hr
    have hneg := eq_neg_of_add_eq_zero_left hr
    rwa [CharTwo.neg_eq] at hneg
  -- Match `llpyDualToPowerBits n w` with `bitsOfField n y`!
  have hbits_eq : llpyDualToPowerBits n w = bitsOfField n y := by
    refine List.ext_getElem (by rw [length_llpyDualToPowerBits, length_bitsOfField])
      fun c hc1 hc2 => ?_
    have hct : c < t := by simpa [llpyDualToPowerBits] using hc1
    rw [bitsOfField_getElem n y hct]
    simp only [llpyDualToPowerBits, List.getElem_map, List.getElem_range]
    rw [← z2ToBit_bitToZ2 ((List.range t).foldl _ false)]
    congr 1
    have hfold : ∀ (m : ℕ) (f : ℕ → Bool),
        bitToZ2 ((List.range m).foldl (fun acc a => xor acc (f a)) false) =
          ∑ a ∈ Finset.range m, bitToZ2 (f a) := by
      intro m f; induction m with
      | zero => simp [bitToZ2_eq]
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          bitToZ2_xor, ih, Finset.sum_range_succ]
    rw [hfold, ← Fin.sum_univ_eq_sum_range, hpow_eq ⟨c, hct⟩]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [bitToZ2_and, hw a]
    congr 1
    have hslice := hspec.2.2 ⟨c, hct⟩ ⟨t + a.1, by omega⟩
    have hget : (matSlice (llpyTraceGramInvBits n) (2 * t) 1 c (t + a.1)).getD 0 false =
        (llpyTraceGramInvBits n).getD (c * (2 * t) + (t + a.1)) false := by
      simp only [matSlice_eq]
      rw [mul_one, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
        ite_eq_left (by omega), List.getElem?_drop, add_zero]
    rw [hget]
    exact hslice
  rw [hbits_eq, fieldOfBits_bitsOfField]

theorem computableInPolyTime_llpyTraceGramInvBits :
    ComputableInPolyTime llpyTraceGramInvBits encUnary encBits := by
  have ht := computableInPolyTime_llpyT
  have hp := computableInPolyTime_llpyIrredBits
  have haug : ComputableInPolyTime llpyTraceGramAug encUnary encBits := by
    unfold llpyTraceGramAug; simp only [matBuild_eq]
    let encNR := encPair encUnary encUnary
    let encNRC := encPair encNR encUnary
    have hcell : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ =>
          if q.2 < llpyT q.1.1 then
            [gf2TraceBit (llpyIrredBits q.1.1)
              (gf2FieldMul (llpyIrredBits q.1.1)
                (gf2Monomial (llpyT q.1.1) q.1.2) (gf2Monomial (llpyT q.1.1) q.2))]
          else [decide (q.2 - llpyT q.1.1 = q.1.2)])
        encNRC (encList encBool) := by
      have hq1 := ComputableInPolyTime.fst encNR encUnary
      have hc := ComputableInPolyTime.snd encNR encUnary
      have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hq1
      have hr := (ComputableInPolyTime.snd encUnary encUnary).comp hq1
      have htn := ht.comp hn
      have hpn := hp.comp hn
      have hlt := ComputableInPolyTime.unary_lt.comp (hc.prod htn)
      have hmr := computableInPolyTime_gf2Monomial.comp (htn.prod hr)
      have hmc := computableInPolyTime_gf2Monomial.comp (htn.prod hc)
      have hmul := computableInPolyTime_gf2FieldMul.comp (hpn.prod (hmr.prod hmc))
      have htr := computableInPolyTime_gf2TraceBit.comp (hpn.prod hmul)
      have hb1 := (ComputableInPolyTime.cons encBool).comp
        (htr.prod (ComputableInPolyTime.const []))
      have hdec : ComputableInPolyTime
          (fun q : (ℕ × ℕ) × ℕ => decide (q.2 - llpyT q.1.1 = q.1.2)) encNRC encBool := by
        fun_prop
      have hb2 := (ComputableInPolyTime.cons encBool).comp
        (hdec.prod (ComputableInPolyTime.const []))
      exact (hlt.ite' hb1 hb2).of_enc_eq fun _ => by simp
    have h2t1 : ComputableInPolyTime (fun q : ℕ × ℕ => 2 * llpyT q.1) encNR encUnary :=
      ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const 2).prod (ht.comp (ComputableInPolyTime.fst encUnary encUnary)))
    have hrow : ComputableInPolyTime
        (fun q : ℕ × ℕ =>
          (List.range (2 * llpyT q.1)).flatMap fun c =>
            if c < llpyT q.1 then
              [gf2TraceBit (llpyIrredBits q.1)
                (gf2FieldMul (llpyIrredBits q.1)
                  (gf2Monomial (llpyT q.1) q.2) (gf2Monomial (llpyT q.1) c))]
            else [decide (c - llpyT q.1 = q.2)])
        encNR (encList encBool) :=
      ComputableInPolyTime.flatMapWith hcell ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp h2t1)
    exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.flatMapWith hrow ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp ht))).of_enc_eq fun _ =>
      congrArg encBits (by simp only [Function.comp_def])
  unfold llpyTraceGramInvBits
  have h2t : ComputableInPolyTime (fun n => 2 * llpyT n) encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod ht)
  have hrref := computableInPolyTime_bitsRref.comp
    ((((ComputableInPolyTime.const [false]).prod (ht.prod h2t)).prod ht).prod haug)
  exact ((ComputableInPolyTime.fst encBits (encList encUnary)).comp hrref).of_enc_eq fun _ =>
    congrArg encBits (by simp only [Function.comp_def])

private def llpyDualBitStep (r : (ℕ × List Bool) × ℕ) (acc : Bool) (a : ℕ) : Bool :=
  xor acc ((matSlice (llpyTraceGramInvBits r.1.1) (2 * llpyT r.1.1) 1 r.2
    (llpyT r.1.1 + a)).getD 0 false && r.1.2.getD a false)

theorem computableInPolyTime_llpyDualToPowerBits :
    ComputableInPolyTime (fun q : ℕ × List Bool => llpyDualToPowerBits q.1 q.2)
      (encPair encUnary encBits) encBits := by
  unfold llpyDualToPowerBits
  let encQ := encPair encUnary encBits
  have hn := ComputableInPolyTime.fst encUnary encBits
  have hw := ComputableInPolyTime.snd encUnary encBits
  have ht := computableInPolyTime_llpyT.comp hn
  have hinv := computableInPolyTime_llpyTraceGramInvBits.comp hn
  let encR := encPair encQ encUnary
  have hr1 := ComputableInPolyTime.fst encQ encUnary
  have hr2 := ComputableInPolyTime.snd encQ encUnary
  have hbit : ComputableInPolyTime
      (fun r : (ℕ × List Bool) × ℕ =>
        (List.range (llpyT r.1.1)).foldl (llpyDualBitStep r) false)
      encR encBool := by
    let encS := encPair (encPair encR encBool) encUnary
    have hs1 := ComputableInPolyTime.fst (encPair encR encBool) encUnary
    have ha := ComputableInPolyTime.snd (encPair encR encBool) encUnary
    have hpar := (ComputableInPolyTime.fst encR encBool).comp hs1
    have hacc := (ComputableInPolyTime.snd encR encBool).comp hs1
    have htn := (ht.comp hr1).comp hpar
    have hinv' := (hinv.comp hr1).comp hpar
    have h2t : ComputableInPolyTime (fun s : (((ℕ × List Bool) × ℕ) × Bool) × ℕ =>
        2 * llpyT s.1.1.1.1) encS encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod htn)
    have hc := (hr2.comp hpar)
    have hcol : ComputableInPolyTime (fun s : (((ℕ × List Bool) × ℕ) × Bool) × ℕ =>
        llpyT s.1.1.1.1 + s.2) encS encUnary :=
      ComputableInPolyTime.unary_add.comp (htn.prod ha)
    have hsl := computableInPolyTime_matSlice hinv' h2t (ComputableInPolyTime.const 1) hc hcol
    have hmbit := ComputableInPolyTime.bitsGetDWithInput hsl (ComputableInPolyTime.const 0) false
    have hwbit := ComputableInPolyTime.bitsGetDWithInput ((hw.comp hr1).comp hpar) ha false
    have hstep : ComputableInPolyTime
        (fun s : (((ℕ × List Bool) × ℕ) × Bool) × ℕ => llpyDualBitStep s.1.1 s.1.2 s.2)
        encS encBool :=
      (ComputableInPolyTime.bool_xor.comp
        (hacc.prod (ComputableInPolyTime.bool_and.comp (hmbit.prod hwbit)))).of_enc_eq
        fun _ => congrArg encBool (by simp only [Function.comp_def, llpyDualBitStep])
    have hlist : ComputableInPolyTime (fun r : (ℕ × List Bool) × ℕ => List.range (llpyT r.1.1))
        encR (encList encUnary) :=
      (ComputableInPolyTime.range.comp (ht.comp hr1)).of_enc_eq fun _ =>
        congrArg (encList encUnary) (by simp only [Function.comp_def])
    have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
      (encIn := encR) (encP := encR) (encA := encUnary) (encL := encList encUnary) (encB := encBool)
      (par := fun r => r) (list := fun r => List.range (llpyT r.1.1)) (init := fun _ => false)
      (step := llpyDualBitStep)
      ComputableInPolyTime.id' hlist
      (ComputableInPolyTime.const (encIn := encR) (encOut := encBool) false) hstep
      (growth := fun _ => 0)
      (ComputableInPolyTime.const (encIn := encR) (encOut := encUnary) 0).polyBounded
      (fun _ _ _ _ => by simp [encBool_apply])
    exact hfold
  have hmap := ComputableInPolyTime.mapWith hbit ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp ht)
  exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp hmap).of_enc_eq fun _ =>
    congrArg encBits (by simp only [Function.comp_def]; rfl)

/-! ### 3. Explicit Dual Nodal Scaling Units (`llpyDualScaleBits`) -/

/-- Bit representation of `γ_n ^ k` in `llpyField n` (length `llpyT n`). -/
@[expose] def llpyGenPowBits (n k : ℕ) : List Bool :=
  gf2FieldPow (llpyIrredBits n) (llpyGenBits n) k

theorem fieldOfBits_llpyGenPowBits (n k : ℕ) :
    fieldOfBits n (llpyGenPowBits n k) = (llpyGen n) ^ k := by
  rw [llpyGenPowBits, fieldOfBits_gf2FieldPow, ← llpyGen_eq]

theorem length_llpyGenPowBits (n k : ℕ) : (llpyGenPowBits n k).length = llpyT n := by
  have ht : 0 < llpyT n := by have := eight_le_llpyT n; omega
  have hp : (llpyIrredBits n).length = llpyT n := length_llpyIrredBits n
  unfold llpyGenPowBits; simp only [gf2FieldPow_eq]
  rw [hp]
  suffices ∀ (l init : List Bool), init.length = llpyT n →
      (l.foldl (fun acc bit =>
        let sq := gf2FieldMul (llpyIrredBits n) acc acc
        if bit then gf2FieldMul (llpyIrredBits n) sq (llpyGenBits n) else sq) init).length =
      llpyT n from
    this k.bits.reverse (gf2One (llpyT n)) (by simp [gf2One_eq]; omega)
  intro l
  induction l with
  | nil => intro init h; exact h
  | cons b l ih =>
    intro init _
    simp only [List.foldl_cons]
    refine ih _ ?_
    cases b <;> simp [gf2FieldMul_eq, length_gf2Mod (by omega : 0 < (llpyIrredBits n).length), hp]

/-- Bit representation of `(frsDualScale (injective_llpyGen_pow n) i j)⁻¹` at flat index
`idx = i * llpyM n + j`: `∏_{u < m n, u ≠ idx} (γ^idx + γ^u)`. -/
@[expose] def llpyDualUnscaleBits (n idx : ℕ) : List Bool :=
  let p := llpyIrredBits n
  let t := llpyT n
  let N := llpyM n * n
  let xIdx := llpyGenPowBits n idx
  (List.range N).foldl
    (fun acc u => if u = idx then acc else gf2FieldMul p acc (gf2Add xIdx (llpyGenPowBits n u)))
    (gf2One t)

/-- Bit representation of `frsDualScale (injective_llpyGen_pow n) i j` at flat index `idx`. -/
@[expose] def llpyDualScaleBits (n idx : ℕ) : List Bool :=
  gf2FieldInv (llpyIrredBits n) (llpyDualUnscaleBits n idx)

theorem fieldOfBits_llpyDualUnscaleBits (n : ℕ) (i : Fin n) (j : Fin (llpyM n)) :
    fieldOfBits n (llpyDualUnscaleBits n ((i : ℕ) * llpyM n + (j : ℕ))) =
      ↑(FoldedRS.frsDualScale (injective_llpyGen_pow n) i j)⁻¹ := by
  let idx := (i : ℕ) * llpyM n + (j : ℕ)
  let N := llpyM n * n
  have hfold : ∀ (k : ℕ) (init : List Bool),
      fieldOfBits n ((List.range k).foldl
        (fun acc u => if u = idx then acc
          else gf2FieldMul (llpyIrredBits n) acc
            (gf2Add (llpyGenPowBits n idx) (llpyGenPowBits n u))) init) =
      fieldOfBits n init *
        ∏ u ∈ (Finset.range k).erase idx, ((llpyGen n) ^ idx + (llpyGen n) ^ u) := by
    intro k
    induction k with
    | zero => intro init; simp
    | succ k ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hk : k = idx
      · rw [ite_eq_left hk, ih]
        congr 1
        have heq : (Finset.range (k + 1)).erase idx = (Finset.range k).erase idx := by
          ext u; simp only [Finset.mem_erase, Finset.mem_range]; omega
        rw [heq]
      · rw [ite_eq_right hk, fieldOfBits_gf2FieldMul, ih,
          fieldOfBits_gf2Add n (length_llpyGenPowBits n idx) (length_llpyGenPowBits n k),
          fieldOfBits_llpyGenPowBits, fieldOfBits_llpyGenPowBits]
        have heq : (Finset.range (k + 1)).erase idx = insert k ((Finset.range k).erase idx) := by
          ext u; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega
        rw [heq, Finset.prod_insert (by simp), mul_assoc, mul_comm ((llpyGen n) ^ idx + _)]
  unfold llpyDualUnscaleBits
  dsimp only
  rw [hfold, fieldOfBits_gf2One, one_mul]
  have hunit := TauCeti.coe_grsNodalUnit (injective_llpyGen_pow n)
    (FoldedRS.blockIndexEquiv (llpyM n) n (i, j))
  have hinv_eq : (↑(FoldedRS.frsDualScale (injective_llpyGen_pow n) i j)⁻¹ : llpyField n) =
      ∏ u ∈ Finset.univ.erase (FoldedRS.blockIndexEquiv (llpyM n) n (i, j)),
        ((llpyGen n) ^ idx - (llpyGen n) ^ (u : ℕ)) := by
    rw [Units.val_inv_eq_inv_val, FoldedRS.frsDualScale_eq, hunit, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun u _ => by rw [inv_inv, FoldedRS.blockIndexEquiv_val]
  rw [hinv_eq]
  have hbij_idx : (FoldedRS.blockIndexEquiv (llpyM n) n (i, j) : ℕ) = idx :=
    FoldedRS.blockIndexEquiv_val (llpyM n) n i j
  refine Finset.prod_bij (fun u hu => ⟨u, Finset.mem_range.mp (Finset.mem_of_mem_erase hu)⟩)
    (fun u hu => Finset.mem_erase.mpr
      ⟨fun h => (Finset.mem_erase.mp hu).1 (by
        have := congrArg Fin.val h; rwa [hbij_idx] at this), Finset.mem_univ _⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun u hu => ⟨u.1, Finset.mem_erase.mpr
      ⟨fun h => (Finset.mem_erase.mp hu).1 (Fin.ext (by rw [hbij_idx]; exact h)),
        Finset.mem_range.mpr u.2⟩, rfl⟩)
    fun u _ => by
      dsimp only
      have hchar : CharP (llpyField n) 2 :=
        charP_of_injective_algebraMap (algebraMap (ZMod 2) (llpyField n)).injective 2
      rw [sub_eq_add_neg, CharTwo.neg_eq]

theorem fieldOfBits_llpyDualScaleBits (n : ℕ) (i : Fin n) (j : Fin (llpyM n)) :
    fieldOfBits n (llpyDualScaleBits n ((i : ℕ) * llpyM n + (j : ℕ))) =
      (FoldedRS.frsDualScale (injective_llpyGen_pow n) i j : llpyField n) := by
  rw [llpyDualScaleBits, fieldOfBits_gf2FieldInv, fieldOfBits_llpyDualUnscaleBits,
    Units.val_inv_eq_inv_val, inv_inv]

theorem computableInPolyTime_llpyGenPowBits :
    ComputableInPolyTime (fun q : ℕ × ℕ => llpyGenPowBits q.1 q.2)
      (encPair encUnary encUnary) encBits := by
  unfold llpyGenPowBits
  have hn := ComputableInPolyTime.fst encUnary encUnary
  have hk := ComputableInPolyTime.snd encUnary encUnary
  have hp := computableInPolyTime_llpyIrredBits.comp hn
  have hg := computableInPolyTime_llpyGenBits.comp hn
  have hkb := ComputableInPolyTime.unary_to_binary.comp hk
  exact (computableInPolyTime_gf2FieldPow.comp ((hp.prod hg).prod hkb)).of_enc_eq fun _ =>
    congrArg encBits (by simp only [Function.comp_def])

private def llpyDualUnscaleStep (q : ℕ × ℕ) (acc : List Bool) (u : ℕ) : List Bool :=
  if u = q.2 then acc
  else gf2FieldMul (llpyIrredBits q.1) acc
    (gf2Add (llpyGenPowBits q.1 q.2) (llpyGenPowBits q.1 u))

theorem computableInPolyTime_llpyDualUnscaleBits :
    ComputableInPolyTime (fun q : ℕ × ℕ => llpyDualUnscaleBits q.1 q.2)
      (encPair encUnary encUnary) encBits := by
  unfold llpyDualUnscaleBits
  let encQ := encPair encUnary encUnary
  have hn := ComputableInPolyTime.fst encUnary encUnary
  have hp := computableInPolyTime_llpyIrredBits.comp hn
  have ht := computableInPolyTime_llpyT.comp hn
  have hm := computableInPolyTime_llpyM.comp hn
  have hN : ComputableInPolyTime (fun q : ℕ × ℕ => llpyM q.1 * q.1) encQ encUnary :=
    ComputableInPolyTime.unary_mul.comp (hm.prod hn)
  have hstep : ComputableInPolyTime
      (fun s : ((ℕ × ℕ) × List Bool) × ℕ => llpyDualUnscaleStep s.1.1 s.1.2 s.2)
      (encPair (encPair encQ encBits) encUnary) encBits := by
    have hs1 := ComputableInPolyTime.fst (encPair encQ encBits) encUnary
    have hu := ComputableInPolyTime.snd (encPair encQ encBits) encUnary
    have hpar := (ComputableInPolyTime.fst encQ encBits).comp hs1
    have hacc := (ComputableInPolyTime.snd encQ encBits).comp hs1
    have hidx' := (ComputableInPolyTime.snd encUnary encUnary).comp hpar
    have heq := hu.decide_eq' hidx'
    have hx := computableInPolyTime_llpyGenPowBits.comp hpar
    have hy := computableInPolyTime_llpyGenPowBits.comp ((hn.comp hpar).prod hu)
    have hadd := computableInPolyTime_gf2Add.comp (hx.prod hy)
    have hmul := computableInPolyTime_gf2FieldMul.comp ((hp.comp hpar).prod (hacc.prod hadd))
    exact (heq.ite' hacc hmul).of_enc_eq fun _ =>
      congrArg encBits (by simp only [Function.comp_def, decide_eq_true_eq, llpyDualUnscaleStep])
  have hgrowth : ComputableInPolyTime (fun q : ℕ × ℕ => llpyT q.1 + 2) encQ encUnary :=
    ComputableInPolyTime.unary_add.comp (ht.prod (ComputableInPolyTime.const 2))
  have hlist : ComputableInPolyTime (fun q : ℕ × ℕ => List.range (llpyM q.1 * q.1))
      encQ (encList encUnary) :=
    (ComputableInPolyTime.range.comp hN).of_enc_eq fun _ =>
      congrArg (encList encUnary) (by simp only [Function.comp_def])
  have hinit : ComputableInPolyTime (fun q : ℕ × ℕ => gf2One (llpyT q.1)) encQ encBits :=
    (computableInPolyTime_gf2One.comp ht).of_enc_eq fun _ =>
      congrArg encBits (by simp only [Function.comp_def])
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encIn := encQ) (encP := encQ) (encA := encUnary) (encL := encList encUnary) (encB := encBits)
    (par := fun q => q) (list := fun q => List.range (llpyM q.1 * q.1))
    (init := fun q => gf2One (llpyT q.1))
    (step := llpyDualUnscaleStep)
    ComputableInPolyTime.id' hlist hinit hstep
    (growth := fun q => llpyT q.1 + 2) hgrowth.polyBounded
    (fun q acc u _ => by
      simp only [encBits_apply, llpyDualUnscaleStep]
      split_ifs
      · omega
      · have hht : 0 < (llpyIrredBits q.1).length := by
          rw [length_llpyIrredBits]; have := eight_le_llpyT q.1; omega
        rw [gf2FieldMul_eq, length_gf2Mod hht, length_llpyIrredBits]
        omega)
  exact hfold.of_enc_eq fun _ => congrArg encBits (by congr 1)

theorem computableInPolyTime_llpyDualScaleBits :
    ComputableInPolyTime (fun q : ℕ × ℕ => llpyDualScaleBits q.1 q.2)
      (encPair encUnary encUnary) encBits := by
  unfold llpyDualScaleBits
  have hn := ComputableInPolyTime.fst encUnary encUnary
  exact (computableInPolyTime_gf2FieldInv.comp
    ((computableInPolyTime_llpyIrredBits.comp hn).prod
      computableInPolyTime_llpyDualUnscaleBits)).of_enc_eq fun _ =>
    congrArg encBits (by simp only [Function.comp_def])

/-! ### 4. Systematic RREF Generator Matrix of `dualBitCode n` -/

/-- Raw `(llpyDualK n * llpyT n) × (llpyWordBits n)` binary generator matrix of `dualBitCode n`:
row `deg * t + b` is the trace-dual-basis bit expansion of `frsDualScale * α^b * X^deg`. -/
@[expose] def llpyDualRawGen (n : ℕ) : List Bool :=
  let t := llpyT n
  let p := llpyIrredBits n
  let d := llpyDualK n * t
  let N := llpyWordBits n
  matBuild d N fun r c =>
    let deg := r / t
    let b := r % t
    let q := c / t
    let a := c % t
    let y := gf2FieldMul p (llpyDualScaleBits n q)
      (gf2FieldMul p (gf2Monomial t b) (llpyGenPowBits n (q * deg)))
    [(gf2PowerToDualBits p y).getD a false]

/-- Systematic RREF generator matrix and pivot columns `(M_rref, pivs)` for `dualBitCode n`. -/
@[expose] def llpyDualGenRref (n : ℕ) : List Bool × List ℕ :=
  let d := llpyDualK n * llpyT n
  let N := llpyWordBits n
  bitsRref [false] d N N (llpyDualRawGen n)

private theorem llpyDualGenRref_core {n : ℕ} (hn : 1 ≤ n) :
    let d := llpyDualK n * llpyT n
    let N := llpyWordBits n
    let res := llpyDualGenRref n
    res.1.length = d * N ∧
    ∃ (hlen : res.2.length = d),
    res.2.Nodup ∧
    (∀ p ∈ res.2, p < N) ∧
    (∀ (r : Fin d) (r' : Fin d),
      res.1.getD (r.1 * N + res.2[r'.1]'(hlen.symm ▸ r'.2)) false = decide (r = r')) ∧
    let genMap : (Fin d → ZMod 2) → (Fin N → ZMod 2) := fun u c =>
      ∑ r : Fin d, u r * bitToZ2 (res.1.getD (r.1 * N + c.1) false)
    Function.Injective genMap ∧
    ∀ v : Fin N → ZMod 2, v ∈ dualBitCode n ↔ ∃ u : Fin d → ZMod 2, genMap u = v := by
  intro d N res
  have ht_pos : 0 < llpyT n := by have := eight_le_llpyT n; omega
  have hm_pos : 0 < llpyM n := by have := llpyM_ge n; omega
  have hK_le : llpyK n ≤ llpyM n * n := (llpyK_bounds hn).2.1.le
  have hraw_len : (llpyDualRawGen n).length = d * N := by
    have h1 := length_matBuild (R := d) (C := N) (t := 1)
      (f := fun r c =>
        [(gf2PowerToDualBits (llpyIrredBits n)
          (gf2FieldMul (llpyIrredBits n) (llpyDualScaleBits n (c / llpyT n))
            (gf2FieldMul (llpyIrredBits n) (gf2Monomial (llpyT n) (r % llpyT n))
              (llpyGenPowBits n ((c / llpyT n) * (r / llpyT n)))))).getD (c % llpyT n) false])
      (fun _ _ _ _ => rfl)
    simpa [llpyDualRawGen, d, N] using h1
  set mat : Fin d → Fin N → ZMod 2 :=
    fun r c => bitToZ2 ((llpyDualRawGen n).getD (r.1 * N + c.1) false)
  set st := matRref mat N le_rfl
  have hspec : res.1.length = d * N ∧
      res.2 = st.pivots.map (fun p => (p.2 : ℕ)) ∧
      ∀ (r : Fin d) (c : Fin N), bitToZ2 (res.1.getD (r.1 * N + c.1) false) = st.mat r c :=
    bitsRref_spec_zmod2 d N N le_rfl (llpyDualRawGen n) hraw_len
  have hinv : RrefInv st N := matRref_inv mat le_rfl
  -- Identify every row of `mat` as
  -- `bitExpand n (llpyDualBasis n) (unscaleDual.symm (frsEncode (α^b X^deg)))`.
  have hrow_eq (r : Fin d) :
      let deg : Fin (llpyDualK n) := ⟨r.1 / llpyT n, Nat.div_lt_of_lt_mul (by
        have := r.2; dsimp only [d] at this; rwa [mul_comm])⟩
      let b : Fin (llpyT n) := ⟨r.1 % llpyT n, Nat.mod_lt r.1 ht_pos⟩
      let f : (llpyField n)[X] := Polynomial.C (llpyPowerBasis n b) * Polynomial.X ^ (deg : ℕ)
      mat r = bitExpand n (llpyDualBasis n)
        ((FoldedRS.unscaleDual (injective_llpyGen_pow n)).symm
          (InformationTheory.frsEncode (llpyGen n) (llpyM n) n f)) := by
    intro deg b f
    ext c
    have hget : (llpyDualRawGen n).getD (r.1 * N + c.1) false =
        (matSlice (llpyDualRawGen n) N 1 r.1 c.1).getD 0 false := by
      simp only [matSlice_eq]
      rw [mul_one, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
        ite_eq_left (by omega), List.getElem?_drop, add_zero]
    dsimp only [mat]
    rw [hget]
    have hms := matSlice_matBuild (R := d) (C := N) (t := 1)
      (f := fun r' c' =>
        [(gf2PowerToDualBits (llpyIrredBits n)
          (gf2FieldMul (llpyIrredBits n) (llpyDualScaleBits n (c' / llpyT n))
            (gf2FieldMul (llpyIrredBits n) (gf2Monomial (llpyT n) (r' % llpyT n))
              (llpyGenPowBits n ((c' / llpyT n) * (r' / llpyT n)))))).getD (c' % llpyT n) false])
      (fun _ _ _ _ => rfl) r.2 c.2
    change bitToZ2 ((matSlice (matBuild d N _) N 1 r.1 c.1).getD 0 false) = _
    rw [hms, List.getD_cons_zero]
    obtain ⟨⟨i, j, a⟩, rfl⟩ := (wordBitEquiv n).surjective c
    have hq_div : (wordBitEquiv n (i, j, a) : ℕ) / llpyT n = (i : ℕ) * llpyM n + (j : ℕ) := by
      rw [wordBitEquiv_val, add_comm, Nat.add_mul_div_right _ _ ht_pos, Nat.div_eq_of_lt a.2,
        zero_add]
    have ha_mod : (wordBitEquiv n (i, j, a) : ℕ) % llpyT n = (a : ℕ) := by
      rw [wordBitEquiv_val, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.2]
    rw [hq_div, ha_mod, gf2PowerToDualBits_spec n _ a, fieldOfBits_gf2FieldMul,
      fieldOfBits_gf2FieldMul, fieldOfBits_llpyDualScaleBits n i j,
      fieldOfBits_gf2Monomial n b, fieldOfBits_llpyGenPowBits, bitExpand_apply,
      FoldedRS.unscaleDual_symm_apply]
    simp only [InformationTheory.frsEncode_apply, f, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, pow_mul]
    rfl
  -- Hence `Submodule.span (ZMod 2) (Set.range mat) = dualBitCode n`!
  have hspan_raw : Submodule.span (ZMod 2) (Set.range mat) = dualBitCode n := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨r, rfl⟩
      rw [hrow_eq r, SetLike.mem_coe, mem_dualBitCode]
      refine ⟨_, ?_, rfl⟩
      rw [FoldedRS.mem_frsDualCode_iff (injective_llpyGen_pow n) hK_le]
      simp only [LinearEquiv.apply_symm_apply, InformationTheory.mem_frsCode]
      refine ⟨_, Polynomial.mem_degreeLT.mpr ?_, fun _ _ =>
        (InformationTheory.frsEncode_apply _ _ _ _ _ _).symm⟩
      have hdeg_lt : r.1 / llpyT n < llpyDualK n :=
        Nat.div_lt_of_lt_mul (by have := r.2; dsimp only [d] at this; rwa [mul_comm])
      calc (Polynomial.C (llpyPowerBasis n ⟨r.1 % llpyT n, Nat.mod_lt r.1 ht_pos⟩) *
            Polynomial.X ^ (r.1 / llpyT n)).degree
          ≤ (Polynomial.C _).degree + (Polynomial.X ^ (r.1 / llpyT n)).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + (r.1 / llpyT n : WithBot ℕ) :=
            add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le _)
        _ < (llpyDualK n : WithBot ℕ) := by rw [zero_add]; exact_mod_cast hdeg_lt
    · intro v hv
      obtain ⟨y, hy, rfl⟩ := mem_dualBitCode.mp hv
      rw [FoldedRS.mem_frsDualCode_iff (injective_llpyGen_pow n) hK_le,
        InformationTheory.mem_frsCode] at hy
      obtain ⟨f, hf, hfy⟩ := hy
      have hf_eq : f = ∑ deg : Fin (llpyDualK n), ∑ b : Fin (llpyT n),
          ((llpyPowerBasis n).repr (f.coeff deg.1) b) •
            (Polynomial.C (llpyPowerBasis n b) * Polynomial.X ^ (deg : ℕ)) := by
        have hsum1 : f = ∑ deg : Fin (llpyDualK n),
            Polynomial.C (f.coeff deg.1) * Polynomial.X ^ (deg : ℕ) := by
          ext k
          rw [Polynomial.finsetSum_coeff]
          simp_rw [Polynomial.coeff_C_mul_X_pow]
          by_cases hk : k < llpyDualK n
          · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (llpyDualK n))]
            · simp
            · intro i _ hi; simp [show k ≠ (i : ℕ) from fun h => hi (Fin.ext h.symm)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_zero]
            · exact Polynomial.coeff_eq_zero_of_degree_lt
                ((Polynomial.mem_degreeLT.mp hf).trans_le
                  (by exact_mod_cast (by omega : llpyDualK n ≤ k)))
            · intro i _; simp [show k ≠ (i : ℕ) by omega]
        nth_rw 1 [hsum1]
        refine Finset.sum_congr rfl fun deg _ => ?_
        have hc := ((llpyPowerBasis n).sum_repr (f.coeff deg.1)).symm
        conv_lhs => rw [hc, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
        rfl
      have hy_eq : y = (FoldedRS.unscaleDual (injective_llpyGen_pow n)).symm
          (InformationTheory.frsEncode (llpyGen n) (llpyM n) n f) := by
        apply (FoldedRS.unscaleDual (injective_llpyGen_pow n)).injective
        rw [LinearEquiv.apply_symm_apply]
        ext i j; rw [InformationTheory.frsEncode_apply]; exact (hfy i j).symm
      rw [hy_eq, hf_eq, map_sum, map_sum, map_sum]
      refine Submodule.sum_mem _ fun deg _ => ?_
      rw [map_sum, map_sum, map_sum]
      refine Submodule.sum_mem _ fun b _ => ?_
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hz2 ((llpyPowerBasis n).repr (f.coeff deg.1) b) with hc0 | hc1
      · rw [hc0, zero_smul, map_zero, map_zero, map_zero]
        exact Submodule.zero_mem _
      · rw [hc1, one_smul]
        let r : Fin d := ⟨deg.1 * llpyT n + b.1, by
          dsimp only [d]; have := deg.2; have := b.2; nlinarith⟩
        have hdiv : r.1 / llpyT n = deg.1 := by
          dsimp only [r]; rw [add_comm, Nat.add_mul_div_right _ _ ht_pos, Nat.div_eq_of_lt b.2,
            zero_add]
        have hmod : r.1 % llpyT n = b.1 := by
          dsimp only [r]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.2]
        have hrm : mat r = bitExpand n (llpyDualBasis n)
            ((FoldedRS.unscaleDual (injective_llpyGen_pow n)).symm
              (InformationTheory.frsEncode (llpyGen n) (llpyM n) n
                (Polynomial.C (llpyPowerBasis n b) * Polynomial.X ^ (deg : ℕ)))) := by
          have := hrow_eq r
          simpa [hdiv, hmod] using this
        rw [← hrm]
        exact Submodule.subset_span ⟨r, rfl⟩
  have hspan_st : Submodule.span (ZMod 2) (Set.range st.mat) = dualBitCode n :=
    (span_rows_matRref mat N le_rfl).trans hspan_raw
  -- Since `finrank (dualBitCode n) = d` and rows `≥ st.nextRow` are `0`, `st.nextRow = d`!
  have hnr_eq : st.nextRow = d := by
    have hle : st.nextRow ≤ d := hinv.nextRow_le
    have hspan_sub : dualBitCode n ≤
        Submodule.span (ZMod 2) ((Finset.univ.filter fun r : Fin d => (r : ℕ) < st.nextRow).image
          st.mat : Set (Fin N → ZMod 2)) := by
      rw [← hspan_st, Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      by_cases hr : (r : ℕ) < st.nextRow
      · exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩))
      · have hrz : st.mat r = 0 := by ext c; exact hinv.zero_below r c (by omega) c.2
        rw [hrz]; exact Submodule.zero_mem _
    have hdim_le : d ≤ st.nextRow := by
      calc d = Module.finrank (ZMod 2) (dualBitCode n) := (finrank_dualBitCode hn).symm
        _ ≤ Module.finrank (ZMod 2)
              (Submodule.span (ZMod 2)
                (((Finset.univ.filter fun r : Fin d => (r : ℕ) < st.nextRow).image st.mat) :
                  Set (Fin N → ZMod 2))) := Submodule.finrank_mono hspan_sub
        _ ≤ ((Finset.univ.filter fun r : Fin d => (r : ℕ) < st.nextRow).image st.mat).card := by
            simpa using finrank_span_le_card (R := ZMod 2)
              (((Finset.univ.filter fun r : Fin d => (r : ℕ) < st.nextRow).image st.mat) :
                Set (Fin N → ZMod 2))
        _ ≤ (Finset.univ.filter fun r : Fin d => (r : ℕ) < st.nextRow).card :=
            Finset.card_image_le
        _ = st.nextRow := by
            have hbij : (Finset.univ.filter fun r : Fin d => (r : ℕ) < st.nextRow).card =
                (Finset.univ : Finset (Fin st.nextRow)).card :=
              Finset.card_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := st.nextRow)) h))
                (fun k _ => ⟨⟨k.1, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
            rw [hbij, Finset.card_univ, Fintype.card_fin]
    omega
  have hpiv_len : res.2.length = d := by
    rw [hspec.2.1, List.length_map, hinv.pivots_len, hnr_eq]
  have hpiv_nodup : res.2.Nodup := by
    rw [hspec.2.1,
      show (st.pivots.map fun p => (p.2 : ℕ)) = (st.pivots.map Prod.snd).map Fin.val by
        simp [List.map_map]]
    exact hinv.pivots_col_nodup.map Fin.val_injective
  have hpiv_lt : ∀ p ∈ res.2, p < N := by
    intro p hp
    rw [hspec.2.1] at hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact q.2.2
  have hpiv_id : ∀ (r : Fin d) (r' : Fin d),
      res.1.getD (r.1 * N + res.2[r'.1]'(by omega)) false = decide (r = r') := by
    intro r r'
    have hlen_st : st.pivots.length = d := by rw [hinv.pivots_len, hnr_eq]
    have hcol_eq : res.2[r'.1]'(by omega) = (st.pivots[r'.1]'(by omega)).2.1 := by
      simp [hspec.2.1]
    have hmem : st.pivots[r'.1]'(by omega) ∈ st.pivots := List.getElem_mem _
    have hrow_r' : (st.pivots[r'.1]'(by omega)).1 = r' :=
      Fin.ext (hinv.pivots_row r'.1 (by omega))
    have hu := hinv.pivot_unit (st.pivots[r'.1]'(by omega)) hmem r
    rw [hrow_r'] at hu
    have hbit := hspec.2.2 r (st.pivots[r'.1]'(by omega)).2
    rw [hcol_eq]
    have hbz : bitToZ2 (res.1.getD (r.1 * N + (st.pivots[r'.1]'(by omega)).2.1) false) =
        if r = r' then 1 else 0 := hbit.trans hu
    rw [← z2ToBit_bitToZ2 (res.1.getD (r.1 * N + (st.pivots[r'.1]'(by omega)).2.1) false), hbz]
    by_cases hrr' : r = r' <;> simp [hrr', z2ToBit_eq]
  refine ⟨hspec.1, hpiv_len, hpiv_nodup, hpiv_lt, hpiv_id, ?_, ?_⟩
  · -- Injectivity of `genMap` follows immediately from the identity submatrix on pivot columns!
    intro u₁ u₂ h
    ext r'
    let col : Fin N := ⟨res.2[r'.1]'(by omega), hpiv_lt _ (List.getElem_mem _)⟩
    have hc := congrFun h col
    have hterm : ∀ (u : Fin d → ZMod 2),
        (∑ r : Fin d, u r * bitToZ2 (res.1.getD (r.1 * N + col.1) false)) = u r' := fun u => by
      rw [Finset.sum_eq_single r']
      · rw [show col.1 = res.2[r'.1]'(by omega) from rfl, hpiv_id r' r']
        simp [bitToZ2_eq]
      · intro r _ hne
        rw [show col.1 = res.2[r'.1]'(by omega) from rfl, hpiv_id r r', decide_eq_false hne]
        simp [bitToZ2_eq]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    dsimp only at hc
    rw [hterm u₁, hterm u₂] at hc
    exact hc
  · -- Range of `genMap` equals `Submodule.span (ZMod 2) (Set.range st.mat) = dualBitCode n`!
    intro v
    rw [← hspan_st, Submodule.mem_span_range_iff_exists_fun]
    refine exists_congr fun u => ⟨fun hu => ?_, fun hu => ?_⟩
    · ext c
      rw [← hu]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun r _ => by rw [hspec.2.2 r c]
    · ext c
      rw [← hu]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun r _ => by rw [hspec.2.2 r c]

theorem length_llpyDualGenRref_snd {n : ℕ} (hn : 1 ≤ n) :
    (llpyDualGenRref n).2.length = llpyDualK n * llpyT n :=
  (llpyDualGenRref_core hn).2.choose

/-- **Systematic RREF generator specification**: for `n ≥ 1`, `llpyDualGenRref n = (M, pivs)` gives
a full-rank `(K_⊥ t) × (n m t)` binary RREF matrix whose rows form a systematic basis of
`dualBitCode n` with pivot columns `pivs`. -/
theorem llpyDualGenRref_spec {n : ℕ} (hn : 1 ≤ n) :
    let d := llpyDualK n * llpyT n
    let N := llpyWordBits n
    let res := llpyDualGenRref n
    res.1.length = d * N ∧
    res.2.length = d ∧
    res.2.Nodup ∧
    (∀ p ∈ res.2, p < N) ∧
    (∀ (r : Fin d) (r' : Fin d),
      res.1.getD (r.1 * N + res.2[r'.1]'(by rw [length_llpyDualGenRref_snd hn]; exact r'.2))
        false = decide (r = r')) ∧
    let genMap : (Fin d → ZMod 2) → (Fin N → ZMod 2) := fun u c =>
      ∑ r : Fin d, u r * bitToZ2 (res.1.getD (r.1 * N + c.1) false)
    Function.Injective genMap ∧
    ∀ v : Fin N → ZMod 2, v ∈ dualBitCode n ↔ ∃ u : Fin d → ZMod 2, genMap u = v := by
  obtain ⟨h1, hlen, hnd, hlt, hrref, hinj, hiff⟩ := llpyDualGenRref_core hn
  exact ⟨h1, hlen, hnd, hlt, hrref, hinj, hiff⟩

private def llpyDualRawCell (n r c : ℕ) : List Bool :=
  let t := llpyT n
  let p := llpyIrredBits n
  let y := gf2FieldMul p (llpyDualScaleBits n (c / t))
    (gf2FieldMul p (gf2Monomial t (r % t)) (llpyGenPowBits n ((c / t) * (r / t))))
  [(gf2PowerToDualBits p y).getD (c % t) false]

theorem computableInPolyTime_llpyDualGenRref :
    ComputableInPolyTime llpyDualGenRref encUnary (encPair encBits (encList encUnary)) := by
  have ht := computableInPolyTime_llpyT
  have hp := computableInPolyTime_llpyIrredBits
  have hdK := computableInPolyTime_llpyDualK
  have hN := computableInPolyTime_llpyWordBits
  have hd : ComputableInPolyTime (fun n => llpyDualK n * llpyT n) encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp (hdK.prod ht)
  have hraw : ComputableInPolyTime llpyDualRawGen encUnary encBits := by
    unfold llpyDualRawGen; simp only [matBuild_eq]
    let encNR := encPair encUnary encUnary
    let encNRC := encPair encNR encUnary
    have hcell : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => llpyDualRawCell q.1.1 q.1.2 q.2)
        encNRC (encList encBool) := by
      have hq1 := ComputableInPolyTime.fst encNR encUnary
      have hc := ComputableInPolyTime.snd encNR encUnary
      have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hq1
      have hr := (ComputableInPolyTime.snd encUnary encUnary).comp hq1
      have htn := ht.comp hn
      have hpn := hp.comp hn
      have hdeg := ComputableInPolyTime.unary_div.comp (hr.prod htn)
      have hb := ComputableInPolyTime.unary_mod.comp (hr.prod htn)
      have hq := ComputableInPolyTime.unary_div.comp (hc.prod htn)
      have ha := ComputableInPolyTime.unary_mod.comp (hc.prod htn)
      have hsc := computableInPolyTime_llpyDualScaleBits.comp (hn.prod hq)
      have hmon := computableInPolyTime_gf2Monomial.comp (htn.prod hb)
      have hexp := ComputableInPolyTime.unary_mul.comp (hq.prod hdeg)
      have hgp := computableInPolyTime_llpyGenPowBits.comp (hn.prod hexp)
      have hm1 := computableInPolyTime_gf2FieldMul.comp (hpn.prod (hmon.prod hgp))
      have hm2 := computableInPolyTime_gf2FieldMul.comp (hpn.prod (hsc.prod hm1))
      have hdu := computableInPolyTime_gf2PowerToDualBits.comp (hpn.prod hm2)
      have hbit := ComputableInPolyTime.bitsGetDWithInput hdu ha false
      exact ((ComputableInPolyTime.cons encBool).comp
        (hbit.prod (ComputableInPolyTime.const []))).of_enc_eq fun _ =>
        congrArg (encList encBool) (by simp only [Function.comp_def, llpyDualRawCell])
    have hrow : ComputableInPolyTime
        (fun q : ℕ × ℕ => (List.range (llpyWordBits q.1)).flatMap fun c =>
          llpyDualRawCell q.1 q.2 c)
        encNR (encList encBool) :=
      ComputableInPolyTime.flatMapWith hcell ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp (hN.comp (ComputableInPolyTime.fst encUnary encUnary)))
    exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.flatMapWith hrow ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp hd))).of_enc_eq fun _ =>
      congrArg encBits (by simp only [Function.comp_def, llpyDualRawCell])
  unfold llpyDualGenRref
  exact (computableInPolyTime_bitsRref.comp
    ((((ComputableInPolyTime.const [false]).prod (hd.prod hN)).prod hN).prod hraw)).of_enc_eq
    fun _ => congrArg (encPair encBits (encList encUnary)) (by simp only [Function.comp_def])

end LLPY

end Papers.arxiv_2504_19470
