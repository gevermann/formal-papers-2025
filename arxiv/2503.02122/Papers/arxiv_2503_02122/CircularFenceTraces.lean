module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Jouteur, "Symmetries of the
   q-deformed real projective line", arXiv:2503.02122 (v2), https://arxiv.org/abs/2503.02122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02122.CircularFencePosets

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Circular Fence Trace Formulas, Examples `(2, 2, 4)` and `(1, 2, 2)`, and Boundary Analysis

Derives the trace formulas of Proposition `\ref{generative_function}` (Prop. 6.5) in both
`ℤ[T;T⁻¹]` and `LambdaRing`, formalizes the worked example `a = [1, 2, 2]` with all `9`
admissible ideals and explicit matrix `M_q`, gives the sharp `m = 0` (`a = [1]`) boundary
counterexample justifying `3 ≤ a.length`, confirms the trace formula for `a = [2, 2, 1]`
(`a_{2m+1} = 1`), and formalizes Example `\ref{ex_poset}` and the post-Proposition 6.5
matrix/trace example for `a = [2, 2, 4]`.

## Main declarations

* `posCFLaurProd_trace_eq_flat`, `posCFLaurProd_trace_eq`, `posCFGLProd_trace_eq`.
* `ex122Vert`, `ex122Ideal`, `isAdmissibleIdeal_122_iff`, `admissibleGenFun_122`,
  `posCFLaurProd_122`, `posCFLaurProd_122_trace`.
* `posCFLaurProd_singleton_one`, `boundary_singleton_one_trace`,
  `boundary_singleton_one_ne_lowerSetGenFun`, `posCFLaurProd_221_trace`,
  `admissibleGenFun_221`, `posCFLaurProd_221_trace_eq`.
* `ex224Vert`, `ex224Vert_injective`, `ex224Vert_surjective`, `ex224Rel`, `ex224Vert_le_iff`,
  `ex224Ideal0`, `ex224Ideal01`, `ex224Ideal04`, `ex224Ideal34`,
  `isAdmissibleIdeal_224_card_one_iff`, `isAdmissibleIdeal_224_card_two_iff`,
  `posCFLaurProd_224`, `posCFLaurProd_224_trace`, `admissibleGenFun_224`,
  `posCFLaurProd_224_trace_eq`.

## Source correspondence

* Appendix A, Example `\ref{ex_poset}` (`a = (2, 2, 4)`, lines 1694–1728), Proposition
  `\ref{generative_function}` (Prop. 6.5, lines 1731–1752), and post-Proposition 6.5 Example
  (`a = (2, 2, 4)`, lines 1755–1765) (`quantized_symmetriesv4.tex`, `arXiv:2503.02122v2`).
-/

public section

namespace Papers.arxiv_2503_02122

open LaurentPolynomial Polynomial Matrix

/-! ### 1. Trace Formulas (`\ref{generative_function}`) -/

private lemma isPosCF_of_pos {a : List ℤ} (hlen : 3 ≤ a.length) (hpos : ∀ x ∈ a, 1 ≤ x) :
    IsPosCF a :=
  (isPosCF_def a).mpr
    ⟨by intro h; simp [h] at hlen, fun x hx ↦ hpos x (List.mem_of_mem_tail hx)⟩

/-- Polynomial trace identity `Tr(M_q) = t^{(m-1)/2} · (q U^♭(a) + V^♭(a'))` over `ℤ[q, q⁻¹]`
valid for all odd-length `a` with `3 ≤ a.length` and `∀ x ∈ a, 1 ≤ x`. -/
theorem posCFLaurProd_trace_eq_flat {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    (posCFLaurProd a).trace =
      tLaurent ^ ((a.length - 1) / 2) *
        Polynomial.toLaurent (X * posCFNumFlat a + posCFDenFlat a.dropLast) := by
  have ha := isPosCF_of_pos hlen hpos
  have hmat := shape_matrix_positive ha hodd hlen
  have hhead : a.head (isPosCF_ne_nil ha) ∈ a := List.head_mem (isPosCF_ne_nil ha)
  have hmin : min 0 (a.head (isPosCF_ne_nil ha)) = 0 :=
    min_eq_left (by have := hpos _ hhead; omega)
  have hdiv : a.length / 2 = (a.length - 1) / 2 := by
    rcases hodd with ⟨k, hk⟩; simp [hk]; omega
  calc (posCFLaurProd a).trace
      = (posCFLaurProd a) 0 0 + (posCFLaurProd a) 1 1 := by
          simp [Matrix.trace, Fin.sum_univ_two]
    _ = tLaurent ^ ((a.length - 1) / 2) * (T 1 * Polynomial.toLaurent (posCFNumFlat a)) +
          tLaurent ^ ((a.length - 1) / 2) * Polynomial.toLaurent (posCFDenFlat a.dropLast) := by
          rw [hmat]; simp [hmin, hdiv]
    _ = tLaurent ^ ((a.length - 1) / 2) *
          Polynomial.toLaurent (X * posCFNumFlat a + posCFDenFlat a.dropLast) := by
          rw [← mul_add, ← Polynomial.toLaurent_X, ← map_mul, ← map_add]

/-- Trace identity of Proposition `\ref{generative_function}` in `ℤ[q, q⁻¹]` (`ℤ[T;T⁻¹]`):
`Tr(M_q) = t^{(m-1)/2} · ∑_{I admissible} q^{|I|}`. -/
theorem posCFLaurProd_trace_eq {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    (posCFLaurProd a).trace =
      tLaurent ^ ((a.length - 1) / 2) * Polynomial.toLaurent (admissibleGenFun a) := by
  rw [posCFLaurProd_trace_eq_flat hlen hodd hpos, admissibleGenFun_eq hlen hodd hpos]

/-- Trace identity of Proposition `\ref{generative_function}` in `LambdaRing = ℤ[q, q⁻¹]_t`:
`t^{-(m-1)/2} Tr(M_q) = ∑_{I admissible} q^{|I|}`. -/
theorem posCFGLProd_trace_eq {a : List ℤ} (hlen : 3 ≤ a.length) (hodd : Odd a.length)
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    ((tUnit ^ (-((a.length - 1 : ℤ) / 2)) : LambdaRingˣ) : LambdaRing) *
      (posCFGLProd a : Matrix (Fin 2) (Fin 2) LambdaRing).trace =
      laurentToLambda (Polynomial.toLaurent (admissibleGenFun a)) := by
  have htr := congrArg laurentToLambda (posCFLaurProd_trace_eq hlen hodd hpos)
  have hmap : laurentToLambda (posCFLaurProd a).trace =
      (posCFGLProd a : Matrix (Fin 2) (Fin 2) LambdaRing).trace := by
    rw [posCFGLProd_coe_eq_map]; simp [Matrix.trace, Fin.sum_univ_two, map_add]
  have ht : laurentToLambda tLaurent = (tUnit : LambdaRing) := by rw [← tElem_def, ← val_tUnit]
  have hdiv : ((a.length - 1 : ℤ) / 2) = (((a.length - 1) / 2 : ℕ) : ℤ) := by omega
  have hunit :
      ((tUnit ^ (-((a.length - 1 : ℤ) / 2)) : LambdaRingˣ) : LambdaRing) *
        (tUnit : LambdaRing) ^ ((a.length - 1) / 2) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← hdiv, ← _root_.zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one]
  rw [hmap, map_mul, map_pow, ht] at htr
  rw [htr, ← mul_assoc, hunit, one_mul]

/-! ### 2. Worked example `a = (1, 2, 2)` -/

private lemma stepsF_122 : stepsF [1, 2, 2] = [false, false, true] := by
  rw [stepsF_cons_cons, stepsFTail_singleton]; rfl

private lemma stepsF_122_len : (stepsF [1, 2, 2]).length = 3 := by
  rw [stepsF_122]; rfl

private lemma stepsF_122_append : stepsF [1, 2, 2] ++ [true] = [false, false, true, true] := by
  rw [stepsF_122]; rfl

private lemma stepsF_122_append_len : (stepsF [1, 2, 2] ++ [true]).length = 4 := by
  rw [stepsF_122_append]; rfl

private lemma valleyIdx_122 : valleyIdx [1, 2, 2] = 2 := by
  rw [valleyIdx_def, show ([1, 2, 2] : List ℤ).dropLast = [1, 2] from rfl,
    stepsFPrefix_cons_cons, stepsPairs_nil]
  rfl

/-- Vertex indexing `0, 1, 2, 3, 4, 5` of `\overline{F}^\flat(1, 2, 2)` for worked example
`a = (1, 2, 2)`. -/
def ex122Vert : Fin 6 → CircularFenceVert [1, 2, 2]
  | 0 => CircularFenceVert.zero [1, 2, 2]
  | 1 => CircularFenceVert.ofFence ⟨0, by rw [stepsF_122_append_len]; decide⟩
  | 2 => CircularFenceVert.ofFence ⟨1, by rw [stepsF_122_append_len]; decide⟩
  | 3 => CircularFenceVert.ofFence ⟨2, by rw [stepsF_122_append_len]; decide⟩
  | 4 => CircularFenceVert.ofFence ⟨3, by rw [stepsF_122_append_len]; decide⟩
  | 5 => CircularFenceVert.ofFence ⟨4, by rw [stepsF_122_append_len]; decide⟩

theorem ex122Vert_injective : Function.Injective ex122Vert := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [ex122Vert, CircularFenceVert.zero_def, CircularFenceVert.ofFence_def]

theorem ex122Vert_surjective : Function.Surjective ex122Vert := by
  rintro ⟨_ | ⟨v, hv⟩⟩
  · exact ⟨0, by rw [ex122Vert, CircularFenceVert.zero_def]⟩
  · have hv' : v < 5 := by rw [stepsF_122_append_len] at hv; simp at hv; omega
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by rw [ex122Vert, CircularFenceVert.ofFence_def]⟩
    · exact ⟨2, by rw [ex122Vert, CircularFenceVert.ofFence_def]⟩
    · exact ⟨3, by rw [ex122Vert, CircularFenceVert.ofFence_def]⟩
    · exact ⟨4, by rw [ex122Vert, CircularFenceVert.ofFence_def]⟩
    · exact ⟨5, by rw [ex122Vert, CircularFenceVert.ofFence_def]⟩

private lemma ex122_prevLastVert : prevLastVert [1, 2, 2] = ex122Vert 4 := by
  rw [prevLastVert_def, ex122Vert]; congr 1; ext; simp [stepsF_122_len]

private lemma ex122_lastVert : lastVert [1, 2, 2] = ex122Vert 5 := by
  rw [lastVert_def, ex122Vert]; congr 1; ext; simp [stepsF_122_len]

private lemma ex122_whitePrev : whitePrev [1, 2, 2] = ex122Vert 2 := by
  rw [whitePrev_def, ex122Vert]; congr 1; ext
  simp [valleyIdx_122, stepsF_122_len]

private lemma ex122_whiteValley : whiteValley [1, 2, 2] = ex122Vert 3 := by
  rw [whiteValley_def, ex122Vert]; congr 1; ext
  simp [valleyIdx_122, stepsF_122_len]

private def ex122Rel : Fin 6 → Fin 6 → Bool
  | 0, 0 | 0, 1 | 0, 4 | 0, 5 => true
  | 1, 1 => true
  | 2, 1 | 2, 2 => true
  | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 => true
  | 4, 4 | 4, 5 => true
  | 5, 5 => true
  | _, _ => false

private lemma valleyTargetLE_122 (v : FenceVert (stepsF [1, 2, 2] ++ [true]) false) :
    valleyTargetLE [1, 2, 2] v ↔ fenceChainLE [false, false, true, true] 3 v.val := by
  rw [valleyTargetLE_def]
  have hlen : valleyIdx [1, 2, 2] + 1 ≤ (stepsF [1, 2, 2] ++ [true]).length := by
    rw [valleyIdx_122, stepsF_122_append_len]; decide
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨hlen, ?_⟩⟩
  · simp only [fenceVert_false_le_iff, stepsF_122_append, valleyIdx_122] at h
    exact h
  · simp only [fenceVert_false_le_iff, stepsF_122_append, valleyIdx_122]
    exact h

private lemma ex122Vert_le_iff (j i : Fin 6) :
    ex122Vert j ≤ ex122Vert i ↔ ex122Rel j i = true := by
  fin_cases j <;> fin_cases i <;>
    simp only [ex122Vert, circularFenceVert_zero_le_zero, circularFenceVert_zero_le_ofFence,
      circularFenceVert_ofFence_le_ofFence, not_circularFenceVert_ofFence_le_zero,
      valleyTargetLE_122, fenceVert_false_le_iff, stepsF_122_append, ex122Rel] <;>
    decide

private def ex122IdealFinset : Fin 9 → Finset (Fin 6)
  | 0 => ∅
  | 1 => {0}
  | 2 => {0, 3}
  | 3 => {2, 3}
  | 4 => {0, 2, 3}
  | 5 => {0, 1, 2, 3}
  | 6 => {0, 3, 4, 5}
  | 7 => {0, 2, 3, 4, 5}
  | 8 => {0, 1, 2, 3, 4, 5}

private lemma ex122IdealFinset_closed (k : Fin 9) ⦃i j : Fin 6⦄
    (h : ex122Vert j ≤ ex122Vert i) (hi : i ∈ ex122IdealFinset k) : j ∈ ex122IdealFinset k := by
  rw [ex122Vert_le_iff] at h
  fin_cases k <;> fin_cases i <;> fin_cases j <;> revert h hi <;> decide

/-- The `9` explicit admissible lower ideals of `\overline{F}^\flat(1, 2, 2)`. -/
def ex122Ideal (k : Fin 9) : LowerSet (CircularFenceVert [1, 2, 2]) where
  carrier := ex122Vert '' (ex122IdealFinset k : Set (Fin 6))
  lower' := by
    rintro x y hyx ⟨i, hi, rfl⟩
    obtain ⟨j, rfl⟩ := ex122Vert_surjective y
    exact ⟨j, ex122IdealFinset_closed k hyx hi, rfl⟩

theorem ex122Ideal_admissible (k : Fin 9) : IsAdmissibleIdeal [1, 2, 2] (ex122Ideal k) := by
  rw [isAdmissibleIdeal_def]
  have hmem : ∀ i : Fin 6, ex122Vert i ∈ ex122Ideal k ↔ i ∈ ex122IdealFinset k := fun i ↦
    ex122Vert_injective.mem_set_image
  constructor
  · intro h0
    rw [show CircularFenceVert.zero [1, 2, 2] = ex122Vert 0 from rfl, hmem 0] at h0
    rw [ex122_lastVert, ex122_prevLastVert, hmem 5, hmem 4]
    fin_cases k <;> revert h0 <;> decide
  · intro hnot
    rw [show CircularFenceVert.zero [1, 2, 2] = ex122Vert 0 from rfl, hmem 0] at hnot
    rw [ex122_whitePrev, ex122_whiteValley, hmem 2, hmem 3]
    fin_cases k <;> revert hnot <;> decide

theorem ex122Ideal_injective : Function.Injective ex122Ideal := by
  intro k₁ k₂ h
  have hset : ∀ k i, ex122Vert i ∈ ex122Ideal k ↔ i ∈ ex122IdealFinset k := fun k i ↦
    ex122Vert_injective.mem_set_image
  have hfs : ex122IdealFinset k₁ = ex122IdealFinset k₂ := by
    ext i; rw [← hset k₁ i, ← hset k₂ i, h]
  fin_cases k₁ <;> fin_cases k₂ <;> revert hfs <;> decide

/-- Exhaustive characterization of the `9` admissible ideals of `\overline{F}^\flat(1, 2, 2)`
(worked example `a = (1, 2, 2)`): `∅`, `{0}`, `{0,3}`, `{2,3}`, `{0,2,3}`, `{0,1,2,3}`,
`{0,3,4,5}`, `{0,2,3,4,5}`, `{0,1,2,3,4,5}`. -/
theorem isAdmissibleIdeal_122_iff (I : LowerSet (CircularFenceVert [1, 2, 2])) :
    IsAdmissibleIdeal [1, 2, 2] I ↔ ∃ k : Fin 9, I = ex122Ideal k := by
  constructor
  · intro hadm
    rw [isAdmissibleIdeal_def] at hadm
    have h01 : ex122Vert 0 ≤ ex122Vert 1 := (ex122Vert_le_iff 0 1).mpr rfl
    have h04 : ex122Vert 0 ≤ ex122Vert 4 := (ex122Vert_le_iff 0 4).mpr rfl
    have h05 : ex122Vert 0 ≤ ex122Vert 5 := (ex122Vert_le_iff 0 5).mpr rfl
    have h21 : ex122Vert 2 ≤ ex122Vert 1 := (ex122Vert_le_iff 2 1).mpr rfl
    have h32 : ex122Vert 3 ≤ ex122Vert 2 := (ex122Vert_le_iff 3 2).mpr rfl
    have h34 : ex122Vert 3 ≤ ex122Vert 4 := (ex122Vert_le_iff 3 4).mpr rfl
    have h45 : ex122Vert 4 ≤ ex122Vert 5 := (ex122Vert_le_iff 4 5).mpr rfl
    have finish : ∀ k : Fin 9,
        (∀ i : Fin 6, ex122Vert i ∈ I ↔ i ∈ ex122IdealFinset k) →
        ∃ k : Fin 9, I = ex122Ideal k := by
      intro k hk
      refine ⟨k, ?_⟩
      ext x; obtain ⟨i, rfl⟩ := ex122Vert_surjective x
      change ex122Vert i ∈ I ↔ ex122Vert i ∈ ex122Ideal k
      rw [hk i]; exact ex122Vert_injective.mem_set_image.symm
    by_cases h0 : ex122Vert 0 ∈ I
    · by_cases h4 : ex122Vert 4 ∈ I
      · have h5 : ex122Vert 5 ∈ I := by
          have h' := (hadm.1 h0).mpr
          rw [ex122_lastVert, ex122_prevLastVert] at h'
          exact h' h4
        have h3 : ex122Vert 3 ∈ I := I.lower h34 h4
        by_cases h2 : ex122Vert 2 ∈ I
        · by_cases h1 : ex122Vert 1 ∈ I
          · refine finish 8 fun i ↦ ?_
            fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, ex122IdealFinset]
          · refine finish 7 fun i ↦ ?_
            fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, ex122IdealFinset]
        · have h1 : ex122Vert 1 ∉ I := fun h ↦ h2 (I.lower h21 h)
          refine finish 6 fun i ↦ ?_
          fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, ex122IdealFinset]
      · have h5 : ex122Vert 5 ∉ I := fun h ↦ h4 (I.lower h45 h)
        by_cases h3 : ex122Vert 3 ∈ I
        · by_cases h2 : ex122Vert 2 ∈ I
          · by_cases h1 : ex122Vert 1 ∈ I
            · refine finish 5 fun i ↦ ?_
              fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, ex122IdealFinset]
            · refine finish 4 fun i ↦ ?_
              fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, ex122IdealFinset]
          · have h1 : ex122Vert 1 ∉ I := fun h ↦ h2 (I.lower h21 h)
            refine finish 2 fun i ↦ ?_
            fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, ex122IdealFinset]
        · have h2 : ex122Vert 2 ∉ I := fun h ↦ h3 (I.lower h32 h)
          have h1 : ex122Vert 1 ∉ I := fun h ↦ h2 (I.lower h21 h)
          refine finish 1 fun i ↦ ?_
          fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, ex122IdealFinset]
    · have h1 : ex122Vert 1 ∉ I := fun h ↦ h0 (I.lower h01 h)
      have h4 : ex122Vert 4 ∉ I := fun h ↦ h0 (I.lower h04 h)
      have h5 : ex122Vert 5 ∉ I := fun h ↦ h0 (I.lower h05 h)
      have h23 : ex122Vert 2 ∈ I ↔ ex122Vert 3 ∈ I := by
        have h' := hadm.2 h0; rwa [ex122_whitePrev, ex122_whiteValley] at h'
      by_cases h3 : ex122Vert 3 ∈ I
      · have h2 : ex122Vert 2 ∈ I := h23.mpr h3
        refine finish 3 fun i ↦ ?_
        fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, ex122IdealFinset]
      · have h2 : ex122Vert 2 ∉ I := fun h ↦ h3 (h23.mp h)
        refine finish 0 fun i ↦ ?_
        fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, ex122IdealFinset]
  · rintro ⟨k, rfl⟩
    exact ex122Ideal_admissible k

/-- Exact admissible-ideal generating polynomial for `a = [1, 2, 2]`:
`1 + X + 2X^2 + X^3 + 2X^4 + X^5 + X^6`. -/
theorem admissibleGenFun_122 :
    admissibleGenFun [1, 2, 2] = 1 + X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 := by
  have hsum : admissibleGenFun [1, 2, 2] =
      ∑ k : Fin 9, (X : ℤ[X]) ^ (ex122IdealFinset k).card := by
    classical
    rw [admissibleGenFun_def, lowerSetGenFun_def, filterIdeals_eq]
    refine (Finset.sum_bij (fun k _ ↦ ex122Ideal k)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ex122Ideal_admissible k⟩)
      (fun k₁ k₂ _ _ h ↦ ex122Ideal_injective h)
      (fun I hI ↦ by
        obtain ⟨k, hk⟩ := (isAdmissibleIdeal_122_iff I).mp (Finset.mem_filter.mp hI).2
        exact ⟨k, Finset.mem_univ _, hk.symm⟩)
      fun k _ ↦ ?_).symm
    have hcard : Nat.card (ex122Ideal k : Set (CircularFenceVert [1, 2, 2])) =
        (ex122IdealFinset k).card := by
      change Nat.card (ex122Vert '' (ex122IdealFinset k : Set (Fin 6))) = _
      rw [Nat.card_image_of_injective ex122Vert_injective, Nat.card_coe_set_eq,
        Set.ncard_coe_finset]
    rw [hcard]
  have hcards : ∀ k : Fin 9, (ex122IdealFinset k).card =
      (![0, 1, 2, 2, 3, 4, 4, 5, 6] : Fin 9 → ℕ) k := by
    intro k; fin_cases k <;> decide
  rw [hsum]
  simp only [hcards, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_fin_one]
  ring

private lemma posCFFlat_122 :
    posCFNumFlat [1, 2, 2] = 1 + X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 ∧
    posCFNumFlat [1, 2] = 1 + X ^ 2 + X ^ 3 ∧
    posCFDenFlat [1, 2, 2] = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 ∧
    posCFDenFlat [1, 2] = 1 + X ^ 2 := by
  have hp1 : posCFSharpHead 1 = (1, 1) := by rw [posCFSharpHead_nonneg (by omega)]; simp
  have hq2 : polyQRight 2 = 1 + X := by rw [polyQRight_succ, polyQRight_one]; simp
  have hql2 : polyQLeft 2 = 1 + X ^ 2 := by rw [polyQLeft_def]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [posCFNumFlat_cons_cons, hp1, posCFFlatPairAux_singleton]
    simp [hq2, hql2]; ring
  · rw [posCFNumFlat_cons_cons, hp1, posCFFlatPairAux_nil]
    simp [hq2]; ring
  · rw [posCFDenFlat_cons_cons, hp1, posCFFlatPairAux_singleton]
    simp [hq2, hql2]; ring
  · rw [posCFDenFlat_cons_cons, hp1, posCFFlatPairAux_nil]
    simp [hq2]; ring

/-- Explicit `2 × 2` quantized matrix `M_q = R_q J_q R_q^2 J_q R_q^2 J_q` for worked example
`a = (1, 2, 2)`. -/
theorem posCFLaurProd_122 :
    posCFLaurProd [1, 2, 2] =
      tLaurent • !![T 6 + T 5 + 2 * T 4 + T 3 + T 2 + T 1, T 3 + T 2 + 1;
                     T 5 + T 4 + T 3 + T 2 + T 1, T 2 + 1] := by
  have ha : IsPosCF [1, 2, 2] := (isPosCF_def _).mpr ⟨by simp, by simp⟩
  have hmat := shape_matrix_positive ha (by decide : Odd ([1, 2, 2] : List ℤ).length) (by simp)
  have hmin : min 0 (([1, 2, 2] : List ℤ).head (isPosCF_ne_nil ha)) = 0 := by simp
  obtain ⟨hn122, hn12, hd122, hd12⟩ := posCFFlat_122
  have hdrop : ([1, 2, 2] : List ℤ).dropLast = [1, 2] := rfl
  rw [hmat, hmin, T_zero, one_mul, show ([1, 2, 2] : List ℤ).length / 2 = 1 by simp, pow_one]
  congr 1
  rw [hdrop, hn122, hn12, hd122, hd12]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_mul, map_one, map_ofNat,
      toLaurent_X, toLaurent_X_pow, mul_add, mul_one, ← T_add] <;> norm_num <;> ring_nf

theorem posCFLaurProd_122_trace :
    (posCFLaurProd [1, 2, 2]).trace =
      tLaurent * Polynomial.toLaurent (admissibleGenFun [1, 2, 2]) := by
  have h := posCFLaurProd_trace_eq (a := [1, 2, 2]) (by simp) (by decide) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega)
  rwa [show ([1, 2, 2] : List ℤ).length - 1 = 2 by decide,
    show 2 / 2 = 1 by decide, pow_one] at h

/-! ### 3. Sharp Boundary Witness (`m = 0`, `a = [1]`) and Confirmation of `a = [2, 2, 1]` -/

/-- For `a = [1]` (`m = 0`), `M_q = R_q J_q = [[q^2, 1], [q, 1 - q]]`. -/
theorem posCFLaurProd_singleton_one :
    posCFLaurProd [1] = !![T 2, 1; T 1, 1 - T 1] := by
  rw [posCFLaurProd_cons, posCFLaurProd_nil, Matrix.mul_one, laurentRqPow_one, laurentRq_def,
    laurentJq_def]
  have hT2 : (T 1 : ℤ[T;T⁻¹]) * T 1 = T 2 := by rw [← T_add]; norm_num
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · simp [mul_sub, hT2]
  · simp
  · simp
  · simp

/-- Boundary witness for `3 ≤ a.length` (`m = 0`): `Tr(M_q([1])) = t = q^2 - q + 1` has
negative coefficient `-1` at `q^1`. -/
theorem boundary_singleton_one_trace :
    (posCFLaurProd [1]).trace = tLaurent ∧ (posCFLaurProd [1]).trace.coeff 1 = -1 := by
  have htr : (posCFLaurProd [1]).trace = tLaurent := by
    rw [posCFLaurProd_singleton_one, Matrix.trace, Fin.sum_univ_two, tLaurent_def]
    simp; ring
  refine ⟨htr, ?_⟩
  rw [htr, tLaurent_def, ← T_zero (R := ℤ)]
  change (T 2 : ℤ[T;T⁻¹]).coeff 1 - (T 1 : ℤ[T;T⁻¹]).coeff 1 + (T 0 : ℤ[T;T⁻¹]).coeff 1 = -1
  simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  decide

/-- Consequently, `Tr(M_q([1]))` is not the generating function of any finset of lower ideals. -/
theorem boundary_singleton_one_ne_lowerSetGenFun {α : Type*} [LE α] (P : Finset (LowerSet α)) :
    (posCFLaurProd [1]).trace ≠ Polynomial.toLaurent (lowerSetGenFun P) := by
  rw [boundary_singleton_one_trace.1, ← toLaurent_tPoly]
  intro h
  have hp := congrArg (fun p : ℤ[X] ↦ p.coeff 1) (Polynomial.toLaurent_injective h)
  have ht : tPoly.coeff 1 = -1 := by
    simp [tPoly_def, Polynomial.coeff_X, Polynomial.coeff_one]
  have hpos : 0 ≤ (lowerSetGenFun P).coeff 1 := by
    rw [lowerSetGenFun_def, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_nonneg fun I _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    split_ifs <;> omega
  omega

private lemma posCFFlat_221 :
    posCFNumFlat [2, 2, 1] = 1 + X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 ∧
    posCFDenFlat [2, 2] = 1 + X ^ 2 := by
  have hp2 : posCFSharpHead 2 = (1 + X, 1) := by
    rw [posCFSharpHead_nonneg (by omega), show (2 : ℤ).toNat = 2 from rfl,
      polyQRight_succ, polyQRight_one]
    simp
  have hq2 : polyQRight 2 = 1 + X := by rw [polyQRight_succ, polyQRight_one]; simp
  refine ⟨?_, ?_⟩
  · rw [posCFNumFlat_cons_cons, hp2, posCFFlatPairAux_singleton]
    simp [hq2, polyQLeft_one]; ring
  · rw [posCFDenFlat_cons_cons, hp2, posCFFlatPairAux_nil]
    simp [hq2]; ring

/-- For `a = [2, 2, 1]` (`a_{2m+1} = 1`), `Tr(M_q)` equals
`t · (1 + q + 2q^2 + q^3 + 2q^4 + q^5 + q^6)`. -/
theorem posCFLaurProd_221_trace :
    (posCFLaurProd [2, 2, 1]).trace =
      tLaurent ^ (([2, 2, 1].length - 1) / 2) *
        Polynomial.toLaurent (1 + X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6) := by
  have htr := posCFLaurProd_trace_eq_flat (a := [2, 2, 1]) (by simp) (by decide) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega)
  obtain ⟨hn221, hd22⟩ := posCFFlat_221
  rw [htr, show ([2, 2, 1] : List ℤ).dropLast = [2, 2] from rfl, hn221, hd22]
  congr 2; ring

/-- Exact admissible-ideal generating polynomial for `a = [2, 2, 1]` (`a_{2m+1} = 1`):
`1 + X + 2X^2 + X^3 + 2X^4 + X^5 + X^6`. -/
theorem admissibleGenFun_221 :
    admissibleGenFun [2, 2, 1] = 1 + X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 := by
  rw [admissibleGenFun_eq (a := [2, 2, 1]) (by simp) (by decide) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega)]
  obtain ⟨hn221, hd22⟩ := posCFFlat_221
  rw [show ([2, 2, 1] : List ℤ).dropLast = [2, 2] from rfl, hn221, hd22]
  ring

/-- Confirmation of Proposition `\ref{generative_function}` for `a = [2, 2, 1]` (`a_{2m+1} = 1`). -/
theorem posCFLaurProd_221_trace_eq :
    (posCFLaurProd [2, 2, 1]).trace =
      tLaurent ^ (([2, 2, 1].length - 1) / 2) *
        Polynomial.toLaurent (admissibleGenFun [2, 2, 1]) := by
  rw [posCFLaurProd_221_trace, admissibleGenFun_221]

/-! ### 4. Example `\ref{ex_poset}` and Post-Proposition 6.5 Example: Sequence `(2, 2, 4)` -/

private lemma stepsF_224 : stepsF [2, 2, 4] = [true, false, false, true, true, true] := by
  rw [stepsF_cons_cons, stepsFTail_singleton]; rfl

private lemma stepsF_224_len : (stepsF [2, 2, 4]).length = 6 := by
  rw [stepsF_224]; rfl

private lemma stepsF_224_append :
    stepsF [2, 2, 4] ++ [true] = [true, false, false, true, true, true, true] := by
  rw [stepsF_224]; rfl

private lemma stepsF_224_append_len : (stepsF [2, 2, 4] ++ [true]).length = 7 := by
  rw [stepsF_224_append]; rfl

private lemma valleyIdx_224 : valleyIdx [2, 2, 4] = 3 := by
  rw [valleyIdx_def, show ([2, 2, 4] : List ℤ).dropLast = [2, 2] from rfl,
    stepsFPrefix_cons_cons, stepsPairs_nil]
  rfl

/-- Vertex indexing `0, 1, ..., 8` of `\overline{F}^\flat(2, 2, 4)` matching
Example `\ref{ex_poset}`. -/
def ex224Vert : Fin 9 → CircularFenceVert [2, 2, 4]
  | 0 => CircularFenceVert.zero [2, 2, 4]
  | 1 => CircularFenceVert.ofFence ⟨0, by rw [stepsF_224_append_len]; decide⟩
  | 2 => CircularFenceVert.ofFence ⟨1, by rw [stepsF_224_append_len]; decide⟩
  | 3 => CircularFenceVert.ofFence ⟨2, by rw [stepsF_224_append_len]; decide⟩
  | 4 => CircularFenceVert.ofFence ⟨3, by rw [stepsF_224_append_len]; decide⟩
  | 5 => CircularFenceVert.ofFence ⟨4, by rw [stepsF_224_append_len]; decide⟩
  | 6 => CircularFenceVert.ofFence ⟨5, by rw [stepsF_224_append_len]; decide⟩
  | 7 => CircularFenceVert.ofFence ⟨6, by rw [stepsF_224_append_len]; decide⟩
  | 8 => CircularFenceVert.ofFence ⟨7, by rw [stepsF_224_append_len]; decide⟩

private def ex224Idx : CircularFenceVert [2, 2, 4] → Fin 9
  | ⟨none⟩ => 0
  | ⟨some v⟩ => ⟨v.val + 1, by
      have hv := v.isLt
      rw [stepsF_224_append_len] at hv
      simp only [Bool.toNat_false, Nat.reduceAdd] at hv
      omega⟩

private lemma ex224Idx_ex224Vert (i : Fin 9) : ex224Idx (ex224Vert i) = i := by
  fin_cases i <;>
    simp [ex224Idx, ex224Vert, CircularFenceVert.zero_def, CircularFenceVert.ofFence_def]

theorem ex224Vert_injective : Function.Injective ex224Vert :=
  fun i j h ↦ by simpa [ex224Idx_ex224Vert] using congrArg ex224Idx h

theorem ex224Vert_surjective : Function.Surjective ex224Vert := by
  rintro ⟨_ | ⟨v, hv⟩⟩
  · exact ⟨0, by rw [ex224Vert, CircularFenceVert.zero_def]⟩
  · have hv' : v < 8 := by rw [stepsF_224_append_len] at hv; simp at hv; omega
    rcases (by omega :
        v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by rw [ex224Vert, CircularFenceVert.ofFence_def]⟩
    · exact ⟨2, by rw [ex224Vert, CircularFenceVert.ofFence_def]⟩
    · exact ⟨3, by rw [ex224Vert, CircularFenceVert.ofFence_def]⟩
    · exact ⟨4, by rw [ex224Vert, CircularFenceVert.ofFence_def]⟩
    · exact ⟨5, by rw [ex224Vert, CircularFenceVert.ofFence_def]⟩
    · exact ⟨6, by rw [ex224Vert, CircularFenceVert.ofFence_def]⟩
    · exact ⟨7, by rw [ex224Vert, CircularFenceVert.ofFence_def]⟩
    · exact ⟨8, by rw [ex224Vert, CircularFenceVert.ofFence_def]⟩

private lemma ex224_prevLastVert : prevLastVert [2, 2, 4] = ex224Vert 7 := by
  rw [prevLastVert_def, ex224Vert]; congr 1; ext; simp [stepsF_224_len]

private lemma ex224_lastVert : lastVert [2, 2, 4] = ex224Vert 8 := by
  rw [lastVert_def, ex224Vert]; congr 1; ext; simp [stepsF_224_len]

private lemma ex224_whitePrev : whitePrev [2, 2, 4] = ex224Vert 3 := by
  rw [whitePrev_def, ex224Vert]; congr 1; ext
  simp [valleyIdx_224, stepsF_224_len]

private lemma ex224_whiteValley : whiteValley [2, 2, 4] = ex224Vert 4 := by
  rw [whiteValley_def, ex224Vert]; congr 1; ext
  simp [valleyIdx_224, stepsF_224_len]

/-- Explicit poset relation on `Fin 9` for `\overline{F}^\flat(2, 2, 4)` in
Example `\ref{ex_poset}`: `v_0 < v_1 < v_2 > v_3 > v_4 < v_5 < v_6 < v_7 < v_8` and `v_0 < v_5`. -/
def ex224Rel : Fin 9 → Fin 9 → Bool
  | 0, 0 | 0, 1 | 0, 2 | 0, 5 | 0, 6 | 0, 7 | 0, 8 => true
  | 1, 1 | 1, 2 => true
  | 2, 2 => true
  | 3, 2 | 3, 3 => true
  | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, 6 | 4, 7 | 4, 8 => true
  | 5, 5 | 5, 6 | 5, 7 | 5, 8 => true
  | 6, 6 | 6, 7 | 6, 8 => true
  | 7, 7 | 7, 8 => true
  | 8, 8 => true
  | _, _ => false

private lemma valleyTargetLE_224 (v : FenceVert (stepsF [2, 2, 4] ++ [true]) false) :
    valleyTargetLE [2, 2, 4] v ↔
      fenceChainLE [true, false, false, true, true, true, true] 4 v.val := by
  rw [valleyTargetLE_def]
  have hlen : valleyIdx [2, 2, 4] + 1 ≤ (stepsF [2, 2, 4] ++ [true]).length := by
    rw [valleyIdx_224, stepsF_224_append_len]; decide
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨hlen, ?_⟩⟩
  · simp only [fenceVert_false_le_iff, stepsF_224_append, valleyIdx_224] at h
    exact h
  · simp only [fenceVert_false_le_iff, stepsF_224_append, valleyIdx_224]
    exact h

/-- Order characterization on `\overline{F}^\flat(2, 2, 4)` via `ex224Rel`. -/
theorem ex224Vert_le_iff (j i : Fin 9) :
    ex224Vert j ≤ ex224Vert i ↔ ex224Rel j i = true := by
  fin_cases j <;> fin_cases i <;>
    simp only [ex224Vert, circularFenceVert_zero_le_zero, circularFenceVert_zero_le_ofFence,
      circularFenceVert_ofFence_le_ofFence, not_circularFenceVert_ofFence_le_zero,
      valleyTargetLE_224, fenceVert_false_le_iff, stepsF_224_append, ex224Rel] <;>
    decide

private def ex224IdealOf (s : Finset (Fin 9))
    (hs : ∀ ⦃i j : Fin 9⦄, ex224Rel j i = true → i ∈ s → j ∈ s) :
    LowerSet (CircularFenceVert [2, 2, 4]) where
  carrier := ex224Vert '' (s : Set (Fin 9))
  lower' := by
    rintro x y hyx ⟨i, hi, rfl⟩
    obtain ⟨j, rfl⟩ := ex224Vert_surjective y
    exact ⟨j, hs ((ex224Vert_le_iff j i).mp hyx) hi, rfl⟩

private lemma mem_ex224IdealOf (s : Finset (Fin 9))
    (hs : ∀ ⦃i j : Fin 9⦄, ex224Rel j i = true → i ∈ s → j ∈ s) (i : Fin 9) :
    ex224Vert i ∈ ex224IdealOf s hs ↔ i ∈ s :=
  ex224Vert_injective.mem_set_image

private lemma card_ex224IdealOf (s : Finset (Fin 9))
    (hs : ∀ ⦃i j : Fin 9⦄, ex224Rel j i = true → i ∈ s → j ∈ s) :
    Nat.card (ex224IdealOf s hs : Set (CircularFenceVert [2, 2, 4])) = s.card := by
  change Nat.card (ex224Vert '' (s : Set (Fin 9))) = s.card
  rw [Nat.card_image_of_injective ex224Vert_injective, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- The unique size-`1` admissible ideal `{0}` of `\overline{F}^\flat(2, 2, 4)`. -/
def ex224Ideal0 : LowerSet (CircularFenceVert [2, 2, 4]) :=
  ex224IdealOf {0} (by decide)

/-- Size-`2` admissible ideal `{0, 1}` of `\overline{F}^\flat(2, 2, 4)`. -/
def ex224Ideal01 : LowerSet (CircularFenceVert [2, 2, 4]) :=
  ex224IdealOf {0, 1} (by decide)

/-- Size-`2` admissible ideal `{0, 4}` of `\overline{F}^\flat(2, 2, 4)`. -/
def ex224Ideal04 : LowerSet (CircularFenceVert [2, 2, 4]) :=
  ex224IdealOf {0, 4} (by decide)

/-- Size-`2` admissible ideal `{3, 4}` of `\overline{F}^\flat(2, 2, 4)`. -/
def ex224Ideal34 : LowerSet (CircularFenceVert [2, 2, 4]) :=
  ex224IdealOf {3, 4} (by decide)

theorem ex224Ideal0_admissible : IsAdmissibleIdeal [2, 2, 4] ex224Ideal0 := by
  rw [isAdmissibleIdeal_def, show CircularFenceVert.zero [2, 2, 4] = ex224Vert 0 from rfl,
    ex224_lastVert, ex224_prevLastVert, ex224_whitePrev, ex224_whiteValley]
  simp only [ex224Ideal0, mem_ex224IdealOf]; decide

theorem ex224Ideal01_admissible : IsAdmissibleIdeal [2, 2, 4] ex224Ideal01 := by
  rw [isAdmissibleIdeal_def, show CircularFenceVert.zero [2, 2, 4] = ex224Vert 0 from rfl,
    ex224_lastVert, ex224_prevLastVert, ex224_whitePrev, ex224_whiteValley]
  simp only [ex224Ideal01, mem_ex224IdealOf]; decide

theorem ex224Ideal04_admissible : IsAdmissibleIdeal [2, 2, 4] ex224Ideal04 := by
  rw [isAdmissibleIdeal_def, show CircularFenceVert.zero [2, 2, 4] = ex224Vert 0 from rfl,
    ex224_lastVert, ex224_prevLastVert, ex224_whitePrev, ex224_whiteValley]
  simp only [ex224Ideal04, mem_ex224IdealOf]; decide

theorem ex224Ideal34_admissible : IsAdmissibleIdeal [2, 2, 4] ex224Ideal34 := by
  rw [isAdmissibleIdeal_def, show CircularFenceVert.zero [2, 2, 4] = ex224Vert 0 from rfl,
    ex224_lastVert, ex224_prevLastVert, ex224_whitePrev, ex224_whiteValley]
  simp only [ex224Ideal34, mem_ex224IdealOf]; decide

theorem ex224Ideal0_card :
    Nat.card (ex224Ideal0 : Set (CircularFenceVert [2, 2, 4])) = 1 := by
  rw [ex224Ideal0, card_ex224IdealOf]; decide

theorem ex224Ideal01_card :
    Nat.card (ex224Ideal01 : Set (CircularFenceVert [2, 2, 4])) = 2 := by
  rw [ex224Ideal01, card_ex224IdealOf]; decide

theorem ex224Ideal04_card :
    Nat.card (ex224Ideal04 : Set (CircularFenceVert [2, 2, 4])) = 2 := by
  rw [ex224Ideal04, card_ex224IdealOf]; decide

theorem ex224Ideal34_card :
    Nat.card (ex224Ideal34 : Set (CircularFenceVert [2, 2, 4])) = 2 := by
  rw [ex224Ideal34, card_ex224IdealOf]; decide

private lemma ex224_ideal_finset_rep (I : LowerSet (CircularFenceVert [2, 2, 4])) :
    ∃ S : Finset (Fin 9),
      (∀ i : Fin 9, i ∈ S ↔ ex224Vert i ∈ I) ∧
      Nat.card (I : Set (CircularFenceVert [2, 2, 4])) = S.card := by
  classical
  let S : Finset (Fin 9) := Finset.univ.filter (fun i : Fin 9 ↦ ex224Vert i ∈ I)
  have hmem : ∀ i : Fin 9, i ∈ S ↔ ex224Vert i ∈ I := fun i ↦ by simp [S]
  have hset : (I : Set (CircularFenceVert [2, 2, 4])) = ex224Vert '' (S : Set (Fin 9)) := by
    ext x
    obtain ⟨i, rfl⟩ := ex224Vert_surjective x
    change ex224Vert i ∈ I ↔ ex224Vert i ∈ ex224Vert '' (S : Set (Fin 9))
    rw [ex224Vert_injective.mem_set_image]
    exact (hmem i).symm
  refine ⟨S, hmem, ?_⟩
  rw [hset, Nat.card_image_of_injective ex224Vert_injective, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]

private lemma ex224_eq_of_finset (I : LowerSet (CircularFenceVert [2, 2, 4]))
    {s : Finset (Fin 9)} {hs : ∀ ⦃i j : Fin 9⦄, ex224Rel j i = true → i ∈ s → j ∈ s}
    (h : ∀ i : Fin 9, ex224Vert i ∈ I ↔ i ∈ s) :
    I = ex224IdealOf s hs := by
  ext x
  obtain ⟨i, rfl⟩ := ex224Vert_surjective x
  change ex224Vert i ∈ I ↔ ex224Vert i ∈ ex224IdealOf s hs
  rw [h i, mem_ex224IdealOf]

/-- The unique admissible ideal of `\overline{F}^\flat(2, 2, 4)` of size `1` is `{0}`
(Example `\ref{ex_poset}`). -/
theorem isAdmissibleIdeal_224_card_one_iff (I : LowerSet (CircularFenceVert [2, 2, 4])) :
    IsAdmissibleIdeal [2, 2, 4] I →
      Nat.card (I : Set (CircularFenceVert [2, 2, 4])) = 1 →
      I = ex224Ideal0 := by
  classical
  intro hadm hcard
  obtain ⟨S, hmem, hScard⟩ := ex224_ideal_finset_rep I
  have hcard1 : S.card = 1 := hScard.symm.trans hcard
  have h0_le : ∀ i ∈ ({1, 2, 5, 6, 7, 8} : Finset (Fin 9)), ex224Vert 0 ≤ ex224Vert i := by
    intro i hi
    fin_cases i <;> first | exact absurd hi (by decide) | exact (ex224Vert_le_iff _ _).mpr rfl
  by_cases h0 : 0 ∈ S
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
    have h0a : (0 : Fin 9) = a := by simpa [ha] using h0
    have hS0 : S = {0} := ha.trans (by rw [h0a])
    exact ex224_eq_of_finset I fun i ↦ by rw [← hmem i, hS0]
  · have h34 : 3 ∈ S ↔ 4 ∈ S := by
      have h' := (isAdmissibleIdeal_def _ _).mp hadm |>.2 (fun h ↦ h0 ((hmem 0).mpr h))
      rw [ex224_whitePrev, ex224_whiteValley] at h'
      exact (hmem 3).trans (h'.trans (hmem 4).symm)
    have hsub : S ⊆ {3, 4} := by
      intro i hi
      have hni : ex224Vert i ∈ I := (hmem i).mp hi
      have h0n : ¬ ex224Vert 0 ≤ ex224Vert i := fun hle ↦
        h0 ((hmem 0).mpr (I.lower hle hni))
      fin_cases i
      · exact absurd hi h0
      · exact absurd (h0_le 1 (by decide)) h0n
      · exact absurd (h0_le 2 (by decide)) h0n
      · decide
      · decide
      · exact absurd (h0_le 5 (by decide)) h0n
      · exact absurd (h0_le 6 (by decide)) h0n
      · exact absurd (h0_le 7 (by decide)) h0n
      · exact absurd (h0_le 8 (by decide)) h0n
    by_cases h3 : 3 ∈ S
    · have h4 : 4 ∈ S := h34.mp h3
      have hge : ({3, 4} : Finset (Fin 9)).card ≤ S.card :=
        Finset.card_le_card fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
      have hc34 : ({3, 4} : Finset (Fin 9)).card = 2 := by decide
      omega
    · have h4 : 4 ∉ S := fun h ↦ h3 (h34.mpr h)
      have hle : S.card ≤ ({} : Finset (Fin 9)).card :=
        Finset.card_le_card fun x hx ↦ by
          have hx' := hsub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl <;> contradiction
      simp only [Finset.card_empty] at hle
      omega

/-- The three admissible ideals of `\overline{F}^\flat(2, 2, 4)` of size `2` are `{0, 1}`,
`{0, 4}`, and `{3, 4}` (Example `\ref{ex_poset}`). -/
theorem isAdmissibleIdeal_224_card_two_iff (I : LowerSet (CircularFenceVert [2, 2, 4])) :
    IsAdmissibleIdeal [2, 2, 4] I →
      Nat.card (I : Set (CircularFenceVert [2, 2, 4])) = 2 →
      I = ex224Ideal01 ∨ I = ex224Ideal04 ∨ I = ex224Ideal34 := by
  classical
  intro hadm hcard
  obtain ⟨S, hmem, hScard⟩ := ex224_ideal_finset_rep I
  have hcard2 : S.card = 2 := hScard.symm.trans hcard
  have hle_rel : ∀ j i : Fin 9, ex224Rel j i = true → i ∈ S → j ∈ S := by
    intro j i hrel hi
    exact (hmem j).mpr (I.lower ((ex224Vert_le_iff j i).mpr hrel) ((hmem i).mp hi))
  by_cases h0 : 0 ∈ S
  · have h2_not : 2 ∉ S := by
      intro h2
      have h1 : 1 ∈ S := hle_rel 1 2 rfl h2
      have hge : ({0, 1, 2} : Finset (Fin 9)).card ≤ S.card :=
        Finset.card_le_card fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      have hc : ({0, 1, 2} : Finset (Fin 9)).card = 3 := by decide
      omega
    have h3_not : 3 ∉ S := by
      intro h3
      have h4 : 4 ∈ S := hle_rel 4 3 rfl h3
      have hge : ({0, 3, 4} : Finset (Fin 9)).card ≤ S.card :=
        Finset.card_le_card fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      have hc : ({0, 3, 4} : Finset (Fin 9)).card = 3 := by decide
      omega
    have h_tail_not : ∀ x ∈ ({5, 6, 7, 8} : Finset (Fin 9)), x ∉ S := by
      intro x hx hxS
      have h4 : 4 ∈ S := by
        fin_cases x <;> simp at hx <;> exact hle_rel 4 _ rfl hxS
      have hne0 : x ≠ 0 := by fin_cases x <;> simp at hx ⊢
      have hne4 : x ≠ 4 := by fin_cases x <;> simp at hx ⊢
      have hsub : {0, 4, x} ⊆ S := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      have hcard3 : ({0, 4, x} : Finset (Fin 9)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne0.symm]),
          Finset.card_insert_of_notMem (by simp [hne4.symm]), Finset.card_singleton]
      have hge := Finset.card_le_card hsub
      omega
    have hsub : S ⊆ {0, 1, 4} := by
      intro i hi
      fin_cases i
      · decide
      · decide
      · exact absurd hi h2_not
      · exact absurd hi h3_not
      · decide
      · exact absurd hi (h_tail_not 5 (by decide))
      · exact absurd hi (h_tail_not 6 (by decide))
      · exact absurd hi (h_tail_not 7 (by decide))
      · exact absurd hi (h_tail_not 8 (by decide))
    by_cases h1 : 1 ∈ S
    · left
      have hS01 : S = {0, 1} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr h1⟩)
        (by rw [hcard2]; decide)).symm
      exact ex224_eq_of_finset I fun i ↦ by rw [← hmem i, hS01]
    · by_cases h4 : 4 ∈ S
      · right; left
        have hS04 : S = {0, 4} := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr h4⟩)
          (by rw [hcard2]; decide)).symm
        exact ex224_eq_of_finset I fun i ↦ by rw [← hmem i, hS04]
      · have hle1 : S.card ≤ ({0} : Finset (Fin 9)).card :=
          Finset.card_le_card fun x hx ↦ by
            have hx' := hsub hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with rfl | rfl | rfl
            · exact Finset.mem_singleton_self 0
            · exact absurd hx h1
            · exact absurd hx h4
        simp at hle1; omega
  · right; right
    have hsub : S ⊆ {3, 4} := by
      intro i hi
      fin_cases i
      · exact absurd hi h0
      · exact absurd (hle_rel 0 1 rfl hi) h0
      · exact absurd (hle_rel 0 2 rfl hi) h0
      · decide
      · decide
      · exact absurd (hle_rel 0 5 rfl hi) h0
      · exact absurd (hle_rel 0 6 rfl hi) h0
      · exact absurd (hle_rel 0 7 rfl hi) h0
      · exact absurd (hle_rel 0 8 rfl hi) h0
    have hS34 : S = {3, 4} := Finset.eq_of_subset_of_card_le hsub (by rw [hcard2]; decide)
    exact ex224_eq_of_finset I fun i ↦ by rw [← hmem i, hS34]

private lemma posCFFlat_224 :
    posCFNumFlat [2, 2, 4] =
      1 + 2 * X + 3 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 + 3 * X ^ 5 + 3 * X ^ 6 + X ^ 7 + X ^ 8 ∧
    posCFNumFlat [2, 2] = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 ∧
    posCFDenFlat [2, 2, 4] =
      1 + X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 ∧
    posCFDenFlat [2, 2] = 1 + X ^ 2 := by
  have hp2 : posCFSharpHead 2 = (1 + X, 1) := by
    rw [posCFSharpHead_nonneg (by omega), show (2 : ℤ).toNat = 2 from rfl,
      polyQRight_succ, polyQRight_one]
    simp
  have hq2 : polyQRight 2 = 1 + X := by rw [polyQRight_succ, polyQRight_one]; simp
  have hql4 : polyQLeft 4 = 1 + X + X ^ 2 + X ^ 4 := by
    rw [polyQLeft_def, show 4 - 1 = 3 from rfl, polyQRight_succ, hq2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [posCFNumFlat_cons_cons, hp2, posCFFlatPairAux_singleton]
    simp [hq2, hql4]; ring
  · rw [posCFNumFlat_cons_cons, hp2, posCFFlatPairAux_nil]
    simp [hq2]; ring
  · rw [posCFDenFlat_cons_cons, hp2, posCFFlatPairAux_singleton]
    simp [hq2, hql4]; ring
  · rw [posCFDenFlat_cons_cons, hp2, posCFFlatPairAux_nil]
    simp [hq2]; ring

/-- Explicit `2 × 2` quantized matrix `M_q = R_q^2 J_q R_q^2 J_q R_q^4 J_q` for `a = (2, 2, 4)`
matching the post-Proposition 6.5 example (`quantized_symmetriesv4.tex:1755-1765`). -/
theorem posCFLaurProd_224 :
    posCFLaurProd [2, 2, 4] =
      tLaurent •
        !![T 9 + T 8 + 3 * T 7 + 3 * T 6 + 4 * T 5 + 4 * T 4 + 3 * T 3 + 2 * T 2 + T 1,
           T 4 + T 3 + T 2 + T 1 + 1;
           T 7 + T 6 + T 5 + 2 * T 4 + 2 * T 3 + T 2 + T 1,
           T 2 + 1] := by
  have ha : IsPosCF [2, 2, 4] := (isPosCF_def _).mpr ⟨by simp, by simp⟩
  have hmat := shape_matrix_positive ha (by decide : Odd ([2, 2, 4] : List ℤ).length) (by simp)
  have hmin : min 0 (([2, 2, 4] : List ℤ).head (isPosCF_ne_nil ha)) = 0 := by simp
  obtain ⟨hn224, hn22, hd224, hd22⟩ := posCFFlat_224
  have hdrop : ([2, 2, 4] : List ℤ).dropLast = [2, 2] := rfl
  rw [hmat, hmin, T_zero, one_mul, show ([2, 2, 4] : List ℤ).length / 2 = 1 by simp, pow_one]
  congr 1
  rw [hdrop, hn224, hn22, hd224, hd22]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_mul, map_one, map_ofNat,
      toLaurent_X, toLaurent_X_pow, mul_add, mul_one, ← T_add] <;> norm_num <;> ring_nf

/-- Explicit trace `Tr(M_q)` for `a = (2, 2, 4)` matching `quantized_symmetriesv4.tex:1763`. -/
theorem posCFLaurProd_224_trace :
    (posCFLaurProd [2, 2, 4]).trace =
      tLaurent * Polynomial.toLaurent
        (1 + X + 3 * X ^ 2 + 3 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 +
          3 * X ^ 6 + 3 * X ^ 7 + X ^ 8 + X ^ 9) := by
  rw [posCFLaurProd_224]
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Fin.isValue, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_add, map_mul, map_one, map_ofNat, toLaurent_X, toLaurent_X_pow]
  norm_num
  ring

/-- Exact admissible-ideal generating polynomial for `a = [2, 2, 4]`:
`1 + X + 3X^2 + 3X^3 + 4X^4 + 4X^5 + 3X^6 + 3X^7 + X^8 + X^9`. -/
theorem admissibleGenFun_224 :
    admissibleGenFun [2, 2, 4] =
      1 + X + 3 * X ^ 2 + 3 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 +
        3 * X ^ 6 + 3 * X ^ 7 + X ^ 8 + X ^ 9 := by
  rw [admissibleGenFun_eq (a := [2, 2, 4]) (by simp) (by decide) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega)]
  obtain ⟨hn224, _, _, hd22⟩ := posCFFlat_224
  rw [show ([2, 2, 4] : List ℤ).dropLast = [2, 2] from rfl, hn224, hd22]
  ring

/-- Confirmation of Proposition `\ref{generative_function}` for `a = [2, 2, 4]`. -/
theorem posCFLaurProd_224_trace_eq :
    (posCFLaurProd [2, 2, 4]).trace =
      tLaurent * Polynomial.toLaurent (admissibleGenFun [2, 2, 4]) := by
  rw [posCFLaurProd_224_trace, admissibleGenFun_224]

end Papers.arxiv_2503_02122
