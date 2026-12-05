module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "Chung-Graham and Zeckendorf
   representations", arXiv:2502.18870, https://arxiv.org/abs/2502.18870. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18870.ZeckendorfAddition

import Mathlib.Data.Nat.Fib.Basic

/-!
# `fibcg` Conversion and Chung–Graham Addition (`cgadd`)

This module formalizes the conversion automaton `fibcg` between Zeckendorf and Chung–Graham
representations (Figure `\ref{fibcg}`), the Chung–Graham addition automaton `cgadd`, and all three
Walnut `eval tcg` verification theorems together with the single-zero padding sharpness
counterexample from Section 2 of Rob Burns, *Chung-Graham and Zeckendorf representations*
(`arXiv:2502.18870`).

## Main declarations

* `Papers.arxiv_2502_18870.fibcgLanguage`, `Papers.arxiv_2502_18870.mem_fibcgLanguage_iff`,
  `Papers.arxiv_2502_18870.isRegular_fibcgLanguage`: the `fibcg` automaton converting between
  valid Zeckendorf and Chung–Graham representations.
* `Papers.arxiv_2502_18870.cgaddLanguage`, `Papers.arxiv_2502_18870.mem_cgaddLanguage_iff`,
  `Papers.arxiv_2502_18870.isRegular_cgaddLanguage`: the `cgadd` automaton for addition in the
  Chung–Graham representation.
* `Papers.arxiv_2502_18870.exists_mem_cgaddLanguage_of_cg0`: existence of `z` in `cgadd(x, y, z)`
  when `x` and `y` are valid Chung–Graham representations padded with `00` (`cg0`).
* `Papers.arxiv_2502_18870.not_exists_mem_cgaddLanguage_of_single_zero_pad`: sharpness witness
  `x = y = [2, 0]` showing that padding with a single `0` is insufficient for existence of `z`.
* `Papers.arxiv_2502_18870.mem_cgeq_of_mem_cgaddLanguage`,
  `Papers.arxiv_2502_18870.unique_mem_cgaddLanguage_of_equal_length`: uniqueness of `z` in
  `cgadd(x, y, z)` (`cgeq(z, w)`), holding even with single-zero padding.
* `Papers.arxiv_2502_18870.zeckAdd_iff_cgadd_of_fibcg`: equivalence between Zeckendorf addition
  `u + v = w` and Chung–Graham addition `cgadd(x, y, z)` under `fibcg`.

## Source correspondence

* Section 2 (`\label{fibcg}`, `fibcg`): `fibcgLanguage`, `mem_fibcgLanguage_iff`,
  `isRegular_fibcgLanguage`.
* Section 2 (`cgadd`, `eval tcg` existence, uniqueness, and correctness): `cgaddLanguage`,
  `mem_cgaddLanguage_iff`, `isRegular_cgaddLanguage`, `exists_mem_cgaddLanguage_of_cg0`,
  `not_exists_mem_cgaddLanguage_of_single_zero_pad`, `mem_cgeq_of_mem_cgaddLanguage`,
  `unique_mem_cgaddLanguage_of_equal_length`, `zeckAdd_iff_cgadd_of_fibcg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_18870

/-! ### The `fibcg` conversion automaton (Figure `\ref{fibcg}`) -/

/-- The `fibcg` language over `Fin 2 × Fin 3` accepting equal-length LSD pairs `(u, x)` where `u`
is a valid Zeckendorf representation, `x` is a valid Chung–Graham representation, and
`finWordEval u = finWordEval x`. -/
def fibcgLanguage : Language (Fin 2 × Fin 3) :=
  { p | IsValidZeckWord (p.map Prod.fst) ∧
        IsValidCGWord (p.map Prod.snd) ∧
        finWordEval (p.map Prod.fst) = finWordEval (p.map Prod.snd) }

/-- Definitional unfolding of `fibcgLanguage`. -/
theorem fibcgLanguage_def :
    fibcgLanguage =
      { p : List (Fin 2 × Fin 3) |
        IsValidZeckWord (p.map Prod.fst) ∧
        IsValidCGWord (p.map Prod.snd) ∧
        finWordEval (p.map Prod.fst) = finWordEval (p.map Prod.snd) } := by
  unfold fibcgLanguage; rfl

/-- Membership characterization for `fibcgLanguage` on equal-length words `(u, x)`. -/
@[simp, grind =]
theorem mem_fibcgLanguage_iff {u : List (Fin 2)} {x : List (Fin 3)} (hux : u.length = x.length) :
    List.zip u x ∈ fibcgLanguage ↔
      IsValidZeckWord u ∧ IsValidCGWord x ∧ finWordEval u = finWordEval x := by
  change IsValidZeckWord ((List.zip u x).map Prod.fst) ∧
      IsValidCGWord ((List.zip u x).map Prod.snd) ∧
      finWordEval ((List.zip u x).map Prod.fst) =
        finWordEval ((List.zip u x).map Prod.snd) ↔ _
  rw [map_fst_zip_eq hux, map_snd_zip_eq hux]

/-- Regularity of `fibcgLanguage`, proved via the paper's Walnut construction
`"$cgval(x) & (Ey,z $cgsplit(x,y,z) & ?lsd_fib u=y+z)"`. -/
theorem isRegular_fibcgLanguage : Language.IsRegular fibcgLanguage := by
  let Lsplit : Language ((Fin 2 × Fin 3) × (Fin 2 × Fin 2)) :=
    (List.map fun q : (Fin 2 × Fin 3) × (Fin 2 × Fin 2) ↦ (q.1.2, q.2)) ⁻¹'
      cgsplitRegEx.matches'
  let Ladd : Language ((Fin 2 × Fin 3) × (Fin 2 × Fin 2)) :=
    (List.map fun q : (Fin 2 × Fin 3) × (Fin 2 × Fin 2) ↦ (q.1.1, q.2)) ⁻¹'
      zeckAddLanguage
  let Lval : Language ((Fin 2 × Fin 3) × (Fin 2 × Fin 2)) :=
    (List.map fun q : (Fin 2 × Fin 3) × (Fin 2 × Fin 2) ↦ q.1.2) ⁻¹'
      { x : List (Fin 3) | IsValidCGWord x }
  have hreg : Language.IsRegular
      { p : List (Fin 2 × Fin 3) | ∃ yz : List (Fin 2 × Fin 2),
        p.length = yz.length ∧ List.zip p yz ∈ { q | q ∈ Lsplit ∧ q ∈ Ladd ∧ q ∈ Lval } } :=
    isRegular_exists_snd
      (isRegular_inter (isRegular_comap _ isRegular_cgsplitLanguage)
        (isRegular_inter (isRegular_comap _ isRegular_zeckAddLanguage)
          (isRegular_comap _ isRegular_isValidCGWordLanguage)))
  suffices hlang : fibcgLanguage =
      { p : List (Fin 2 × Fin 3) | ∃ yz : List (Fin 2 × Fin 2),
        p.length = yz.length ∧ List.zip p yz ∈ { q | q ∈ Lsplit ∧ q ∈ Ladd ∧ q ∈ Lval } } by
    rwa [hlang]
  ext p
  change (IsValidZeckWord (p.map Prod.fst) ∧ IsValidCGWord (p.map Prod.snd) ∧
      finWordEval (p.map Prod.fst) = finWordEval (p.map Prod.snd)) ↔
    ∃ yz : List (Fin 2 × Fin 2), p.length = yz.length ∧
      ((List.zip p yz).map fun q : (Fin 2 × Fin 3) × (Fin 2 × Fin 2) ↦ (q.1.2, q.2)) ∈
        cgsplitRegEx.matches' ∧
      ((List.zip p yz).map fun q : (Fin 2 × Fin 3) × (Fin 2 × Fin 2) ↦ (q.1.1, q.2)) ∈
        zeckAddLanguage ∧
      IsValidCGWord ((List.zip p yz).map fun q : (Fin 2 × Fin 3) × (Fin 2 × Fin 2) ↦ q.1.2)
  constructor
  · rintro ⟨hu, hx, heval⟩
    let u := p.map Prod.fst
    let x := p.map Prod.snd
    refine ⟨List.zip (cgSplitLeft x) (cgSplitRight x), by simp [x], ?_, ?_, ?_⟩
    · have hmap : (List.zip p (List.zip (cgSplitLeft x) (cgSplitRight x))).map
          (fun q : (Fin 2 × Fin 3) × (Fin 2 × Fin 2) ↦ (q.1.2, q.2)) =
          List.zip x (List.zip (cgSplitLeft x) (cgSplitRight x)) := by
        apply List.ext_getElem (by simp [x])
        intro i hi1 hi2
        simp [x]
      rw [hmap]
      exact zip_cgSplit_mem_cgsplit x
    · have hmap : (List.zip p (List.zip (cgSplitLeft x) (cgSplitRight x))).map
          (fun q : (Fin 2 × Fin 3) × (Fin 2 × Fin 2) ↦ (q.1.1, q.2)) =
          List.zip u (List.zip (cgSplitLeft x) (cgSplitRight x)) := by
        apply List.ext_getElem (by simp [u, x])
        intro i hi1 hi2
        simp [u, x]
      rw [hmap, mem_zeckAddLanguage_iff (by simp [u, x]) (by simp [u, x])]
      have hsplit := zip_cgSplit_mem_cgsplit x
      have hzeck := isValidZeckWord_of_mem_cgsplit (by simp [x]) (by simp [x]) hsplit hx
      have hsum := finWordEval_eq_add_of_mem_cgsplit (by simp [x]) (by simp [x]) hsplit
      exact ⟨hu, hzeck.1, hzeck.2, heval.trans hsum⟩
    · have hmap : (List.zip p (List.zip (cgSplitLeft x) (cgSplitRight x))).map
          (fun q : (Fin 2 × Fin 3) × (Fin 2 × Fin 2) ↦ q.1.2) = x := by
        apply List.ext_getElem (by simp [x])
        intro i hi1 hi2
        simp [x]
      rw [hmap]
      exact hx
  · rintro ⟨yz, hlen, h1, hadd, hx⟩
    rw [zeckAddLanguage_def] at hadd
    obtain ⟨hu, _, _, hsum_add⟩ := hadd
    have hmap_u : ((List.zip p yz).map
        (fun q : (Fin 2 × Fin 3) × (Fin 2 × Fin 2) ↦ (q.1.1, q.2))).map Prod.fst =
        p.map Prod.fst := by
      apply List.ext_getElem (by simp [hlen]); intro i hi1 hi2; simp
    have hmap_x : (List.zip p yz).map (fun q : (Fin 2 × Fin 3) × (Fin 2 × Fin 2) ↦ q.1.2) =
        p.map Prod.snd := by
      apply List.ext_getElem (by simp [hlen]); intro i hi1 hi2; simp
    rw [hmap_u] at hu hsum_add
    rw [hmap_x] at hx
    have hzip_split : List.zip (p.map Prod.snd) (List.zip (yz.map Prod.fst) (yz.map Prod.snd)) =
        (List.zip p yz).map fun q : (Fin 2 × Fin 3) × (Fin 2 × Fin 2) ↦ (q.1.2, q.2) := by
      apply List.ext_getElem (by simp [hlen]); intro i hi1 hi2; simp
    have hsum_split := finWordEval_eq_add_of_mem_cgsplit (by simp [hlen]) (by simp [hlen])
      (hzip_split ▸ h1)
    have hy_eq : yz.map Prod.fst =
        ((List.zip p yz).map (fun q : (Fin 2 × Fin 3) × (Fin 2 × Fin 2) ↦ (q.1.1, q.2))).map
          (fun x ↦ x.2.1) := by
      apply List.ext_getElem (by simp [hlen]); intro i hi1 hi2; simp
    have hz_eq : yz.map Prod.snd =
        ((List.zip p yz).map (fun q : (Fin 2 × Fin 3) × (Fin 2 × Fin 2) ↦ (q.1.1, q.2))).map
          (fun x ↦ x.2.2) := by
      apply List.ext_getElem (by simp [hlen]); intro i hi1 hi2; simp
    rw [hy_eq, hz_eq] at hsum_split
    exact ⟨hu, hx, hsum_add.trans hsum_split.symm⟩

/-! ### Chung–Graham addition `cgadd` and Walnut `eval tcg` verification theorems -/

/-- The `cgadd` language over `Fin 3 × Fin 3 × Fin 3` accepting equal-length LSD triples `(x, y, z)`
of valid Chung–Graham words satisfying `finWordEval x + finWordEval y = finWordEval z`. -/
def cgaddLanguage : Language (Fin 3 × Fin 3 × Fin 3) :=
  { t | IsValidCGWord (t.map Prod.fst) ∧
        IsValidCGWord (t.map (fun q ↦ q.2.1)) ∧
        IsValidCGWord (t.map (fun q ↦ q.2.2)) ∧
        finWordEval (t.map Prod.fst) + finWordEval (t.map (fun q ↦ q.2.1)) =
          finWordEval (t.map (fun q ↦ q.2.2)) }

/-- Definitional unfolding of `cgaddLanguage`. -/
theorem cgaddLanguage_def :
    cgaddLanguage =
      { t : List (Fin 3 × Fin 3 × Fin 3) |
        IsValidCGWord (t.map Prod.fst) ∧
        IsValidCGWord (t.map (fun q ↦ q.2.1)) ∧
        IsValidCGWord (t.map (fun q ↦ q.2.2)) ∧
        finWordEval (t.map Prod.fst) + finWordEval (t.map (fun q ↦ q.2.1)) =
          finWordEval (t.map (fun q ↦ q.2.2)) } := by
  unfold cgaddLanguage; rfl

/-- Membership characterization for `cgaddLanguage` on equal-length ternary words `(x, y, z)`. -/
theorem mem_cgaddLanguage_iff {x y z : List (Fin 3)} (hxy : x.length = y.length)
    (hxz : x.length = z.length) :
    List.zip x (List.zip y z) ∈ cgaddLanguage ↔
      IsValidCGWord x ∧ IsValidCGWord y ∧ IsValidCGWord z ∧
        finWordEval x + finWordEval y = finWordEval z := by
  have hp : x.length = (List.zip y z).length := by simp [← hxy, ← hxz]
  have hx : (List.zip x (List.zip y z)).map Prod.fst = x := map_fst_zip_eq hp
  have hyz : (List.zip x (List.zip y z)).map Prod.snd = List.zip y z := map_snd_zip_eq hp
  have hy : (List.zip x (List.zip y z)).map (fun q ↦ q.2.1) = y := by
    change (List.zip x (List.zip y z)).map (Prod.fst ∘ Prod.snd) = y
    rw [← List.map_map, hyz]; exact map_fst_zip_eq (hxy.symm.trans hxz)
  have hz : (List.zip x (List.zip y z)).map (fun q ↦ q.2.2) = z := by
    change (List.zip x (List.zip y z)).map (Prod.snd ∘ Prod.snd) = z
    rw [← List.map_map, hyz]; exact map_snd_zip_eq (hxy.symm.trans hxz)
  change IsValidCGWord ((List.zip x (List.zip y z)).map Prod.fst) ∧
      IsValidCGWord ((List.zip x (List.zip y z)).map (fun q ↦ q.2.1)) ∧
      IsValidCGWord ((List.zip x (List.zip y z)).map (fun q ↦ q.2.2)) ∧
      finWordEval ((List.zip x (List.zip y z)).map Prod.fst) +
        finWordEval ((List.zip x (List.zip y z)).map (fun q ↦ q.2.1)) =
        finWordEval ((List.zip x (List.zip y z)).map (fun q ↦ q.2.2)) ↔ _
  rw [hx, hy, hz]

/-- Regularity of `cgaddLanguage`, proved by translating `(x, y, z)` padded with three trailing
zeros to Zeckendorf representations via `fibcg` and `zeckAdd` and taking the suffix quotient. -/
theorem isRegular_cgaddLanguage : Language.IsRegular cgaddLanguage := by
  let L1 : Language ((Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2)) :=
    (List.map fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦ (q.2.1, q.1.1)) ⁻¹'
      fibcgLanguage
  let L2 : Language ((Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2)) :=
    (List.map fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦ (q.2.2.1, q.1.2.1)) ⁻¹'
      fibcgLanguage
  let L3 : Language ((Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2)) :=
    (List.map fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦ (q.2.2.2, q.1.2.2)) ⁻¹'
      fibcgLanguage
  let L4 : Language ((Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2)) :=
    (List.map fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦
      (q.2.2.2, q.2.1, q.2.2.1)) ⁻¹' zeckAddLanguage
  have hpad : Language.IsRegular
      { t : List (Fin 3 × Fin 3 × Fin 3) | ∃ wuv : List (Fin 2 × Fin 2 × Fin 2),
        t.length = wuv.length ∧ List.zip t wuv ∈ { q | q ∈ L1 ∧ q ∈ L2 ∧ q ∈ L3 ∧ q ∈ L4 } } :=
    isRegular_exists_snd
      (isRegular_inter (isRegular_comap _ isRegular_fibcgLanguage)
        (isRegular_inter (isRegular_comap _ isRegular_fibcgLanguage)
          (isRegular_inter (isRegular_comap _ isRegular_fibcgLanguage)
            (isRegular_comap _ isRegular_zeckAddLanguage))))
  have hquot := isRegular_preimage_append hpad
    (List.replicate 3 ((0, 0, 0) : Fin 3 × Fin 3 × Fin 3))
  suffices hlang : cgaddLanguage =
      { w : List (Fin 3 × Fin 3 × Fin 3) |
        w ++ List.replicate 3 ((0, 0, 0) : Fin 3 × Fin 3 × Fin 3) ∈
          { t : List (Fin 3 × Fin 3 × Fin 3) | ∃ wuv : List (Fin 2 × Fin 2 × Fin 2),
            t.length = wuv.length ∧
              List.zip t wuv ∈ { q | q ∈ L1 ∧ q ∈ L2 ∧ q ∈ L3 ∧ q ∈ L4 } } } by
    rwa [hlang]
  ext t
  let pad := List.replicate 3 ((0, 0, 0) : Fin 3 × Fin 3 × Fin 3)
  change (IsValidCGWord (t.map Prod.fst) ∧ IsValidCGWord (t.map (fun q ↦ q.2.1)) ∧
      IsValidCGWord (t.map (fun q ↦ q.2.2)) ∧
      finWordEval (t.map Prod.fst) + finWordEval (t.map (fun q ↦ q.2.1)) =
        finWordEval (t.map (fun q ↦ q.2.2))) ↔
    ∃ wuv : List (Fin 2 × Fin 2 × Fin 2), (t ++ pad).length = wuv.length ∧
      ((List.zip (t ++ pad) wuv).map
        fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦ (q.2.1, q.1.1)) ∈
        fibcgLanguage ∧
      ((List.zip (t ++ pad) wuv).map
        fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦ (q.2.2.1, q.1.2.1)) ∈
        fibcgLanguage ∧
      ((List.zip (t ++ pad) wuv).map
        fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦ (q.2.2.2, q.1.2.2)) ∈
        fibcgLanguage ∧
      ((List.zip (t ++ pad) wuv).map
        fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦
          (q.2.2.2, q.2.1, q.2.2.1)) ∈ zeckAddLanguage
  constructor
  · rintro ⟨hx, hy, hz, heval⟩
    let L := t.length
    let x' := t.map Prod.fst ++ List.replicate 3 (0 : Fin 3)
    let y' := t.map (fun q ↦ q.2.1) ++ List.replicate 3 (0 : Fin 3)
    let z' := t.map (fun q ↦ q.2.2) ++ List.replicate 3 (0 : Fin 3)
    let u := zeckendorfWord (finWordEval (t.map Prod.fst)) (L + 3)
    let v := zeckendorfWord (finWordEval (t.map (fun q ↦ q.2.1))) (L + 3)
    let w := zeckendorfWord (finWordEval (t.map (fun q ↦ q.2.2))) (L + 3)
    have hlt_x : finWordEval (t.map Prod.fst) < Nat.fib ((L + 3) + 2) :=
      lt_of_lt_of_le (finWordEval_lt_fib_add_three_of_isValidCGWord hx)
        (Nat.fib_mono (by simp [L]))
    have hlt_y : finWordEval (t.map (fun q ↦ q.2.1)) < Nat.fib ((L + 3) + 2) :=
      lt_of_lt_of_le (finWordEval_lt_fib_add_three_of_isValidCGWord hy)
        (Nat.fib_mono (by simp [L]))
    have hlt_z : finWordEval (t.map (fun q ↦ q.2.2)) < Nat.fib ((L + 3) + 2) :=
      lt_of_lt_of_le (finWordEval_lt_fib_add_three_of_isValidCGWord hz)
        (Nat.fib_mono (by simp [L]))
    refine ⟨List.zip u (List.zip v w), by simp [u, v, w, L, pad], ?_, ?_, ?_, ?_⟩
    · have hmap : (List.zip (t ++ pad) (List.zip u (List.zip v w))).map
          (fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦ (q.2.1, q.1.1)) =
          List.zip u x' := by
        apply List.ext_getElem (by simp [u, v, w, x', L, pad]); intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_zip, x', pad, List.getElem_append,
          List.length_map, List.getElem_replicate]
        split_ifs <;> rfl
      rw [hmap, mem_fibcgLanguage_iff (by simp [u, x', L])]
      exact ⟨isValidZeckWord_zeckendorfWord _ _, (isValidCGWord_append_replicate_zero _ 3).mpr hx,
        (finWordEval_zeckendorfWord_of_lt_fib hlt_x).trans
          (finWordEval_append_replicate_zero _ 3).symm⟩
    · have hmap : (List.zip (t ++ pad) (List.zip u (List.zip v w))).map
          (fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦ (q.2.2.1, q.1.2.1)) =
          List.zip v y' := by
        apply List.ext_getElem (by simp [u, v, w, y', L, pad]); intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_zip, y', pad, List.getElem_append,
          List.length_map, List.getElem_replicate]
        split_ifs <;> rfl
      rw [hmap, mem_fibcgLanguage_iff (by simp [v, y', L])]
      exact ⟨isValidZeckWord_zeckendorfWord _ _, (isValidCGWord_append_replicate_zero _ 3).mpr hy,
        (finWordEval_zeckendorfWord_of_lt_fib hlt_y).trans
          (finWordEval_append_replicate_zero _ 3).symm⟩
    · have hmap : (List.zip (t ++ pad) (List.zip u (List.zip v w))).map
          (fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦ (q.2.2.2, q.1.2.2)) =
          List.zip w z' := by
        apply List.ext_getElem (by simp [u, v, w, z', L, pad]); intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_zip, z', pad, List.getElem_append,
          List.length_map, List.getElem_replicate]
        split_ifs <;> rfl
      rw [hmap, mem_fibcgLanguage_iff (by simp [w, z', L])]
      exact ⟨isValidZeckWord_zeckendorfWord _ _, (isValidCGWord_append_replicate_zero _ 3).mpr hz,
        (finWordEval_zeckendorfWord_of_lt_fib hlt_z).trans
          (finWordEval_append_replicate_zero _ 3).symm⟩
    · have hmap : (List.zip (t ++ pad) (List.zip u (List.zip v w))).map
          (fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦
            (q.2.2.2, q.2.1, q.2.2.1)) =
          List.zip w (List.zip u v) := by
        apply List.ext_getElem (by simp [u, v, w, L, pad]); intro i hi1 hi2; simp [u, v, w]
      rw [hmap, mem_zeckAddLanguage_iff (by simp [u, w]) (by simp [v, w])]
      refine ⟨isValidZeckWord_zeckendorfWord _ _, isValidZeckWord_zeckendorfWord _ _,
        isValidZeckWord_zeckendorfWord _ _, ?_⟩
      rw [finWordEval_zeckendorfWord_of_lt_fib hlt_z, finWordEval_zeckendorfWord_of_lt_fib hlt_x,
        finWordEval_zeckendorfWord_of_lt_fib hlt_y, heval]
  · rintro ⟨wuv, hlen, ⟨_, hx', hevx⟩, ⟨_, hy', hevz_y⟩, ⟨_, hz', hevz⟩, hadd⟩
    rw [zeckAddLanguage_def] at hadd
    obtain ⟨_, _, _, hevadd⟩ := hadd
    have hmx : ((List.zip (t ++ pad) wuv).map
        (fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦ (q.2.1, q.1.1))).map
        Prod.snd = t.map Prod.fst ++ List.replicate 3 0 := by
      apply List.ext_getElem (by simp [← hlen, pad]); intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_zip, pad, List.getElem_append, List.length_map,
        List.getElem_replicate]
      split_ifs <;> rfl
    have hmy : ((List.zip (t ++ pad) wuv).map
        (fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦ (q.2.2.1, q.1.2.1))).map
        Prod.snd = t.map (fun q ↦ q.2.1) ++ List.replicate 3 0 := by
      apply List.ext_getElem (by simp [← hlen, pad]); intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_zip, pad, List.getElem_append, List.length_map,
        List.getElem_replicate]
      split_ifs <;> rfl
    have hmz : ((List.zip (t ++ pad) wuv).map
        (fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦ (q.2.2.2, q.1.2.2))).map
        Prod.snd = t.map (fun q ↦ q.2.2) ++ List.replicate 3 0 := by
      apply List.ext_getElem (by simp [← hlen, pad]); intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_zip, pad, List.getElem_append, List.length_map,
        List.getElem_replicate]
      split_ifs <;> rfl
    rw [hmx, isValidCGWord_append_replicate_zero] at hx'
    rw [hmy, isValidCGWord_append_replicate_zero] at hy'
    rw [hmz, isValidCGWord_append_replicate_zero] at hz'
    rw [hmx, finWordEval_append_replicate_zero] at hevx
    rw [hmy, finWordEval_append_replicate_zero] at hevz_y
    rw [hmz, finWordEval_append_replicate_zero] at hevz
    have hmu : ((List.zip (t ++ pad) wuv).map
        (fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦
          (q.2.2.2, q.2.1, q.2.2.1))).map (fun r ↦ r.2.1) =
        ((List.zip (t ++ pad) wuv).map
          (fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦ (q.2.1, q.1.1))).map
          Prod.fst := by
      apply List.ext_getElem (by simp [← hlen]); intro i hi1 hi2; simp
    have hmv : ((List.zip (t ++ pad) wuv).map
        (fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦
          (q.2.2.2, q.2.1, q.2.2.1))).map (fun r ↦ r.2.2) =
        ((List.zip (t ++ pad) wuv).map
          (fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦ (q.2.2.1, q.1.2.1))).map
          Prod.fst := by
      apply List.ext_getElem (by simp [← hlen]); intro i hi1 hi2; simp
    have hmw : ((List.zip (t ++ pad) wuv).map
        (fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦
          (q.2.2.2, q.2.1, q.2.2.1))).map Prod.fst =
        ((List.zip (t ++ pad) wuv).map
          (fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 2 × Fin 2 × Fin 2) ↦ (q.2.2.2, q.1.2.2))).map
          Prod.fst := by
      apply List.ext_getElem (by simp [← hlen]); intro i hi1 hi2; simp
    rw [hmu, hmv, hmw] at hevadd
    refine ⟨hx', hy', hz', ?_⟩
    omega

/-- Walnut `eval tcg` existence theorem: whenever equal-length valid Chung–Graham words `x` and
`y` both end in two trailing `0`s (`cg0`), there exists a same-length valid Chung–Graham word `z`
with `cgadd(x, y, z)`. -/
theorem exists_mem_cgaddLanguage_of_cg0 {x y : List (Fin 3)} (hxy : x.length = y.length)
    (hx0 : x ∈ cg0RegEx.matches') (hy0 : y ∈ cg0RegEx.matches')
    (hx : IsValidCGWord x) (hy : IsValidCGWord y) :
    ∃ z : List (Fin 3), x.length = z.length ∧ List.zip x (List.zip y z) ∈ cgaddLanguage := by
  obtain ⟨x', rfl⟩ := (mem_cg0RegEx_iff x).mp hx0
  obtain ⟨y', rfl⟩ := (mem_cg0RegEx_iff y).mp hy0
  have hx' : IsValidCGWord x' := by
    simpa [show [0, 0] = List.replicate 2 (0 : Fin 3) by rfl] using
      (isValidCGWord_append_replicate_zero x' 2).mp hx
  have hy' : IsValidCGWord y' := by
    simpa [show [0, 0] = List.replicate 2 (0 : Fin 3) by rfl] using
      (isValidCGWord_append_replicate_zero y' 2).mp hy
  have hlen' : x'.length = y'.length := by simp at hxy; omega
  have hevx : finWordEval (x' ++ [0, 0]) = finWordEval x' := by
    simpa [show [0, 0] = List.replicate 2 (0 : Fin 3) by rfl] using
      finWordEval_append_replicate_zero x' 2
  have hevy : finWordEval (y' ++ [0, 0]) = finWordEval y' := by
    simpa [show [0, 0] = List.replicate 2 (0 : Fin 3) by rfl] using
      finWordEval_append_replicate_zero y' 2
  have hsum_lt : finWordEval x' + finWordEval y' <
      Nat.fib (2 * (((x' ++ [0, 0]).length + 1) / 2) + 2) := by
    have hbx := finWordEval_lt_fib_of_isValidCGWord hx'
    have hby := finWordEval_lt_fib_of_isValidCGWord hy'
    rw [hlen'] at hbx
    set m := (y'.length + 1) / 2
    have hstep : 2 * m + 2 ≤ 2 * (((x' ++ [0, 0]).length + 1) / 2) + 2 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have hfib_sum : Nat.fib (2 * m + 2) + Nat.fib (2 * m + 2) ≤
        Nat.fib (2 * (((x' ++ [0, 0]).length + 1) / 2) + 2) := by
      have hrec : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) :=
        Nat.fib_add_two
      have hle23 : Nat.fib (2 * m + 2) ≤ Nat.fib (2 * m + 3) := Nat.fib_le_fib_succ
      have hle4 : Nat.fib (2 * m + 4) ≤ Nat.fib (2 * (((x' ++ [0, 0]).length + 1) / 2) + 2) :=
        Nat.fib_mono (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      omega
    omega
  let n := finWordEval x' + finWordEval y'
  let len := (x' ++ [0, 0]).length
  refine ⟨cgWord n len, (length_cgWord n len).symm, ?_⟩
  rw [mem_cgaddLanguage_iff hxy (length_cgWord n len).symm]
  exact ⟨hx, hy, isValidCGWord_cgWord n len, by
    rw [hevx, hevy, finWordEval_cgWord_of_lt_fib hsum_lt]⟩

/-- Sharpness witness for single-zero padding (Section 2): padding `x = [2]` and `y = [2]` with a
single trailing `0` gives valid Chung–Graham words `[2, 0]` of length `2` whose sum `4` exceeds
every length-`2` valid Chung–Graham word (`< F_4 = 3`). -/
theorem not_exists_mem_cgaddLanguage_of_single_zero_pad :
    IsValidCGWord ([2, 0] : List (Fin 3)) ∧
      ¬ ∃ z : List (Fin 3), ([2, 0] : List (Fin 3)).length = z.length ∧
        List.zip ([2, 0] : List (Fin 3)) (List.zip ([2, 0] : List (Fin 3)) z) ∈ cgaddLanguage := by
  refine ⟨by decide, ?_⟩
  rintro ⟨z, hlen, hmem⟩
  rw [mem_cgaddLanguage_iff rfl hlen] at hmem
  obtain ⟨_, _, hz, heq⟩ := hmem
  have hlt := finWordEval_lt_fib_of_isValidCGWord hz
  rw [← hlen] at hlt
  have hev20 : finWordEval ([2, 0] : List (Fin 3)) = 2 := by decide
  have hf4 : Nat.fib (2 * ((2 + 1) / 2) + 2) = 3 := by decide
  change finWordEval z < Nat.fib (2 * ((2 + 1) / 2) + 2) at hlt
  omega

/-- Walnut `eval tcg` uniqueness theorem: any two equal-length words `z, w` satisfying
`cgadd(x, y, z)` and `cgadd(x, y, w)` are equal (`cgeq(z, w)`). -/
theorem mem_cgeq_of_mem_cgaddLanguage {w x y z : List (Fin 3)}
    (hxy : x.length = y.length) (hxz : x.length = z.length) (hxw : x.length = w.length)
    (hz : List.zip x (List.zip y z) ∈ cgaddLanguage)
    (hw : List.zip x (List.zip y w) ∈ cgaddLanguage) :
    List.zip z w ∈ cgeqRegEx.matches' := by
  rw [mem_cgaddLanguage_iff hxy hxz] at hz
  rw [mem_cgaddLanguage_iff hxy hxw] at hw
  have hzw : z.length = w.length := hxz.symm.trans hxw
  have heq_zw : z = w := by
    rw [eq_cgWord_of_isValidCGWord hz.2.2.1, eq_cgWord_of_isValidCGWord hw.2.2.1,
      ← hz.2.2.2, ← hw.2.2.2, hzw]
  subst heq_zw
  rw [mem_cgeqRegEx_iff, map_fst_zip_eq rfl, map_snd_zip_eq rfl]

/-- Uniqueness of `z` in `cgaddLanguage` stated as equality `z = w` (valid even with single-zero
padding). -/
theorem unique_mem_cgaddLanguage_of_equal_length {w x y z : List (Fin 3)}
    (hxy : x.length = y.length) (hxz : x.length = z.length) (hxw : x.length = w.length)
    (hz : List.zip x (List.zip y z) ∈ cgaddLanguage)
    (hw : List.zip x (List.zip y w) ∈ cgaddLanguage) :
    z = w := by
  have hceq := mem_cgeq_of_mem_cgaddLanguage hxy hxz hxw hz hw
  rw [mem_cgeqRegEx_iff, map_fst_zip_eq (hxz.symm.trans hxw),
    map_snd_zip_eq (hxz.symm.trans hxw)] at hceq
  exact hceq

/-- Walnut `eval tcg` correctness theorem: whenever `(u, x)`, `(v, y)`, and `(w, z)` are accepted
by `fibcg` on equal-length words, Zeckendorf addition `u + v = w` holds if and only if
Chung–Graham addition `cgadd(x, y, z)` holds. -/
theorem zeckAdd_iff_cgadd_of_fibcg {u v w : List (Fin 2)} {x y z : List (Fin 3)}
    (hux : u.length = x.length) (hvy : v.length = y.length) (hwz : w.length = z.length)
    (hxy : x.length = y.length) (hxz : x.length = z.length)
    (hfx : List.zip u x ∈ fibcgLanguage)
    (hfy : List.zip v y ∈ fibcgLanguage)
    (hfz : List.zip w z ∈ fibcgLanguage) :
    List.zip w (List.zip u v) ∈ zeckAddLanguage ↔
      List.zip x (List.zip y z) ∈ cgaddLanguage := by
  rw [mem_fibcgLanguage_iff hux] at hfx
  rw [mem_fibcgLanguage_iff hvy] at hfy
  rw [mem_fibcgLanguage_iff hwz] at hfz
  have hwu : w.length = u.length := hwz.trans (hxz.symm.trans hux.symm)
  have hwv : w.length = v.length := hwz.trans (hxz.symm.trans (hxy.trans hvy.symm))
  rw [mem_zeckAddLanguage_iff hwu hwv, mem_cgaddLanguage_iff hxy hxz]
  refine ⟨fun ⟨_, _, _, hadd⟩ ↦ ⟨hfx.2.1, hfy.2.1, hfz.2.1, ?_⟩,
    fun ⟨_, _, _, hadd⟩ ↦ ⟨hfz.1, hfx.1, hfy.1, ?_⟩⟩ <;> omega

end Papers.arxiv_2502_18870
