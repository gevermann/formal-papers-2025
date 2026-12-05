module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shreyas Singh, Zhuo Zhang, and AJ Hildebrand, "An Elementary Characterization of the
Gauss--Kuzmin Measure in the Theory of Continued Fractions", arXiv:2511.01992 (v1),
https://arxiv.org/abs/2511.01992v1 (Integers 25 (2025), Paper No. A89, 32 pp.). Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2511_01992.StableStrings

/-!
# Generalized `s`-Stable Strings and Duplicate-Free Symmetry Families

Formalization of duplicate-free (`List.Nodup`) multi-parameter families of continued fraction digit
strings possessing nontrivial Gauss--Kuzmin symmetries for all lengths `n ≥ 4`: (1) duplicate-free
specialization of even-length families `nontrivialSymmetryFamily (2 * m + 2) t` for pairwise
distinct parameters `t_i > 2` with `t_i ≡ 1 (mod 4)`, together with the odd-length duplicate `1`
obstruction and pairwise distinctness after erasing one `1`; (2) generalized `s`-stable strings
`IsGenStableString s a` (`p = (s² + s) q'`), base and inductive closure lemmas, the general
`⌊n / 2⌋`-parameter family `genStableFamily` for all `n ≥ 2`, and the even-length specialization
`genStableEvenFamily`; and (3) the odd-length `(2 s, 2, s, …, aₙ + s)` augmentation
`genAugmentString`, its suffix-reversing nontrivial symmetry, and infinite duplicate-free
`⌊(n - 2) / 2⌋`-parameter families for every `n ≥ 4` under standard Lean axioms.

## Main declarations

`nodup_nontrivialSymmetryFamily_even`, `not_nodup_nontrivialSymmetryFamily_odd`,
`nodup_erase_one_nontrivialSymmetryFamily_odd`, `IsGenStableString`, `isGenStableString_pair`,
`isGenStableString_triple`, `isGenStableString_step`, `genStableFamily`,
`length_genStableFamily`, `isGenStableString_genStableFamily`, `one_le_mem_genStableFamily`,
`injective_genStableFamily`, `exists_genStableString_family`, `genStableEvenFamily`,
`genStableEvenFamily_getElem?`, `genAugmentString`, `hasNontrivialSymmetry_genAugmentString`,
`hasNontrivialSymmetry_genAugmentString_genStableFamily`,
`nodup_genAugmentString_genStableEvenFamily`, `exists_nodup_nontrivialSymmetry_family`.

## Source correspondence

In `cf-uniqueness-final-revised2.tex` (`arXiv:2511.01992v1`):
- `\label{rem:generalized-stable-families}`: `nodup_nontrivialSymmetryFamily_even`,
  `not_nodup_nontrivialSymmetryFamily_odd`, `nodup_erase_one_nontrivialSymmetryFamily_odd`,
  `IsGenStableString`, `isGenStableString_pair`, `isGenStableString_triple`,
  `isGenStableString_step`, `genStableFamily`, `length_genStableFamily`,
  `isGenStableString_genStableFamily`, `one_le_mem_genStableFamily`, `injective_genStableFamily`,
  `exists_genStableString_family`, `genStableEvenFamily`, `genStableEvenFamily_getElem?`,
  `genAugmentString`, `hasNontrivialSymmetry_genAugmentString`,
  `hasNontrivialSymmetry_genAugmentString_genStableFamily`,
  `nodup_genAugmentString_genStableEvenFamily`, `exists_nodup_nontrivialSymmetry_family`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_01992

open Function Set

/-! ### 1. Duplicate-Free Even-Length Symmetry Families -/

section EvenNodup

/-- For even lengths `2 * m + 2` (`1 ≤ m`), if the parameters `t` are pairwise distinct and satisfy
`2 < t i` and `t i % 4 = 1`, then `nontrivialSymmetryFamily (2 * m + 2) t` has pairwise distinct
digits (`List.Nodup`). -/
theorem nodup_nontrivialSymmetryFamily_even {m : ℕ} (hm : 1 ≤ m)
    (t : Fin ((2 * m + 2 - 2) / 2) → ℕ) (ht_gt : ∀ i, 2 < t i) (ht_mod : ∀ i, t i % 4 = 1)
    (ht_inj : Injective t) :
    (nontrivialSymmetryFamily (2 * m + 2) t).Nodup := by
  set L := nontrivialSymmetryFamily (2 * m + 2) t
  have hlen : L.length = 2 * m + 2 := length_nontrivialSymmetryFamily (by omega) t
  have hsf_len : (stableFamily (2 * m) t).length = 2 * m := length_stableFamily (by omega) t
  have hsf_ne : stableFamily (2 * m) t ≠ [] := List.ne_nil_of_length_pos (by omega)
  let idx : (k : ℕ) → k < 2 * m → Fin ((2 * m) / 2) :=
    fun k _ ↦ ⟨if k < m then m - 1 - k else k - m, by split_ifs <;> omega⟩
  have hL_tail : ∀ (k : ℕ) (hk : k < 2 * m), L[k + 2]? =
      some (if k = 2 * m - 1 then 2 * t (idx k hk) + 1 else (k % 2 + 1) * t (idx k hk)) := by
    intro k hk
    rw [show L = nontrivialSymmetryFamily (2 * m + 2) t from rfl,
      nontrivialSymmetryFamily_def, augmentString_def]
    change (2 :: 1 :: incrementLastBy 1 (stableFamily (2 * m) t))[k + 2]? = _
    rw [List.getElem?_cons_succ, List.getElem?_cons_succ,
      getElem?_incrementLastBy 1 hsf_ne (by rw [hsf_len]; exact hk),
      stableFamily_two_mul_getElem? hm t hk, hsf_len]
    simp only [Option.map_some, Option.some.injEq]
    change (if k = 2 * m - 1 then (k % 2 + 1) * t (idx k hk) + 1
      else (k % 2 + 1) * t (idx k hk)) = _
    rcases eq_or_ne k (2 * m - 1) with hlast | hlast
    · have hmod : (2 * m - 1) % 2 + 1 = 2 := by omega
      simp only [hlast, ↓reduceIte, hmod]
    · simp only [hlast, ↓reduceIte]
  have hgt_tail : ∀ (k : ℕ) (hk : k < 2 * m) (v : ℕ), L[k + 2]? = some v → 2 < v := by
    intro k hk v hv
    rw [hL_tail k hk, Option.some.injEq] at hv
    have ht_v := ht_gt (idx k hk)
    subst hv
    split_ifs with hlast
    · omega
    · have hle : t (idx k hk) ≤ (k % 2 + 1) * t (idx k hk) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
  have h0 : L[0]? = some 2 := by simp [L, nontrivialSymmetryFamily_def, augmentString_def]
  have h1 : L[1]? = some 1 := by simp [L, nontrivialSymmetryFamily_def, augmentString_def]
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hopt : L[i]? = L[j]? := by
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]; exact congrArg some hij
  ext; dsimp only
  rcases i with _ | _ | k₁ <;> rcases j with _ | _ | k₂
  · rfl
  · rw [h0, h1, Option.some.injEq] at hopt; omega
  · exact (hgt_tail k₂ (by omega) 2 (hopt.symm.trans h0)).false.elim
  · rw [h1, h0, Option.some.injEq] at hopt; omega
  · rfl
  · have := hgt_tail k₂ (by omega) 1 (hopt.symm.trans h1); omega
  · exact (hgt_tail k₁ (by omega) 2 (hopt.trans h0)).false.elim
  · have := hgt_tail k₁ (by omega) 1 (hopt.trans h1); omega
  · have hk₁ : k₁ < 2 * m := by omega
    have hk₂ : k₂ < 2 * m := by omega
    rw [hL_tail k₁ hk₁, hL_tail k₂ hk₂, Option.some.injEq] at hopt
    have hm₁ := ht_mod (idx k₁ hk₁)
    have hm₂ := ht_mod (idx k₂ hk₂)
    split_ifs at hopt with hlast₁ hlast₂ hlast₂
    · omega
    · exfalso
      rcases Nat.mod_two_eq_zero_or_one k₂ with hp₂ | hp₂ <;> rw [hp₂] at hopt <;> omega
    · exfalso
      rcases Nat.mod_two_eq_zero_or_one k₁ with hp₁ | hp₁ <;> rw [hp₁] at hopt <;> omega
    · have hpar : k₁ % 2 = k₂ % 2 := by
        rcases Nat.mod_two_eq_zero_or_one k₁ with hp₁ | hp₁ <;>
          rcases Nat.mod_two_eq_zero_or_one k₂ with hp₂ | hp₂ <;>
          rw [hp₁, hp₂] at hopt ⊢ <;> omega
      rw [hpar] at hopt
      have ht_eq : t (idx k₁ hk₁) = t (idx k₂ hk₂) :=
        Nat.eq_of_mul_eq_mul_left (by omega) hopt
      have hidx_eq : (idx k₁ hk₁).val = (idx k₂ hk₂).val :=
        Fin.ext_iff.mp (ht_inj ht_eq)
      dsimp [idx] at hidx_eq
      split_ifs at hidx_eq <;> omega

private lemma stableFamily_two_mul_add_five (m : ℕ)
    (t : Fin ((2 * (m + 2) + 1) / 2) → ℕ) :
    stableFamily (2 * (m + 2) + 1) t =
      t ⟨m + 1, by omega⟩ ::
        (stableFamily (2 * (m + 1) + 1) fun i ↦ t ⟨i.val, by omega⟩).reverse ++
          [2 * t ⟨m + 1, by omega⟩] := by
  have h : ∀ k (hk : k = (2 * m + 1) + 4) (s : Fin (k / 2) → ℕ),
      stableFamily k s = s ⟨(2 * (m + 1) + 1) / 2, by omega⟩ ::
        (stableFamily (2 * (m + 1) + 1) fun i ↦ s ⟨i.val, by omega⟩).reverse ++
          [2 * s ⟨(2 * (m + 1) + 1) / 2, by omega⟩] := by
    rintro _ rfl s; exact stableFamily_add_four (2 * m + 1) s
  simpa only [show (2 * (m + 1) + 1) / 2 = m + 1 by omega] using
    h (2 * (m + 2) + 1) (by omega) t

private lemma stableFamily_two_mul_add_one_mid {m : ℕ} (hm : 1 ≤ m)
    (t : Fin ((2 * m + 1) / 2) → ℕ) :
    (stableFamily (2 * m + 1) t)[m]? = some 1 := by
  revert t
  induction m with
  | zero => omega
  | succ m' ih =>
    rcases m' with _ | m''
    · intro t; simp [stableFamily_three]
    · intro t
      have hm₀ : 1 ≤ m'' + 1 := Nat.succ_pos m''
      let t' : Fin ((2 * (m'' + 1) + 1) / 2) → ℕ := fun i ↦ t ⟨i.val, by omega⟩
      have hlen_t' : (stableFamily (2 * (m'' + 1) + 1) t').length = 2 * m'' + 3 :=
        length_stableFamily (by omega) t'
      rw [stableFamily_two_mul_add_five, List.cons_append, List.getElem?_cons_succ,
        List.getElem?_append_left (by rw [List.length_reverse, hlen_t']; omega),
        List.getElem?_reverse (by rw [hlen_t']; omega), hlen_t',
        show 2 * m'' + 3 - 1 - (m'' + 1) = m'' + 1 by omega]
      exact ih hm₀ t'

/-- For odd lengths `2 * m + 3` (`1 ≤ m`), `nontrivialSymmetryFamily (2 * m + 3) t` contains the
digit `1` at least twice (at indices `1` and `m + 2`), so it is never duplicate-free. -/
theorem not_nodup_nontrivialSymmetryFamily_odd {m : ℕ} (hm : 1 ≤ m)
    (t : Fin ((2 * m + 3 - 2) / 2) → ℕ) :
    ¬ (nontrivialSymmetryFamily (2 * m + 3) t).Nodup := by
  intro hnd
  set L := nontrivialSymmetryFamily (2 * m + 3) t
  have hlen : L.length = 2 * m + 3 := length_nontrivialSymmetryFamily (by omega) t
  have hsf_len : (stableFamily (2 * m + 1) t).length = 2 * m + 1 :=
    length_stableFamily (by omega) t
  have hsf_ne : stableFamily (2 * m + 1) t ≠ [] := List.ne_nil_of_length_pos (by omega)
  have h1 : L[1]? = some 1 := by simp [L, nontrivialSymmetryFamily_def, augmentString_def]
  have hm2 : L[m + 2]? = some 1 := by
    rw [show L = nontrivialSymmetryFamily (2 * m + 3) t from rfl,
      nontrivialSymmetryFamily_def, augmentString_def]
    change (2 :: 1 :: incrementLastBy 1 (stableFamily (2 * m + 1) t))[m + 2]? = _
    rw [List.getElem?_cons_succ, List.getElem?_cons_succ,
      getElem?_incrementLastBy 1 hsf_ne (by rw [hsf_len]; omega),
      stableFamily_two_mul_add_one_mid hm t, hsf_len]
    simp [show m ≠ 2 * m by omega]
  have heq : L[1]'(by omega) = L[m + 2]'(by omega) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, h1, hm2]
  have hidx := Fin.ext_iff.mp
    ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨1, by omega⟩) (a₂ := ⟨m + 2, by omega⟩) heq)
  dsimp at hidx
  omega

private lemma stableFamily_two_mul_add_one_getElem?_ne {m : ℕ} (hm : 1 ≤ m)
    (t : Fin ((2 * m + 1) / 2) → ℕ) {k : ℕ} (hk : k < 2 * m + 1) (hkm : k ≠ m) :
    ∃ c eps : ℕ,
      (stableFamily (2 * m + 1) t)[k]? =
        some (c * t ⟨if k < m then m - 1 - k else k - m - 1, by split_ifs <;> omega⟩ + eps) ∧
      (c = 1 ∨ c = 2) ∧ (eps = 0 ∨ (eps = 1 ∧ c = 2)) ∧
      (2 ≤ m → k = 2 * m → eps = 0) ∧
      c = if k < m then k % 2 + 1 else (k - 1) % 2 + 1 := by
  revert t k
  induction m with
  | zero => omega
  | succ m' ih =>
    rcases m' with _ | m''
    · intro t k hk hkm
      interval_cases k
      · exact ⟨1, 0, by simp [stableFamily_three], Or.inl rfl, Or.inl rfl, by omega, by simp⟩
      · exact absurd rfl hkm
      · exact ⟨2, 1, by simp [stableFamily_three], Or.inr rfl, Or.inr ⟨rfl, rfl⟩, by omega, by simp⟩
    · intro t k hk hkm
      have hm₀ : 1 ≤ m'' + 1 := Nat.succ_pos m''
      let t' : Fin ((2 * (m'' + 1) + 1) / 2) → ℕ := fun i ↦ t ⟨i.val, by omega⟩
      have hlen_t' : (stableFamily (2 * (m'' + 1) + 1) t').length = 2 * m'' + 3 :=
        length_stableFamily (by omega) t'
      have hstep := stableFamily_two_mul_add_five m'' t
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · refine ⟨1, 0, ?_, Or.inl rfl, Or.inl rfl, fun _ _ ↦ rfl, by simp⟩
        rw [hstep]
        simp only [List.cons_append, List.getElem?_cons_zero, one_mul,
          add_zero, Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, tsub_zero]
      · rcases eq_or_lt_of_le (show k ≤ 2 * m'' + 4 by omega) with rfl | hk_mid
        · refine ⟨2, 0, ?_, Or.inr rfl, Or.inl rfl, fun _ _ ↦ rfl, by split_ifs <;> omega⟩
          dsimp only [t'] at hlen_t'
          rw [hstep, List.cons_append, List.getElem?_cons_succ,
            List.getElem?_append_right (by rw [List.length_reverse, hlen_t'])]
          simp only [List.length_reverse, hlen_t', Nat.sub_self, List.getElem?_cons_zero,
            add_zero, show ¬ (2 * m'' + 4 < m'' + 2) by omega, ↓reduceIte]
          exact congrArg (some ∘ (2 * t ·)) (Fin.ext (by dsimp; omega))
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
          obtain ⟨c, eps, hrec, hc, heps, _, hc_par⟩ :=
            ih hm₀ t' (k := 2 * m'' + 2 - r) (by omega) (by omega)
          refine ⟨c, eps, ?_, hc, heps, by omega, by rw [hc_par]; split_ifs <;> omega⟩
          rw [hstep, List.cons_append, List.getElem?_cons_succ,
            List.getElem?_append_left (by rw [List.length_reverse, hlen_t']; omega),
            List.getElem?_reverse (by rw [hlen_t']; omega), hlen_t',
            show 2 * m'' + 3 - 1 - r = 2 * m'' + 2 - r by omega, hrec, Option.some.injEq]
          congr 2; apply congrArg t; ext; dsimp [t']; split_ifs <;> omega

/-- For odd lengths `2 * m + 3` (`1 ≤ m`), if `t` is injective with `2 < t i` and `t i % 4 = 1`,
removing one copy of `1` from `nontrivialSymmetryFamily (2 * m + 3) t` yields a duplicate-free
list (`List.Nodup`). -/
theorem nodup_erase_one_nontrivialSymmetryFamily_odd {m : ℕ} (hm : 1 ≤ m)
    (t : Fin ((2 * m + 3 - 2) / 2) → ℕ) (ht_gt : ∀ i, 2 < t i) (ht_mod : ∀ i, t i % 4 = 1)
    (ht_inj : Injective t) :
    ((nontrivialSymmetryFamily (2 * m + 3) t).erase 1).Nodup := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have ht0 := ht_gt 0
    rw [nontrivialSymmetryFamily_def, augmentString_def, stableFamily_three,
      incrementLastBy_cons_cons, incrementLastBy_cons_cons, incrementLastBy_singleton,
      show (2 :: 1 :: [t 0, 1, 2 * t 0 + 1 + 1]).erase 1 = [2, t 0, 1, 2 * t 0 + 1 + 1] from rfl]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_or, not_false_eq_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega
  rw [nontrivialSymmetryFamily_def, augmentString_def]
  revert t
  rw [show 2 * m + 3 - 2 = 2 * m + 1 by omega]
  intro t ht_gt ht_mod ht_inj
  rw [show (2 :: 1 :: incrementLastBy 1 (stableFamily (2 * m + 1) t)).erase 1 =
    2 :: incrementLastBy 1 (stableFamily (2 * m + 1) t) from rfl]
  set M := 2 :: incrementLastBy 1 (stableFamily (2 * m + 1) t)
  have hsf_len : (stableFamily (2 * m + 1) t).length = 2 * m + 1 :=
    length_stableFamily (by omega) t
  have hsf_ne : stableFamily (2 * m + 1) t ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlen : M.length = 2 * m + 2 := by simp [M, hsf_len]
  let idx : (k : ℕ) → k < 2 * m + 1 → Fin ((2 * m + 1) / 2) :=
    fun k _ ↦ ⟨if k < m then m - 1 - k else k - m - 1, by split_ifs <;> omega⟩
  have hM_mid : M[m + 1]? = some 1 := by
    dsimp only [M]
    rw [List.getElem?_cons_succ, getElem?_incrementLastBy 1 hsf_ne (by rw [hsf_len]; omega),
      stableFamily_two_mul_add_one_mid hm t, hsf_len]
    simp only [Option.map_some, Nat.add_sub_cancel, show m ≠ 2 * m by omega, ↓reduceIte]
  have hM_ne : ∀ (k : ℕ) (hk : k < 2 * m + 1) (hkm : k ≠ m),
      ∃ c eps : ℕ, M[k + 1]? = some (c * t (idx k hk) + eps) ∧
        (c = 1 ∨ c = 2) ∧ (eps = 0 ∨ (eps = 1 ∧ c = 2)) ∧
        c = if k < m then k % 2 + 1 else (k - 1) % 2 + 1 := by
    intro k hk hkm
    obtain ⟨c, eps, hsf_k, hc, heps, heps_last, hc_par⟩ :=
      stableFamily_two_mul_add_one_getElem?_ne hm t hk hkm
    dsimp only [M]
    rw [List.getElem?_cons_succ, getElem?_incrementLastBy 1 hsf_ne (by rw [hsf_len]; exact hk),
      hsf_k, hsf_len, Option.map_some]
    rcases eq_or_ne k (2 * m) with rfl | hlast
    · have hc2 : c = 2 := by rw [hc_par]; split_ifs <;> omega
      have heps0 : eps = 0 := heps_last hm2 rfl
      refine ⟨2, 1, ?_, Or.inr rfl, Or.inr ⟨rfl, rfl⟩, hc2.symm.trans hc_par⟩
      simp only [Nat.add_sub_cancel, ↓reduceIte, hc2, heps0, add_zero]; rfl
    · refine ⟨c, eps, ?_, hc, heps, hc_par⟩
      simp only [Nat.add_sub_cancel, hlast, ↓reduceIte]; rfl
  have hgt2 : ∀ (k : ℕ) (hk : k < 2 * m + 1) (hkm : k ≠ m) (v : ℕ), M[k + 1]? = some v → 2 < v := by
    intro k hk hkm v hv
    obtain ⟨c, _, hM, hc, _, _⟩ := hM_ne k hk hkm
    rw [hM, Option.some.injEq] at hv
    have ht := ht_gt (idx k hk)
    rcases hc with rfl | rfl <;> omega
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hopt : M[i]? = M[j]? := by
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]; exact congrArg some hij
  ext; dsimp only
  rcases i with _ | k₁ <;> rcases j with _ | k₂
  · rfl
  · exfalso; rcases eq_or_ne m k₂ with rfl | hkm₂
    · rw [show M[0]? = some 2 from rfl, hM_mid] at hopt; cases hopt
    · have := hgt2 k₂ (by omega) hkm₂.symm 2 hopt.symm; omega
  · exfalso; rcases eq_or_ne m k₁ with rfl | hkm₁
    · rw [hM_mid, show M[0]? = some 2 from rfl] at hopt; cases hopt
    · have := hgt2 k₁ (by omega) hkm₁.symm 2 hopt; omega
  · have hk₁ : k₁ < 2 * m + 1 := by omega
    have hk₂ : k₂ < 2 * m + 1 := by omega
    rcases eq_or_ne m k₁ with rfl | hkm₁ <;> rcases eq_or_ne m k₂ with rfl | hkm₂
    · rfl
    · exfalso; have := hgt2 k₂ hk₂ hkm₂.symm 1 (hopt.symm.trans hM_mid); omega
    · exfalso; have := hgt2 k₁ hk₁ hkm₁.symm 1 (hopt.trans hM_mid); omega
    · obtain ⟨c₁, eps₁, hM1, hc₁, heps₁, hc₁_par⟩ := hM_ne k₁ hk₁ hkm₁.symm
      obtain ⟨c₂, eps₂, hM2, hc₂, heps₂, hc₂_par⟩ := hM_ne k₂ hk₂ hkm₂.symm
      rw [hM1, hM2, Option.some.injEq] at hopt
      have hm₁ := ht_mod (idx k₁ hk₁); have hm₂ := ht_mod (idx k₂ hk₂)
      have hrem := congrArg (· % 4) hopt
      have hc_eq : c₁ = c₂ ∧ eps₁ = eps₂ := by
        rcases hc₁ with rfl | rfl <;> rcases heps₁ with rfl | ⟨rfl, _⟩ <;>
          rcases hc₂ with rfl | rfl <;> rcases heps₂ with rfl | ⟨rfl, _⟩ <;> omega
      rcases hc_eq with ⟨rfl, rfl⟩
      have ht_eq : t (idx k₁ hk₁) = t (idx k₂ hk₂) :=
        Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel hopt)
      have hidx_eq : (idx k₁ hk₁).val = (idx k₂ hk₂).val := Fin.ext_iff.mp (ht_inj ht_eq)
      dsimp [idx] at hidx_eq; rw [hc₁_par] at hc₂_par
      split_ifs at hidx_eq hc₂_par <;> omega

end EvenNodup

/-! ### 2. Generalized `s`-Stable Strings and Duplicate-Free Odd-Length Families -/

section GeneralizedStable

/-- Generalized `s`-stability: a digit string `a : List ℕ` is `s`-stable if
`convergentMatrix a 0 1 = (s ^ 2 + s) * convergentMatrix a 1 0`. -/
def IsGenStableString (s : ℕ) (a : List ℕ) : Prop :=
  convergentMatrix a 0 1 = (s ^ 2 + s) * convergentMatrix a 1 0

theorem isGenStableString_def (s : ℕ) (a : List ℕ) :
    IsGenStableString s a ↔ convergentMatrix a 0 1 = (s ^ 2 + s) * convergentMatrix a 1 0 := by
  rfl

@[simp, grind =]
theorem isGenStableString_iff (s : ℕ) (a : List ℕ) :
    IsGenStableString s a ↔ convergentMatrix a 0 1 = (s ^ 2 + s) * convergentMatrix a 1 0 := by
  rfl

theorem isGenStableString_one_iff (a : List ℕ) : IsGenStableString 1 a ↔ IsStableString a := by
  simp [isGenStableString_iff, isStableString_iff]

/-- Base length-`2` `s`-stable strings `[t, (s ^ 2 + s) * t]`. -/
theorem isGenStableString_pair (s t : ℕ) : IsGenStableString s [t, (s ^ 2 + s) * t] := by
  rw [isGenStableString_iff, convergentMatrix_cons, convergentMatrix_singleton]
  simp only [Matrix.of_apply, cfDigitMatrix_zero_zero, cfDigitMatrix_zero_one,
    cfDigitMatrix_one_zero, cfDigitMatrix_one_one]
  ring

/-- Base length-`3` `s`-stable strings `[t, s ^ 2 + s - 1, (s ^ 2 + s) * t + 1]` (`1 ≤ s`). -/
theorem isGenStableString_triple {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    IsGenStableString s [t, s ^ 2 + s - 1, (s ^ 2 + s) * t + 1] := by
  have hk : 1 ≤ s ^ 2 + s := by nlinarith
  rw [isGenStableString_iff, convergentMatrix_cons, convergentMatrix_cons,
    convergentMatrix_singleton]
  simp only [Matrix.of_apply, cfDigitMatrix_zero_zero, cfDigitMatrix_zero_one,
    cfDigitMatrix_one_zero, cfDigitMatrix_one_one]
  zify [hk]
  ring

/-- Inductive step for `s`-stable strings: if `a` is `s`-stable, then
`t :: a.reverse ++ [(s ^ 2 + s) * t]` is `s`-stable. -/
theorem isGenStableString_step {s : ℕ} {a : List ℕ} (ha : IsGenStableString s a) (t : ℕ) :
    IsGenStableString s (t :: a.reverse ++ [(s ^ 2 + s) * t]) := by
  rw [isGenStableString_iff] at ha ⊢
  rw [show (t :: a.reverse ++ [(s ^ 2 + s) * t] : List ℕ) =
      (t :: a.reverse) ++ [(s ^ 2 + s) * t] from rfl,
    convergentMatrix_concat, convergentMatrix_cons_reverse]
  simp only [Matrix.of_apply, ha]
  ring

/-- Iterative `⌊n / 2⌋`-parameter family of `s`-stable strings of length `n` (`2 ≤ n`), extending
`stableFamily` (`s = 1`) from base cases `[t 0, (s ^ 2 + s) * t 0]` (`n = 2`) and
`[t 0, s ^ 2 + s - 1, (s ^ 2 + s) * t 0 + 1]` (`n = 3`) via
`last :: (genStableFamily s (n + 2) init).reverse ++ [(s ^ 2 + s) * last]`. -/
def genStableFamily (s : ℕ) : (n : ℕ) → (Fin (n / 2) → ℕ) → List ℕ
  | 0, _ => []
  | 1, _ => []
  | 2, t => [t ⟨0, by omega⟩, (s ^ 2 + s) * t ⟨0, by omega⟩]
  | 3, t => [t ⟨0, by omega⟩, s ^ 2 + s - 1, (s ^ 2 + s) * t ⟨0, by omega⟩ + 1]
  | n + 4, t =>
    let last := t ⟨(n + 2) / 2, by omega⟩
    let init : Fin ((n + 2) / 2) → ℕ := fun i ↦ t ⟨i.val, by omega⟩
    last :: (genStableFamily s (n + 2) init).reverse ++ [(s ^ 2 + s) * last]

theorem genStableFamily_two (s : ℕ) (t : Fin 1 → ℕ) :
    genStableFamily s 2 t = [t 0, (s ^ 2 + s) * t 0] := by rfl

theorem genStableFamily_three (s : ℕ) (t : Fin 1 → ℕ) :
    genStableFamily s 3 t = [t 0, s ^ 2 + s - 1, (s ^ 2 + s) * t 0 + 1] := by rfl

theorem genStableFamily_add_four (s n : ℕ) (t : Fin ((n + 4) / 2) → ℕ) :
    genStableFamily s (n + 4) t =
      t ⟨(n + 2) / 2, by omega⟩ ::
        (genStableFamily s (n + 2) fun i ↦ t ⟨i.val, by omega⟩).reverse ++
          [(s ^ 2 + s) * t ⟨(n + 2) / 2, by omega⟩] := by
  rfl

@[simp, grind =]
theorem length_genStableFamily (s : ℕ) {n : ℕ} (hn : 2 ≤ n) (t : Fin (n / 2) → ℕ) :
    (genStableFamily s n t).length = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | m
    · omega
    · omega
    · rfl
    · rfl
    · rw [genStableFamily_add_four]; simp [ih (m + 2) (by omega) (by omega)]

/-- For `1 ≤ s` and `2 ≤ n`, every string `genStableFamily s n t` is `s`-stable. -/
theorem isGenStableString_genStableFamily {s n : ℕ} (hs : 1 ≤ s) (hn : 2 ≤ n)
    (t : Fin (n / 2) → ℕ) :
    IsGenStableString s (genStableFamily s n t) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | m
    · omega
    · omega
    · exact isGenStableString_pair s _
    · exact isGenStableString_triple hs _
    · rw [genStableFamily_add_four]
      exact isGenStableString_step (ih (m + 2) (by omega) (by omega) _) _

/-- Positivity of digits in `genStableFamily s n t` for `1 ≤ s` and `1 ≤ t i`. -/
theorem one_le_mem_genStableFamily {s n : ℕ} (hs : 1 ≤ s) (t : Fin (n / 2) → ℕ)
    (ht : ∀ i, 1 ≤ t i) : ∀ d ∈ genStableFamily s n t, 1 ≤ d := by
  have hk : 2 ≤ s ^ 2 + s := by nlinarith
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | m
    · simp [genStableFamily]
    · simp [genStableFamily]
    · intro d hd; have h0 := ht 0; rw [genStableFamily_two] at hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact h0
      · rw [List.mem_singleton.mp hd]; exact Nat.mul_pos (by omega) h0
    · intro d hd; have h0 := ht 0; rw [genStableFamily_three] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact h0
      · omega
      · exact Nat.le_add_left 1 _
    · intro d hd; rw [genStableFamily_add_four] at hd
      have hl := ht ⟨(m + 2) / 2, by omega⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hl
      · rcases List.mem_append.mp hd with hrev | hend
        · exact ih (m + 2) (by omega) _ (fun i ↦ ht ⟨i.val, by omega⟩) d (List.mem_reverse.mp hrev)
        · rw [List.mem_singleton.mp hend]; exact Nat.mul_pos (by omega) hl

/-- For `2 ≤ n`, the parameter map `t ↦ genStableFamily s n t` is injective. -/
theorem injective_genStableFamily (s : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    Injective (genStableFamily s n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t₁ t₂ heq
    rcases n with _ | _ | _ | _ | m
    · omega
    · omega
    · rw [genStableFamily_two, genStableFamily_two] at heq
      ext i; fin_cases i; exact (List.cons.inj heq).1
    · rw [genStableFamily_three, genStableFamily_three] at heq
      ext i; fin_cases i; exact (List.cons.inj heq).1
    · rw [genStableFamily_add_four, genStableFamily_add_four] at heq
      obtain ⟨hlast, htail⟩ := List.cons.inj heq
      have hrev := List.append_inj_left' htail rfl
      have hinit := ih (m + 2) (by omega) (by omega) (List.reverse_inj.mp hrev)
      ext ⟨k, hk⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ (show k < (m + 2) / 2 + 1 by omega)) with hlt | rfl
      · exact congrFun hinit ⟨k, hlt⟩
      · exact hlast

/-- For every `s ≥ 1` and `n ≥ 2`, there exists an injective infinite `⌊n / 2⌋`-parameter family
of positive `s`-stable strings of length `n`. -/
theorem exists_genStableString_family {s n : ℕ} (hs : 1 ≤ s) (hn : 2 ≤ n) :
    ∃ F : (Fin (n / 2) → ℕ+) → List ℕ,
      Injective F ∧ (range F).Infinite ∧
        ∀ t, (F t).length = n ∧ (∀ d ∈ F t, 1 ≤ d) ∧ IsGenStableString s (F t) := by
  let F : (Fin (n / 2) → ℕ+) → List ℕ := fun t ↦ genStableFamily s n fun i ↦ (t i : ℕ)
  have hinj : Injective F := fun t₁ t₂ h ↦ by
    have hval := injective_genStableFamily s hn h
    ext i; exact PNat.eq (congrFun hval i)
  have : Nonempty (Fin (n / 2)) := ⟨⟨0, by omega⟩⟩
  refine ⟨F, hinj, Set.infinite_range_of_injective hinj, fun t ↦
    ⟨length_genStableFamily s hn _, one_le_mem_genStableFamily hs _ fun i ↦ (t i).pos,
      isGenStableString_genStableFamily hs hn _⟩⟩

/-- Iterative `m`-parameter family of `s`-stable strings of even length `2 * m`. -/
def genStableEvenFamily (s : ℕ) : (m : ℕ) → (Fin m → ℕ) → List ℕ
  | 0, _ => []
  | 1, t => [t 0, (s ^ 2 + s) * t 0]
  | m + 2, t =>
    let last := t (Fin.last (m + 1))
    last :: (genStableEvenFamily s (m + 1) (t ∘ Fin.castSucc)).reverse ++ [(s ^ 2 + s) * last]

theorem genStableEvenFamily_one (s : ℕ) (t : Fin 1 → ℕ) :
    genStableEvenFamily s 1 t = [t 0, (s ^ 2 + s) * t 0] := by rfl

theorem genStableEvenFamily_add_two (s m : ℕ) (t : Fin (m + 2) → ℕ) :
    genStableEvenFamily s (m + 2) t =
      t (Fin.last (m + 1)) ::
        (genStableEvenFamily s (m + 1) (t ∘ Fin.castSucc)).reverse ++
          [(s ^ 2 + s) * t (Fin.last (m + 1))] := by
  rfl

@[simp, grind =]
theorem length_genStableEvenFamily (s m : ℕ) (t : Fin m → ℕ) :
    (genStableEvenFamily s m t).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    cases m' with
    | zero => rfl
    | succ m'' => rw [genStableEvenFamily_add_two]; simp [ih]; omega

/-- Every string in `genStableEvenFamily s m t` is `s`-stable. -/
theorem isGenStableString_genStableEvenFamily (s m : ℕ) (t : Fin m → ℕ) :
    IsGenStableString s (genStableEvenFamily s m t) := by
  induction m with
  | zero => simp [genStableEvenFamily, convergentMatrix_nil]
  | succ m' ih =>
    cases m' with
    | zero => exact isGenStableString_pair s (t 0)
    | succ m'' => rw [genStableEvenFamily_add_two]; exact isGenStableString_step (ih _) _

/-- Positivity of digits in `genStableEvenFamily s m t` for `1 ≤ s` and `1 ≤ t i`. -/
theorem one_le_mem_genStableEvenFamily {s m : ℕ} (hs : 1 ≤ s) (t : Fin m → ℕ)
    (ht : ∀ i, 1 ≤ t i) : ∀ d ∈ genStableEvenFamily s m t, 1 ≤ d := by
  have hk : 1 ≤ s ^ 2 + s := by nlinarith
  induction m with
  | zero => simp [genStableEvenFamily]
  | succ m' ih =>
    cases m' with
    | zero =>
      intro d hd; have h0 := ht 0; rw [genStableEvenFamily_one] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact h0
      · exact Nat.mul_pos hk h0
    | succ m'' =>
      intro d hd; rw [genStableEvenFamily_add_two] at hd
      have hl := ht (Fin.last (m'' + 1))
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hl
      · rcases List.mem_append.mp hd with hrev | hend
        · exact ih (t ∘ Fin.castSucc) (fun i ↦ ht i.castSucc) d (List.mem_reverse.mp hrev)
        · rw [List.mem_singleton.mp hend]; exact Nat.mul_pos hk hl

/-- Injectivity of `t ↦ genStableEvenFamily s m t`. -/
theorem injective_genStableEvenFamily (s m : ℕ) : Injective (genStableEvenFamily s m) := by
  induction m with
  | zero => intro t₁ t₂ _; ext i; exact Fin.elim0 i
  | succ m' ih =>
    intro t₁ t₂ heq
    cases m' with
    | zero =>
      rw [genStableEvenFamily_one, genStableEvenFamily_one] at heq
      ext i; fin_cases i; exact (List.cons.inj heq).1
    | succ m'' =>
      rw [genStableEvenFamily_add_two, genStableEvenFamily_add_two] at heq
      obtain ⟨hlast, htail⟩ := List.cons.inj heq
      have hinit := ih (List.reverse_inj.mp (List.append_inj_left' htail rfl))
      ext i; cases i using Fin.lastCases with
      | last => exact hlast
      | cast j => exact congrFun hinit j

/-- Explicit indexed-element formula for `genStableEvenFamily s m t` (`1 ≤ m`, `k < 2 * m`). -/
theorem genStableEvenFamily_getElem? (s : ℕ) {m : ℕ} (hm : 1 ≤ m) (t : Fin m → ℕ)
    {k : ℕ} (hk : k < 2 * m) :
    (genStableEvenFamily s m t)[k]? =
      some ((if k % 2 = 0 then 1 else s ^ 2 + s) *
        t ⟨if k < m then m - 1 - k else k - m, by split_ifs <;> omega⟩) := by
  revert t k
  induction m with
  | zero => omega
  | succ m' ih =>
    cases m' with
    | zero =>
      intro t k hk
      interval_cases k <;> simp [genStableEvenFamily_one]
    | succ m'' =>
      intro t k hk
      have hm₀ : 1 ≤ m'' + 1 := Nat.succ_pos m''
      have hlen_sub : (genStableEvenFamily s (m'' + 1) (t ∘ Fin.castSucc)).length = 2 * m'' + 2 :=
        length_genStableEvenFamily s (m'' + 1) _
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · rw [genStableEvenFamily_add_two]
        simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq, Nat.zero_mod,
          ↓reduceIte, one_mul, Nat.zero_lt_succ, Nat.add_sub_cancel, tsub_zero]
        exact congrArg t (Fin.ext (by simp))
      · have hk' : k ≤ 2 * m'' + 3 := by omega
        rcases eq_or_lt_of_le hk' with rfl | hk_mid
        · rw [genStableEvenFamily_add_two, List.cons_append, List.getElem?_cons_succ,
            List.getElem?_append_right (by rw [List.length_reverse, hlen_sub])]
          simp only [List.length_reverse, hlen_sub, tsub_self, List.getElem?_cons_zero,
            Option.some.injEq]
          have hmod : (2 * m'' + 3) % 2 ≠ 0 := by omega
          have hcond : ¬ (2 * m'' + 3 < m'' + 2) := by omega
          simp only [hmod, hcond, ↓reduceIte]
          exact congrArg ((s ^ 2 + s) * t ·) (Fin.ext (by dsimp; omega))
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
          have hr : r < 2 * m'' + 2 := by omega
          rw [genStableEvenFamily_add_two, List.cons_append, List.getElem?_cons_succ,
            List.getElem?_append_left (by rw [List.length_reverse, hlen_sub]; exact hr),
            List.getElem?_reverse (by rw [hlen_sub]; exact hr), hlen_sub,
            show 2 * m'' + 2 - 1 - r = 2 * m'' + 1 - r by omega,
            ih hm₀ (t ∘ Fin.castSucc) (by omega), Option.some.injEq]
          have hpar : ((2 * m'' + 1 - r) % 2 = 0) ↔ ((r + 1) % 2 = 0) := by omega
          simp only [hpar]
          congr 1; apply congrArg t; ext; simp only [Fin.val_castSucc]; split_ifs <;> omega

/-- Odd-length generalized augmentation `(2 * s, 2, s, a₁, …, a_{n-1}, aₙ + s)` converting a
nonempty `s`-stable string of length `n` into a string of length `n + 3` with a nontrivial
symmetry. -/
def genAugmentString (s : ℕ) (a : List ℕ) : List ℕ :=
  2 * s :: 2 :: s :: incrementLastBy s a

theorem genAugmentString_def (s : ℕ) (a : List ℕ) :
    genAugmentString s a = 2 * s :: 2 :: s :: incrementLastBy s a := by
  rfl

@[simp, grind =]
theorem length_genAugmentString (s : ℕ) (a : List ℕ) :
    (genAugmentString s a).length = a.length + 3 := by
  simp [genAugmentString_def]

/-- Positivity of digits in `genAugmentString s a` for `1 ≤ s` and `∀ d ∈ a, 1 ≤ d`. -/
theorem one_le_mem_genAugmentString {s : ℕ} (hs : 1 ≤ s) {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    ∀ d ∈ genAugmentString s a, 1 ≤ d := by
  intro d hd
  simp only [genAugmentString_def, List.mem_cons] at hd
  rcases hd with rfl | rfl | rfl | hd
  · omega
  · omega
  · exact hs
  · exact one_le_mem_incrementLastBy ha d hd

/-- Injectivity of `genAugmentString s`. -/
theorem injective_genAugmentString (s : ℕ) : Injective (genAugmentString s) := fun _ _ h ↦
  injective_incrementLastBy s (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).2

/-- Every nonempty `s`-stable string `a` (`1 ≤ s`) of positive integers yields a string
`genAugmentString s a` whose suffix-reversing permutation
`2 * s :: 2 :: (s :: incrementLastBy s a).reverse` is a nontrivial symmetry. -/
theorem hasNontrivialSymmetry_genAugmentString {s : ℕ} (hs : 1 ≤ s) {a : List ℕ} (ha_ne : a ≠ [])
    (ha : ∀ d ∈ a, 1 ≤ d) (hstab : IsGenStableString s a) :
    HasNontrivialSymmetry (genAugmentString s a) := by
  rw [hasNontrivialSymmetry_iff_exists_perm]
  let b := 2 * s :: 2 :: (s :: incrementLastBy s a).reverse
  have hperm : b.Perm (genAugmentString s a) :=
    List.Perm.cons (2 * s) (List.Perm.cons 2 (List.reverse_perm _))
  have hne_self : b ≠ genAugmentString s a := by
    induction a using List.reverseRecOn with
    | nil => exact absurd rfl ha_ne
    | append_singleton init last _ =>
      have hlast : 1 ≤ last := ha last (by simp)
      dsimp only [b]; rw [genAugmentString_def, incrementLastBy_concat]
      intro heq
      have h2 := (List.cons.inj (List.cons.inj heq).2).2
      rw [List.reverse_cons, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.cons_append] at h2
      have hhead := (List.cons.inj h2).1; omega
  have hne_rev : b ≠ (genAugmentString s a).reverse := by
    dsimp only [b]; rw [genAugmentString_def]
    intro heq
    have hcat : (2 * s :: 2 :: (incrementLastBy s a).reverse) ++ [s] =
        (2 :: s :: incrementLastBy s a).reverse ++ [2 * s] := by
      simpa only [List.reverse_cons, List.cons_append] using heq
    have hs_eq : s = 2 * s := List.singleton_injective (List.append_inj_right' hcat rfl); omega
  have hchi : charNumber b = charNumber (genAugmentString s a) := by
    rw [isGenStableString_iff] at hstab
    dsimp only [b]
    rw [genAugmentString_def, charNumber_def, charNumber_def,
      convergentMatrix_cons (2 * s) (2 :: (s :: incrementLastBy s a).reverse),
      convergentMatrix_cons_reverse 2 (s :: incrementLastBy s a),
      convergentMatrix_cons (2 * s) (2 :: s :: incrementLastBy s a),
      convergentMatrix_cons 2 (s :: incrementLastBy s a),
      convergentMatrix_cons s (incrementLastBy s a),
      convergentMatrix_incrementLastBy_eq_of s ha_ne]
    simp only [Matrix.of_apply]
    rw [hstab]
    ring
  have haug_pos := one_le_mem_genAugmentString hs ha
  exact ⟨b, hperm, hne_self, hne_rev,
    (gaussKuzminProb_eq_iff_charNumber_eq_of_perm haug_pos hperm).mpr hchi⟩

/-- For every `1 ≤ s`, `2 ≤ n`, and positive parameters `1 ≤ t i`, `genAugmentString s` maps
`genStableFamily s n t` to a string of length `n + 3` possessing a nontrivial symmetry. -/
theorem hasNontrivialSymmetry_genAugmentString_genStableFamily {s n : ℕ} (hs : 1 ≤ s) (hn : 2 ≤ n)
    (t : Fin (n / 2) → ℕ) (ht : ∀ i, 1 ≤ t i) :
    (genAugmentString s (genStableFamily s n t)).length = n + 3 ∧
      HasNontrivialSymmetry (genAugmentString s (genStableFamily s n t)) := by
  have hlen : (genStableFamily s n t).length = n := length_genStableFamily s hn t
  have hne : genStableFamily s n t ≠ [] := List.ne_nil_of_length_pos (by omega)
  exact ⟨by rw [length_genAugmentString, hlen],
    hasNontrivialSymmetry_genAugmentString hs hne
      (one_le_mem_genStableFamily hs t ht) (isGenStableString_genStableFamily hs hn t)⟩

/-- For `3 ≤ s`, `1 ≤ m`, and pairwise distinct positive parameters `t i` satisfying
`t i % (2 * (s ^ 2 + s)) = 1`, the odd-length string
`genAugmentString s (genStableEvenFamily s m t)` of length `2 * m + 3` has pairwise distinct digits
(`List.Nodup`). -/
theorem nodup_genAugmentString_genStableEvenFamily {s m : ℕ} (hs : 3 ≤ s) (hm : 1 ≤ m)
    (t : Fin m → ℕ) (ht_pos : ∀ i, 1 ≤ t i) (ht_mod : ∀ i, t i % (2 * (s ^ 2 + s)) = 1)
    (ht_inj : Injective t) :
    (genAugmentString s (genStableEvenFamily s m t)).Nodup := by
  set K := s ^ 2 + s
  have hK : 12 ≤ K := by dsimp [K]; nlinarith
  have hs_lt_K : 2 * s < K := by dsimp [K]; nlinarith
  have hs_K_lt : K + s < 2 * K := by dsimp [K]; nlinarith
  set L := genAugmentString s (genStableEvenFamily s m t)
  have hlen : L.length = 2 * m + 3 := by
    dsimp [L]; rw [length_genAugmentString, length_genStableEvenFamily]
  have hsf_len : (genStableEvenFamily s m t).length = 2 * m := length_genStableEvenFamily s m t
  have hsf_ne : genStableEvenFamily s m t ≠ [] := List.ne_nil_of_length_pos (by omega)
  let idx : (k : ℕ) → k < 2 * m → Fin m :=
    fun k _ ↦ ⟨if k < m then m - 1 - k else k - m, by split_ifs <;> omega⟩
  have hL_tail : ∀ (k : ℕ) (hk : k < 2 * m), L[k + 3]? =
      some (if k = 2 * m - 1 then K * t (idx k hk) + s
        else (if k % 2 = 0 then 1 else K) * t (idx k hk)) := by
    intro k hk
    dsimp only [L]
    rw [genAugmentString_def, List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_succ, getElem?_incrementLastBy s hsf_ne (hsf_len ▸ hk),
      genStableEvenFamily_getElem? s hm t hk, hsf_len]
    simp only [Option.map_some, Option.some.injEq]
    change (if k = 2 * m - 1 then (if k % 2 = 0 then 1 else K) * t (idx k hk) + s
      else (if k % 2 = 0 then 1 else K) * t (idx k hk)) = _
    rcases eq_or_ne k (2 * m - 1) with hlast | hlast
    · have hodd : (2 * m - 1) % 2 ≠ 0 := by omega
      simp only [hlast, hodd, ↓reduceIte]
    · simp only [hlast, ↓reduceIte]
  have hmod_K : ∀ u : Fin m, (K * t u) % (2 * K) = K := fun u ↦ by
    have hdiv := Nat.div_add_mod (t u) (2 * K)
    rw [ht_mod u] at hdiv
    have hrew : K * t u = K + (2 * K) * (K * (t u / (2 * K))) := by linear_combination K * hdiv.symm
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hmod_Ks : ∀ u : Fin m, (K * t u + s) % (2 * K) = K + s := fun u ↦ by
    rw [Nat.add_mod, hmod_K u, Nat.mod_eq_of_lt (a := s) (by omega), Nat.mod_eq_of_lt (by omega)]
  have hne_pref : ∀ (k : ℕ) (hk : k < 2 * m) (v : ℕ), L[k + 3]? = some v →
      v ≠ 2 * s ∧ v ≠ 2 ∧ v ≠ s := by
    intro k hk v hv
    rw [hL_tail k hk, Option.some.injEq] at hv
    have hu_pos := ht_pos (idx k hk); have hu_mod := ht_mod (idx k hk)
    subst hv
    split_ifs with hlast hpar
    · have hge : K ≤ K * t (idx k hk) := Nat.le_mul_of_pos_right K hu_pos; omega
    · simp only [one_mul]
      rcases eq_or_lt_of_le hu_pos with heq | hgt1
      · omega
      · have hmod_lt := Nat.mod_eq_of_lt (a := t (idx k hk)) (b := 2 * K); omega
    · have hge : K ≤ K * t (idx k hk) := Nat.le_mul_of_pos_right K hu_pos; omega
  have h0 : L[0]? = some (2 * s) := by simp [L, genAugmentString_def]
  have h1 : L[1]? = some 2 := by simp [L, genAugmentString_def]
  have h2 : L[2]? = some s := by simp [L, genAugmentString_def]
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hopt : L[i]? = L[j]? := by
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]; exact congrArg some hij
  ext; dsimp only
  rcases i with _ | _ | _ | k₁ <;> rcases j with _ | _ | _ | k₂
  · rfl
  · rw [h0, h1, Option.some.injEq] at hopt; omega
  · rw [h0, h2, Option.some.injEq] at hopt; omega
  · exact absurd rfl (hne_pref k₂ (by omega) (2 * s) (hopt.symm.trans h0)).1
  · rw [h1, h0, Option.some.injEq] at hopt; omega
  · rfl
  · rw [h1, h2, Option.some.injEq] at hopt; omega
  · exact absurd rfl (hne_pref k₂ (by omega) 2 (hopt.symm.trans h1)).2.1
  · rw [h2, h0, Option.some.injEq] at hopt; omega
  · rw [h2, h1, Option.some.injEq] at hopt; omega
  · rfl
  · exact absurd rfl (hne_pref k₂ (by omega) s (hopt.symm.trans h2)).2.2
  · exact absurd rfl (hne_pref k₁ (by omega) (2 * s) (hopt.trans h0)).1
  · exact absurd rfl (hne_pref k₁ (by omega) 2 (hopt.trans h1)).2.1
  · exact absurd rfl (hne_pref k₁ (by omega) s (hopt.trans h2)).2.2
  · have hk₁ : k₁ < 2 * m := by omega
    have hk₂ : k₂ < 2 * m := by omega
    rw [hL_tail k₁ hk₁, hL_tail k₂ hk₂, Option.some.injEq] at hopt
    have hm₁_1 := ht_mod (idx k₁ hk₁); have hm₂_1 := ht_mod (idx k₂ hk₂)
    have hm₁_K := hmod_K (idx k₁ hk₁); have hm₂_K := hmod_K (idx k₂ hk₂)
    have hm₁_Ks := hmod_Ks (idx k₁ hk₁); have hm₂_Ks := hmod_Ks (idx k₂ hk₂)
    have hrem := congrArg (· % (2 * K)) hopt
    split_ifs at hopt hrem with hl₁ hl₂ hp₂ hl₂ hp₁ hp₂ hp₁
    · omega
    · simp only [one_mul] at hrem; rw [hm₁_Ks, hm₂_1] at hrem; omega
    · rw [hm₁_Ks, hm₂_K] at hrem; omega
    · simp only [one_mul] at hrem; rw [hm₁_1, hm₂_Ks] at hrem; omega
    · simp only [one_mul] at hopt
      have hidx_eq : (idx k₁ hk₁).val = (idx k₂ hk₂).val := Fin.ext_iff.mp (ht_inj hopt)
      dsimp [idx] at hidx_eq; split_ifs at hidx_eq <;> omega
    · simp only [one_mul] at hrem; rw [hm₁_1, hm₂_K] at hrem; omega
    · rw [hm₁_K, hm₂_Ks] at hrem; omega
    · simp only [one_mul] at hrem; rw [hm₁_K, hm₂_1] at hrem; omega
    · have ht_eq : t (idx k₁ hk₁) = t (idx k₂ hk₂) :=
        Nat.eq_of_mul_eq_mul_left (by omega) hopt
      have hidx_eq : (idx k₁ hk₁).val = (idx k₂ hk₂).val := Fin.ext_iff.mp (ht_inj ht_eq)
      dsimp [idx] at hidx_eq; split_ifs at hidx_eq <;> omega

private lemma infinite_strictMono_pnat {k : ℕ} (hk : 1 ≤ k) :
    Infinite {u : Fin k → ℕ+ // StrictMono u} := by
  refine Infinite.of_injective
    (fun r : ℕ ↦ (⟨fun i : Fin k ↦ ⟨r + i.val + 1, by omega⟩, fun i j hij ↦ by
      change r + i.val + 1 < r + j.val + 1; omega⟩ : {u : Fin k → ℕ+ // StrictMono u}))
    fun r₁ r₂ hr ↦ ?_
  have h0 := congrFun (Subtype.ext_iff.mp hr) ⟨0, by omega⟩
  have hv := congrArg PNat.val h0
  dsimp at hv
  omega

/-- For every `n ≥ 4` (both even and odd), there exists an infinite family of positive-integer
strings of length `n` with pairwise distinct digits (`List.Nodup`) possessing nontrivial
symmetries, parametrized injectively by strictly increasing `⌊(n - 2) / 2⌋`-tuples of positive
integers. -/
theorem exists_nodup_nontrivialSymmetry_family {n : ℕ} (hn : 4 ≤ n) :
    ∃ F : {u : Fin ((n - 2) / 2) → ℕ+ // StrictMono u} → List ℕ,
      Injective F ∧ (range F).Infinite ∧
        ∀ u, (F u).length = n ∧ (F u).Nodup ∧ (∀ d ∈ F u, 1 ≤ d) ∧ HasNontrivialSymmetry (F u) := by
  rcases Nat.even_or_odd n with ⟨m', rfl⟩ | ⟨m', rfl⟩
  · have hm : 1 ≤ m' - 1 := by omega
    have hn_eq : m' + m' = 2 * (m' - 1) + 2 := by omega
    rw [hn_eq]
    have : Infinite {u : Fin ((2 * (m' - 1) + 2 - 2) / 2) → ℕ+ // StrictMono u} :=
      infinite_strictMono_pnat (by omega)
    let F : {u : Fin ((2 * (m' - 1) + 2 - 2) / 2) → ℕ+ // StrictMono u} → List ℕ :=
      fun u ↦ nontrivialSymmetryFamily (2 * (m' - 1) + 2) fun i ↦ 4 * (u.1 i : ℕ) + 1
    have hinj : Injective F := fun u₁ u₂ h ↦ by
      have hval := injective_nontrivialSymmetryFamily (by omega) h
      ext i
      have hi : 4 * (u₁.1 i : ℕ) + 1 = 4 * (u₂.1 i : ℕ) + 1 := congrFun hval i
      exact PNat.eq (by omega)
    refine ⟨F, hinj, Set.infinite_range_of_injective hinj, fun u ↦ ?_⟩
    refine ⟨length_nontrivialSymmetryFamily (by omega) _, ?_,
      one_le_mem_nontrivialSymmetryFamily _ (fun _ ↦ by omega),
      hasNontrivialSymmetry_nontrivialSymmetryFamily (by omega) _ (fun _ ↦ by omega)⟩
    refine nodup_nontrivialSymmetryFamily_even hm _ (fun i ↦ ?_) (fun i ↦ by omega) fun i j hij ↦ ?_
    · have := (u.1 i).pos; omega
    · have hij' : 4 * (u.1 i : ℕ) + 1 = 4 * (u.1 j : ℕ) + 1 := hij
      exact u.2.injective (PNat.eq (by omega))
  · have hm : 1 ≤ m' - 1 := by omega
    have hn_eq : 2 * m' + 1 = 2 * (m' - 1) + 3 := by omega
    rw [hn_eq]
    have : Infinite {u : Fin ((2 * (m' - 1) + 3 - 2) / 2) → ℕ+ // StrictMono u} :=
      infinite_strictMono_pnat (by omega)
    let F : {u : Fin ((2 * (m' - 1) + 3 - 2) / 2) → ℕ+ // StrictMono u} → List ℕ :=
      fun u ↦ genAugmentString 3 (genStableEvenFamily 3 (m' - 1)
        fun i ↦ 24 * (u.1 ⟨i.val, by omega⟩ : ℕ) + 1)
    have hinj : Injective F := fun u₁ u₂ h ↦ by
      have hval := injective_genStableEvenFamily 3 (m' - 1) (injective_genAugmentString 3 h)
      ext ⟨i, hi⟩
      have hi_eq : 24 * (u₁.1 ⟨i, by omega⟩ : ℕ) + 1 = 24 * (u₂.1 ⟨i, by omega⟩ : ℕ) + 1 :=
        congrFun hval ⟨i, by omega⟩
      exact PNat.eq (by omega)
    refine ⟨F, hinj, Set.infinite_range_of_injective hinj, fun u ↦ ?_⟩
    have hsf_ne : genStableEvenFamily 3 (m' - 1)
        (fun i : Fin (m' - 1) ↦ 24 * (u.1 ⟨i.val, by omega⟩ : ℕ) + 1) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [length_genStableEvenFamily]; omega)
    have hsf_pos := one_le_mem_genStableEvenFamily (s := 3) (by omega)
      (fun i : Fin (m' - 1) ↦ 24 * (u.1 ⟨i.val, by omega⟩ : ℕ) + 1) (fun _ ↦ by omega)
    refine ⟨by dsimp [F]; rw [length_genAugmentString, length_genStableEvenFamily],
      nodup_genAugmentString_genStableEvenFamily (by omega) hm _ (fun _ ↦ by omega)
        (fun _ ↦ by omega) (fun i j hij ↦ ?_),
      one_le_mem_genAugmentString (by omega) hsf_pos,
      hasNontrivialSymmetry_genAugmentString (by omega) hsf_ne hsf_pos
        (isGenStableString_genStableEvenFamily 3 (m' - 1) _)⟩
    have hij' : 24 * (u.1 ⟨i.val, by omega⟩ : ℕ) + 1 = 24 * (u.1 ⟨j.val, by omega⟩ : ℕ) + 1 := hij
    have hu_eq : u.1 ⟨i.val, by omega⟩ = u.1 ⟨j.val, by omega⟩ := PNat.eq (by omega)
    have hfin := u.2.injective hu_eq
    exact Fin.ext (Fin.mk.inj hfin)

end GeneralizedStable

end Papers.arxiv_2511_01992
