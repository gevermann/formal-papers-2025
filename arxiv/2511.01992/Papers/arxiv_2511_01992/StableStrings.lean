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

public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2511_01992.NontrivialSymmetries

/-!
# Stable Strings, Iterative Stable Families, and Nontrivial Symmetry Constructions

Formalization of stable strings and infinite multi-parameter families of strings of length `n ≥ 4`
with nontrivial Gauss--Kuzmin symmetries: (1) stable strings `IsStableString` (`p = 2 q'`), base
and inductive closure lemmas, the iterative `⌊n / 2⌋`-parameter family `stableFamily`, and its
closed-form even-length entry formula; and (2) the `(2, 1, …, aₙ + 1)` augmentation `augmentString`,
its explicit tail-reversing symmetry `tailReversePerm`, and the `⌊(n - 2) / 2⌋`-parameter
nontrivial-symmetry family `nontrivialSymmetryFamily` under standard Lean axioms.

## Main declarations

`IsStableString`, `isStableString_pair`, `isStableString_triple`, `isStableString_step`,
`stableFamily`, `stableFamily_four`, `stableFamily_five`, `stableFamily_six`, `stableFamily_seven`,
`exists_stableString_family`, `stableFamily_two_mul_getElem`, `incrementLastBy`,
`augmentString`, `tailReversePerm`, `hasNontrivialSymmetry_augmentString`,
`nontrivialSymmetryFamily`, `nontrivialSymmetryFamily_four`, `nontrivialSymmetryFamily_five`,
`nontrivialSymmetryFamily_six`, `nontrivialSymmetryFamily_seven`,
`exists_nontrivialSymmetry_family`.

## Source correspondence

In `cf-uniqueness-final-revised2.tex` (`arXiv:2511.01992v1`):
- `\label{def:stable-string}`, `\label{eq:def-stable}`: `IsStableString`.
- `\label{lem:stable-families}`,
  `\label{table:stable-families}`: `isStableString_pair`, `isStableString_triple`,
  `isStableString_step`, `stableFamily`, `stableFamily_two`, `stableFamily_three`,
  `stableFamily_four`, `stableFamily_five`, `stableFamily_six`, `stableFamily_seven`,
  `exists_stableString_family`, `stableFamily_two_mul_getElem`.
- `\label{eq:def-bfap}`, `\label{table:families-with-nontrivial-symmetries}`:
  `incrementLastBy`, `augmentString`, `tailReversePerm`, `hasNontrivialSymmetry_augmentString`,
  `nontrivialSymmetryFamily_four`, `nontrivialSymmetryFamily_five`,
  `nontrivialSymmetryFamily_six`, `nontrivialSymmetryFamily_seven`.
- `\label{thm:nontrivial-symmetries}`(ii): `nontrivialSymmetryFamily`,
  `exists_nontrivialSymmetry_family`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_01992

open Function Set

/-! ### 1. Stable Strings and Iterative Stable Families -/

section StableStrings

/-- A finite digit string `a : List ℕ` is stable if `p = 2 q'`, i.e.,
`convergentMatrix a 0 1 = 2 * convergentMatrix a 1 0`. -/
def IsStableString (a : List ℕ) : Prop :=
  convergentMatrix a 0 1 = 2 * convergentMatrix a 1 0

theorem isStableString_def (a : List ℕ) :
    IsStableString a ↔ convergentMatrix a 0 1 = 2 * convergentMatrix a 1 0 := by
  rfl

@[simp, grind =]
theorem isStableString_iff (a : List ℕ) :
    IsStableString a ↔ convergentMatrix a 0 1 = 2 * convergentMatrix a 1 0 := by
  rfl

/-- No single-digit string `[d]` is stable. -/
theorem not_isStableString_singleton (d : ℕ) : ¬ IsStableString [d] := by
  simp [isStableString_iff, convergentMatrix_singleton]

/-- Every nonempty stable string has length at least `2`. -/
theorem two_le_length_of_isStableString {a : List ℕ} (ha_ne : a ≠ []) (hs : IsStableString a) :
    2 ≤ a.length := by
  rcases a with _ | ⟨d, _ | ⟨e, rest⟩⟩
  · exact absurd rfl ha_ne
  · exact absurd hs (not_isStableString_singleton d)
  · simp

/-- Base family of length-`2` stable strings `[t, 2 * t]`. -/
theorem isStableString_pair (t : ℕ) : IsStableString [t, 2 * t] := by
  rw [isStableString_iff, convergentMatrix_cons, convergentMatrix_singleton]
  simp only [Matrix.of_apply, cfDigitMatrix_zero_zero, cfDigitMatrix_zero_one,
    cfDigitMatrix_one_zero, cfDigitMatrix_one_one]
  ring

/-- Base family of length-`3` stable strings `[t, 1, 2 * t + 1]`. -/
theorem isStableString_triple (t : ℕ) : IsStableString [t, 1, 2 * t + 1] := by
  rw [isStableString_iff, convergentMatrix_cons, convergentMatrix_cons, convergentMatrix_singleton]
  simp only [Matrix.of_apply, cfDigitMatrix_zero_zero, cfDigitMatrix_zero_one,
    cfDigitMatrix_one_zero, cfDigitMatrix_one_one]
  ring

/-- Inductive step for stable strings: if `a` is stable, then `t :: a.reverse ++ [2 * t]` is stable
for every `t : ℕ`. -/
theorem isStableString_step {a : List ℕ} (ha : IsStableString a) (t : ℕ) :
    IsStableString (t :: a.reverse ++ [2 * t]) := by
  rw [isStableString_iff] at ha ⊢
  rw [show (t :: a.reverse ++ [2 * t] : List ℕ) = (t :: a.reverse) ++ [2 * t] from rfl,
    convergentMatrix_concat, convergentMatrix_cons_reverse]
  simp only [Matrix.of_apply]
  linarith

/-- Iterative `⌊n / 2⌋`-parameter family of stable strings of length `n` (`2 ≤ n`), matching the
recursive construction `(t_m, a.reverse, 2 t_m)` from base cases `[t₁, 2 t₁]` (`n = 2`) and
`[t₁, 1, 2 t₁ + 1]` (`n = 3`). -/
def stableFamily : (n : ℕ) → (Fin (n / 2) → ℕ) → List ℕ
  | 0, _ => []
  | 1, _ => []
  | 2, t => [t ⟨0, by omega⟩, 2 * t ⟨0, by omega⟩]
  | 3, t => [t ⟨0, by omega⟩, 1, 2 * t ⟨0, by omega⟩ + 1]
  | n + 4, t =>
    let last := t ⟨(n + 2) / 2, by omega⟩
    let init : Fin ((n + 2) / 2) → ℕ := fun i ↦ t ⟨i.val, by omega⟩
    last :: (stableFamily (n + 2) init).reverse ++ [2 * last]

theorem stableFamily_two (t : Fin 1 → ℕ) : stableFamily 2 t = [t 0, 2 * t 0] := by rfl

theorem stableFamily_three (t : Fin 1 → ℕ) : stableFamily 3 t = [t 0, 1, 2 * t 0 + 1] := by rfl

theorem stableFamily_add_four (n : ℕ) (t : Fin ((n + 4) / 2) → ℕ) :
    stableFamily (n + 4) t =
      t ⟨(n + 2) / 2, by omega⟩ ::
        (stableFamily (n + 2) fun i ↦ t ⟨i.val, by omega⟩).reverse ++
          [2 * t ⟨(n + 2) / 2, by omega⟩] := by
  rfl

/-- Explicit length-`4` stable string family `[t 1, 2 * t 0, t 0, 2 * t 1]`. -/
theorem stableFamily_four (t : Fin 2 → ℕ) :
    stableFamily 4 t = [t 1, 2 * t 0, t 0, 2 * t 1] := by
  rfl

/-- Explicit length-`5` stable string family `[t 1, 2 * t 0 + 1, 1, t 0, 2 * t 1]`. -/
theorem stableFamily_five (t : Fin 2 → ℕ) :
    stableFamily 5 t = [t 1, 2 * t 0 + 1, 1, t 0, 2 * t 1] := by
  rfl

/-- Explicit length-`6` stable string family `[t 2, 2 * t 1, t 0, 2 * t 0, t 1, 2 * t 2]`. -/
theorem stableFamily_six (t : Fin 3 → ℕ) :
    stableFamily 6 t = [t 2, 2 * t 1, t 0, 2 * t 0, t 1, 2 * t 2] := by
  rfl

/-- Explicit length-`7` stable string family
`[t 2, 2 * t 1, t 0, 1, 2 * t 0 + 1, t 1, 2 * t 2]`. -/
theorem stableFamily_seven (t : Fin 3 → ℕ) :
    stableFamily 7 t = [t 2, 2 * t 1, t 0, 1, 2 * t 0 + 1, t 1, 2 * t 2] := by
  rfl

/-- For `2 ≤ n`, `stableFamily n t` has length `n`. -/
@[simp, grind =]
theorem length_stableFamily {n : ℕ} (hn : 2 ≤ n) (t : Fin (n / 2) → ℕ) :
    (stableFamily n t).length = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | m
    · omega
    · omega
    · rfl
    · rfl
    · rw [stableFamily_add_four]
      simp [ih (m + 2) (by omega) (by omega)]

/-- If every parameter `t i` is at least `1`, every digit of `stableFamily n t` is at least `1`. -/
theorem one_le_mem_stableFamily {n : ℕ} (t : Fin (n / 2) → ℕ) (ht : ∀ i, 1 ≤ t i) :
    ∀ d ∈ stableFamily n t, 1 ≤ d := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | m
    · simp [stableFamily]
    · simp [stableFamily]
    · intro d hd
      have h0 := ht ⟨0, by omega⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact h0
      · rw [List.mem_singleton.mp hd]; omega
    · intro d hd
      rw [stableFamily_three] at hd
      have h0 := ht 0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> omega
    · intro d hd
      rw [stableFamily_add_four] at hd
      have hlast := ht ⟨(m + 2) / 2, by omega⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hlast
      · rcases List.mem_append.mp hd with hrev | hend
        · exact ih (m + 2) (by omega) _ (fun i ↦ ht ⟨i.val, by omega⟩) d (List.mem_reverse.mp hrev)
        · rw [List.mem_singleton.mp hend]; omega

/-- For `2 ≤ n`, every string `stableFamily n t` is stable. -/
theorem isStableString_stableFamily {n : ℕ} (hn : 2 ≤ n) (t : Fin (n / 2) → ℕ) :
    IsStableString (stableFamily n t) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | m
    · omega
    · omega
    · exact isStableString_pair _
    · exact isStableString_triple _
    · rw [stableFamily_add_four]
      exact isStableString_step (ih (m + 2) (by omega) (by omega) _) _

/-- For `2 ≤ n`, the parameter map `t ↦ stableFamily n t` is injective. -/
theorem injective_stableFamily {n : ℕ} (hn : 2 ≤ n) : Injective (stableFamily n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t₁ t₂ heq
    rcases n with _ | _ | _ | _ | m
    · omega
    · omega
    · rw [stableFamily_two, stableFamily_two] at heq
      ext i; fin_cases i; exact (List.cons.inj heq).1
    · rw [stableFamily_three, stableFamily_three] at heq
      ext i; fin_cases i; exact (List.cons.inj heq).1
    · rw [stableFamily_add_four, stableFamily_add_four] at heq
      obtain ⟨hlast, htail⟩ := List.cons.inj heq
      have hrev_eq : (stableFamily (m + 2) fun i ↦ t₁ ⟨i.val, by omega⟩).reverse =
          (stableFamily (m + 2) fun i ↦ t₂ ⟨i.val, by omega⟩).reverse :=
        List.append_inj_left' htail rfl
      have hinit := ih (m + 2) (by omega) (by omega) (List.reverse_inj.mp hrev_eq)
      ext ⟨k, hk⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ (show k < (m + 2) / 2 + 1 by omega)) with hlt | rfl
      · exact congrFun hinit ⟨k, hlt⟩
      · exact hlast

/-- For every `n ≥ 2`, there exists an injective infinite `⌊n / 2⌋`-parameter family of positive
stable strings of length `n`. -/
theorem exists_stableString_family {n : ℕ} (hn : 2 ≤ n) :
    ∃ F : (Fin (n / 2) → ℕ+) → List ℕ,
      Injective F ∧ (range F).Infinite ∧
        ∀ t, (F t).length = n ∧ (∀ d ∈ F t, 1 ≤ d) ∧ IsStableString (F t) := by
  let F : (Fin (n / 2) → ℕ+) → List ℕ := fun t ↦ stableFamily n fun i ↦ (t i : ℕ)
  have hinj : Injective F := fun t₁ t₂ h ↦ by
    have hval := injective_stableFamily hn h
    ext i
    exact PNat.eq (congrFun hval i)
  have hpos_div : 0 < n / 2 := by omega
  have : Nonempty (Fin (n / 2)) := ⟨⟨0, hpos_div⟩⟩
  have hinf : (range F).Infinite := Set.infinite_range_of_injective hinj
  refine ⟨F, hinj, hinf, fun t ↦ ⟨length_stableFamily hn _, ?_, isStableString_stableFamily hn _⟩⟩
  exact one_le_mem_stableFamily _ fun i ↦ (t i).pos

theorem stableFamily_two_mul_getElem? {m : ℕ} (hm : 1 ≤ m) (t : Fin ((2 * m) / 2) → ℕ)
    {k : ℕ} (hk : k < 2 * m) :
    (stableFamily (2 * m) t)[k]? =
      some ((k % 2 + 1) * t ⟨if k < m then m - 1 - k else k - m, by split_ifs <;> omega⟩) := by
  revert t k
  induction m with
  | zero => omega
  | succ m' ih =>
    rcases m' with _ | m''
    · intro t k hk
      interval_cases k <;> simp [stableFamily_two]
    · intro t k hk
      have hm₀ : 1 ≤ m'' + 1 := Nat.succ_pos m''
      let t' : Fin ((2 * (m'' + 1)) / 2) → ℕ := fun i ↦ t ⟨i.val, by omega⟩
      have hstep : stableFamily (2 * (m'' + 2)) t =
          t ⟨(2 * m'' + 2) / 2, by omega⟩ ::
            (stableFamily (2 * (m'' + 1)) t').reverse ++
              [2 * t ⟨(2 * m'' + 2) / 2, by omega⟩] :=
        stableFamily_add_four (2 * m'') t
      have hlen_t' : (stableFamily (2 * (m'' + 1)) t').length = 2 * m'' + 2 :=
        length_stableFamily (by omega) t'
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · rw [hstep]
        simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq, Nat.zero_mod,
          zero_add, one_mul, Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, tsub_zero]
        exact congrArg t (Fin.ext (by dsimp; omega))
      · have hk' : k ≤ 2 * m'' + 3 := by omega
        rcases eq_or_lt_of_le hk' with rfl | hk_mid
        · rw [hstep, List.cons_append, List.getElem?_cons_succ,
            List.getElem?_append_right (by rw [List.length_reverse, hlen_t'])]
          simp only [List.length_reverse, hlen_t', tsub_self, List.getElem?_cons_zero,
            Option.some.injEq]
          have hmod : (2 * m'' + 3) % 2 + 1 = 2 := by omega
          rw [hmod]
          split_ifs with hcond
          · omega
          · exact congrArg (2 * t ·) (Fin.ext (by dsimp; omega))
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
          have hr : r < 2 * m'' + 2 := by omega
          rw [hstep, List.cons_append, List.getElem?_cons_succ,
            List.getElem?_append_left (by rw [List.length_reverse, hlen_t']; exact hr),
            List.getElem?_reverse (by rw [hlen_t']; exact hr), hlen_t',
            show 2 * m'' + 2 - 1 - r = 2 * m'' + 1 - r by omega,
            ih hm₀ t' (by omega), Option.some.injEq]
          have hpar : (2 * m'' + 1 - r) % 2 + 1 = (r + 1) % 2 + 1 := by omega
          rw [hpar]
          congr 1
          apply congrArg t
          ext
          dsimp [t']
          split_ifs <;> omega

/-- Explicit entry formula for even-length stable families `stableFamily (2 * m) t` (`1 ≤ m`):
at 0-based index `k < 2 * m`, the entry equals `(k % 2 + 1) * t (m - 1 - k)` for `k < m` and
`(k % 2 + 1) * t (k - m)` for `m ≤ k`. -/
theorem stableFamily_two_mul_getElem {m : ℕ} (hm : 1 ≤ m) (t : Fin ((2 * m) / 2) → ℕ) (k : ℕ)
    (hk : k < 2 * m) :
    (stableFamily (2 * m) t)[k]'(by rw [length_stableFamily (by omega)]; exact hk) =
      (k % 2 + 1) * t ⟨if k < m then m - 1 - k else k - m, by split_ifs <;> omega⟩ := by
  have hopt := stableFamily_two_mul_getElem? hm t hk
  rw [List.getElem?_eq_getElem (by rw [length_stableFamily (by omega)]; exact hk)] at hopt
  exact Option.some.inj hopt

end StableStrings

/-! ### 2. Augmentation from Stable Strings to Nontrivial Symmetries -/

section Augmentation

/-- Increment the last digit of a nonempty list `a : List ℕ` by `s` (`[] ↦ []`). -/
def incrementLastBy (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | [d] => [d + s]
  | d :: rest => d :: incrementLastBy s rest

theorem incrementLastBy_nil (s : ℕ) : incrementLastBy s [] = [] := by rfl

theorem incrementLastBy_singleton (s d : ℕ) : incrementLastBy s [d] = [d + s] := by rfl

theorem incrementLastBy_cons_cons (s d e : ℕ) (rest : List ℕ) :
    incrementLastBy s (d :: e :: rest) = d :: incrementLastBy s (e :: rest) := by
  rfl

@[simp, grind =]
theorem length_incrementLastBy (s : ℕ) (a : List ℕ) :
    (incrementLastBy s a).length = a.length := by
  induction a with
  | nil => rfl
  | cons d rest ih =>
    cases rest with
    | nil => rfl
    | cons e tail => simp [incrementLastBy_cons_cons, ih]

@[simp, grind =]
theorem incrementLastBy_concat (s : ℕ) (init : List ℕ) (d : ℕ) :
    incrementLastBy s (init ++ [d]) = init ++ [d + s] := by
  induction init with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [List.cons_append, incrementLastBy_cons_cons] at ih ⊢
      rw [ih]

/-- Indexed element lookup for `incrementLastBy s a` (`a ≠ []`, `k < a.length`). -/
theorem getElem?_incrementLastBy (s : ℕ) {a : List ℕ} (ha : a ≠ []) {k : ℕ} (hk : k < a.length) :
    (incrementLastBy s a)[k]? =
      a[k]?.map fun x ↦ if k = a.length - 1 then x + s else x := by
  induction a using List.reverseRecOn with
  | nil => exact absurd rfl ha
  | append_singleton init last _ =>
    rw [incrementLastBy_concat]
    have hlen : (init ++ [last]).length = init.length + 1 := by simp
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ (hlen ▸ hk)) with hlt | rfl
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt, hlen,
        Nat.add_sub_cancel]
      have hne : k ≠ init.length := hlt.ne
      rcases hopt : init[k]? with _ | v <;> simp [hne]
    · rw [List.getElem?_append_right le_rfl, List.getElem?_append_right le_rfl, hlen]
      simp

/-- Positivity preservation for `incrementLastBy s a`. -/
theorem one_le_mem_incrementLastBy {s : ℕ} {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    ∀ d ∈ incrementLastBy s a, 1 ≤ d := by
  induction a using List.reverseRecOn with
  | nil => simp [incrementLastBy_nil]
  | append_singleton init last _ =>
    rw [incrementLastBy_concat]
    intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact ha d (List.mem_append_left _ h)
    · have hl := ha last (List.mem_append_right _ (List.mem_singleton_self last))
      rw [List.mem_singleton.mp h]; omega

/-- Injectivity of `incrementLastBy s` on `List ℕ`. -/
theorem injective_incrementLastBy (s : ℕ) : Injective (incrementLastBy s) := by
  intro a b hab
  induction a using List.reverseRecOn with
  | nil =>
    have hlen := congrArg List.length hab
    simp only [incrementLastBy_nil, List.length_nil, length_incrementLastBy] at hlen
    exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  | append_singleton ia da _ =>
    induction b using List.reverseRecOn with
    | nil =>
      have hlen := congrArg List.length hab
      simp at hlen
    | append_singleton ib db _ =>
      rw [incrementLastBy_concat, incrementLastBy_concat] at hab
      have hpair := List.append_inj' hab rfl
      have hds : da + s = db + s := by simpa using hpair.2
      rw [hpair.1, show da = db by omega]

/-- Matrix factorization `C(incrementLastBy s a) = C(a) * [[1, s], [0, 1]]` for `a ≠ []`. -/
theorem convergentMatrix_incrementLastBy (s : ℕ) {a : List ℕ} (ha : a ≠ []) :
    convergentMatrix (incrementLastBy s a) =
      convergentMatrix a * Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 1 | 0, 1 => s | 1, 0 => 0 | 1, 1 => 1 := by
  induction a using List.reverseRecOn with
  | nil => exact absurd rfl ha
  | append_singleton init d _ =>
    rw [incrementLastBy_concat, convergentMatrix_append, convergentMatrix_append, Matrix.mul_assoc,
      convergentMatrix_singleton, convergentMatrix_singleton]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Explicit entry formula for `convergentMatrix (incrementLastBy s a)` (`a ≠ []`). -/
theorem convergentMatrix_incrementLastBy_eq_of (s : ℕ) {a : List ℕ} (ha : a ≠ []) :
    convergentMatrix (incrementLastBy s a) = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => convergentMatrix a 0 0
      | 0, 1 => s * convergentMatrix a 0 0 + convergentMatrix a 0 1
      | 1, 0 => convergentMatrix a 1 0
      | 1, 1 => s * convergentMatrix a 1 0 + convergentMatrix a 1 1 := by
  rw [convergentMatrix_incrementLastBy s ha]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- The string augmentation `a⁺ = (2, 1, a₁, …, a_{n-1}, aₙ + 1)` converting a stable string of
length `n` into a string of length `n + 2` with a nontrivial symmetry. -/
def augmentString (a : List ℕ) : List ℕ :=
  2 :: 1 :: incrementLastBy 1 a

theorem augmentString_def (a : List ℕ) : augmentString a = 2 :: 1 :: incrementLastBy 1 a := by rfl

@[simp, grind =]
theorem length_augmentString (a : List ℕ) : (augmentString a).length = a.length + 2 := by
  simp [augmentString_def]

/-- Positivity preservation for `augmentString`. -/
theorem one_le_mem_augmentString {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    ∀ d ∈ augmentString a, 1 ≤ d := by
  intro d hd
  simp only [augmentString_def, List.mem_cons] at hd
  rcases hd with rfl | rfl | hd
  · omega
  · omega
  · exact one_le_mem_incrementLastBy ha d hd

/-- Injectivity of `augmentString`. -/
theorem injective_augmentString : Injective augmentString := fun _ _ h ↦
  injective_incrementLastBy 1 (List.cons.inj (List.cons.inj h).2).2

/-- The permutation of `Fin (m + 1)` fixing `0` and reversing the last `m` indices `1, …, m`. -/
def tailReversePerm (m : ℕ) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 fun i : Fin m ↦ (Fin.rev i).succ
  invFun := Fin.cases 0 fun i : Fin m ↦ (Fin.rev i).succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

/-- Applying `tailReversePerm xs.length` to `x :: xs` fixes `x` and reverses `xs`. -/
@[simp]
theorem permuteString_cons_tailReversePerm {α : Type*} (x : α) (xs : List α) :
    permuteString (x :: xs) (tailReversePerm xs.length) = x :: xs.reverse :=
  List.ext_getElem? fun i ↦ by
    cases i with
    | zero => simp [tailReversePerm]
    | succ k =>
      rcases lt_or_ge k xs.length with hk | hk
      · have h1 : k + 1 < (permuteString (x :: xs) (tailReversePerm xs.length)).length := by
          simp; omega
        rw [List.getElem?_eq_getElem h1, getElem_permuteString, Fin.getElem_fin,
          ← List.getElem?_eq_getElem]
        have hidx : (tailReversePerm xs.length ⟨k + 1, by simpa using h1⟩).val =
            (xs.length - 1 - k) + 1 := by
          simp [tailReversePerm]; omega
        rw [hidx, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_reverse hk]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- Every nonempty stable string `a` of positive integers yields a string `augmentString a` whose
tail-reversing permutation `2 :: (1 :: incrementLastBy 1 a).reverse` is a nontrivial symmetry. -/
theorem hasNontrivialSymmetry_augmentString {a : List ℕ} (ha_ne : a ≠ []) (ha : ∀ d ∈ a, 1 ≤ d)
    (hstab : IsStableString a) :
    (∃ σ : Equiv.Perm (Fin (augmentString a).length),
      permuteString (augmentString a) σ = 2 :: (1 :: incrementLastBy 1 a).reverse ∧
        permuteString (augmentString a) σ ≠ augmentString a ∧
        permuteString (augmentString a) σ ≠ (augmentString a).reverse ∧
        gaussKuzminProb (permuteString (augmentString a) σ) =
          gaussKuzminProb (augmentString a)) ∧
      HasNontrivialSymmetry (augmentString a) := by
  let σ : Equiv.Perm (Fin (augmentString a).length) :=
    tailReversePerm (1 :: incrementLastBy 1 a).length
  have hperm_eq : permuteString (augmentString a) σ = 2 :: (1 :: incrementLastBy 1 a).reverse :=
    permuteString_cons_tailReversePerm 2 (1 :: incrementLastBy 1 a)
  have hne_self : 2 :: (1 :: incrementLastBy 1 a).reverse ≠ augmentString a := by
    induction a using List.reverseRecOn with
    | nil => exact absurd rfl ha_ne
    | append_singleton init last _ =>
      have hlast : 1 ≤ last := ha last (by simp)
      rw [augmentString_def, incrementLastBy_concat]
      intro heq
      have h1 := (List.cons.inj heq).2
      rw [List.reverse_cons, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.cons_append] at h1
      have hhead := (List.cons.inj h1).1
      omega
  have hne_rev : 2 :: (1 :: incrementLastBy 1 a).reverse ≠ (augmentString a).reverse := by
    rw [augmentString_def]
    intro heq
    have hcat : (2 :: (incrementLastBy 1 a).reverse) ++ [1] =
        (1 :: incrementLastBy 1 a).reverse ++ [2] := by
      simpa only [List.reverse_cons, List.cons_append] using heq
    have h12 := List.append_inj_right' hcat rfl
    simp at h12
  have hchi : charNumber (2 :: (1 :: incrementLastBy 1 a).reverse) =
      charNumber (augmentString a) := by
    rw [isStableString_iff] at hstab
    rw [augmentString_def, charNumber_def, charNumber_def,
      convergentMatrix_cons 2 (1 :: incrementLastBy 1 a),
      convergentMatrix_cons 1 (incrementLastBy 1 a),
      convergentMatrix_cons_reverse 2 (1 :: incrementLastBy 1 a),
      convergentMatrix_cons 1 (incrementLastBy 1 a),
      convergentMatrix_incrementLastBy_eq_of 1 ha_ne]
    simp only [Matrix.of_apply]
    rw [hstab]
    ring
  have haug_pos := one_le_mem_augmentString ha
  have hprob : gaussKuzminProb (permuteString (augmentString a) σ) =
      gaussKuzminProb (augmentString a) :=
    (gaussKuzminProb_eq_iff_charNumber_eq_of_perm haug_pos (perm_permuteString _ σ)).mpr
      (hperm_eq.symm ▸ hchi)
  exact ⟨⟨σ, hperm_eq, hperm_eq.symm ▸ hne_self, hperm_eq.symm ▸ hne_rev, hprob⟩,
    hasNontrivialSymmetry_iff _ |>.mpr ⟨σ, hperm_eq.symm ▸ hne_self, hperm_eq.symm ▸ hne_rev,
      hprob⟩⟩

/-- Canonical `⌊(n - 2) / 2⌋`-parameter family of strings of length `n` (`4 ≤ n`) with nontrivial
symmetries, obtained by applying `augmentString` to `stableFamily (n - 2)`. -/
def nontrivialSymmetryFamily (n : ℕ) (t : Fin ((n - 2) / 2) → ℕ) : List ℕ :=
  augmentString (stableFamily (n - 2) t)

theorem nontrivialSymmetryFamily_def (n : ℕ) (t : Fin ((n - 2) / 2) → ℕ) :
    nontrivialSymmetryFamily n t = augmentString (stableFamily (n - 2) t) := by
  rfl

/-- Explicit length-`4` nontrivial-symmetry family `[2, 1, t 0, 2 * t 0 + 1]`. -/
theorem nontrivialSymmetryFamily_four (t : Fin 1 → ℕ) :
    nontrivialSymmetryFamily 4 t = [2, 1, t 0, 2 * t 0 + 1] := by
  rfl

/-- Explicit length-`5` nontrivial-symmetry family `[2, 1, t 0, 1, 2 * t 0 + 2]`. -/
theorem nontrivialSymmetryFamily_five (t : Fin 1 → ℕ) :
    nontrivialSymmetryFamily 5 t = [2, 1, t 0, 1, 2 * t 0 + 2] := by
  rfl

/-- Explicit length-`6` nontrivial-symmetry family
`[2, 1, t 1, 2 * t 0, t 0, 2 * t 1 + 1]`. -/
theorem nontrivialSymmetryFamily_six (t : Fin 2 → ℕ) :
    nontrivialSymmetryFamily 6 t = [2, 1, t 1, 2 * t 0, t 0, 2 * t 1 + 1] := by
  rfl

/-- Explicit length-`7` nontrivial-symmetry family
`[2, 1, t 1, 2 * t 0 + 1, 1, t 0, 2 * t 1 + 1]`. -/
theorem nontrivialSymmetryFamily_seven (t : Fin 2 → ℕ) :
    nontrivialSymmetryFamily 7 t = [2, 1, t 1, 2 * t 0 + 1, 1, t 0, 2 * t 1 + 1] := by
  rfl

/-- For `4 ≤ n`, `nontrivialSymmetryFamily n t` has length `n`. -/
@[simp, grind =]
theorem length_nontrivialSymmetryFamily {n : ℕ} (hn : 4 ≤ n) (t : Fin ((n - 2) / 2) → ℕ) :
    (nontrivialSymmetryFamily n t).length = n := by
  rw [nontrivialSymmetryFamily_def, length_augmentString, length_stableFamily (by omega)]
  omega

/-- Positivity of digits in `nontrivialSymmetryFamily n t` when all parameters satisfy `1 ≤ t i`. -/
theorem one_le_mem_nontrivialSymmetryFamily {n : ℕ} (t : Fin ((n - 2) / 2) → ℕ)
    (ht : ∀ i, 1 ≤ t i) : ∀ d ∈ nontrivialSymmetryFamily n t, 1 ≤ d :=
  one_le_mem_augmentString (one_le_mem_stableFamily t ht)

/-- For `4 ≤ n` and positive parameters `1 ≤ t i`, `nontrivialSymmetryFamily n t` has a nontrivial
symmetry. -/
theorem hasNontrivialSymmetry_nontrivialSymmetryFamily {n : ℕ} (hn : 4 ≤ n)
    (t : Fin ((n - 2) / 2) → ℕ) (ht : ∀ i, 1 ≤ t i) :
    HasNontrivialSymmetry (nontrivialSymmetryFamily n t) := by
  have hne : stableFamily (n - 2) t ≠ [] :=
    List.ne_nil_of_length_pos (by rw [length_stableFamily (by omega)]; omega)
  exact (hasNontrivialSymmetry_augmentString hne (one_le_mem_stableFamily t ht)
    (isStableString_stableFamily (by omega) t)).2

/-- For `4 ≤ n`, `t ↦ nontrivialSymmetryFamily n t` is injective. -/
theorem injective_nontrivialSymmetryFamily {n : ℕ} (hn : 4 ≤ n) :
    Injective (nontrivialSymmetryFamily n) :=
  injective_augmentString.comp (injective_stableFamily (by omega))

/-- For each `n ≥ 4`, there exists an injective infinite `⌊(n - 2) / 2⌋`-parameter family of
positive-integer strings of length `n` possessing nontrivial symmetries. -/
theorem exists_nontrivialSymmetry_family {n : ℕ} (hn : 4 ≤ n) :
    ∃ F : (Fin ((n - 2) / 2) → ℕ+) → List ℕ,
      Injective F ∧ (range F).Infinite ∧
        ∀ t, (F t).length = n ∧ (∀ d ∈ F t, 1 ≤ d) ∧ HasNontrivialSymmetry (F t) := by
  let F : (Fin ((n - 2) / 2) → ℕ+) → List ℕ :=
    fun t ↦ nontrivialSymmetryFamily n fun i ↦ (t i : ℕ)
  have hinj : Injective F := fun t₁ t₂ h ↦ by
    have hval := injective_nontrivialSymmetryFamily hn h
    ext i
    exact PNat.eq (congrFun hval i)
  have : Nonempty (Fin ((n - 2) / 2)) := ⟨⟨0, by omega⟩⟩
  refine ⟨F, hinj, Set.infinite_range_of_injective hinj, fun t ↦
    ⟨length_nontrivialSymmetryFamily hn _,
      one_le_mem_nontrivialSymmetryFamily _ fun i ↦ (t i).pos,
      hasNontrivialSymmetry_nontrivialSymmetryFamily hn _ fun i ↦ (t i).pos⟩⟩

end Augmentation

end Papers.arxiv_2511_01992
