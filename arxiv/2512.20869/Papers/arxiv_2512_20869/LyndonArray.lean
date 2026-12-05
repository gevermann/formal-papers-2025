module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe A. Louza, Arnaud Lefebvre, "In-Place
   BWT and Lyndon Array Construction in Constant Space", arXiv:2512.20869,
   https://arxiv.org/abs/2512.20869. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20869.Defs

import CslibFrontier.Foundations.Data.List.Lex

/-!
# NSV Characterization of the Lyndon Array and In-Place ISA-to-LA Conversion

Formalization of the equivalence between the Lyndon array `LA` and the next-smaller-value function
`NSV_ISA` (`eq:NSVisa`, `main.tex:242-258`) together with the in-place left-to-right overwrite
conversion of `ISA` into `LA` (`main.tex:467-478`, `main.tex:590-596`).

## Main results

* `Papers.arxiv_2512_20869.lyndonLen_eq_nsv_sub`, `lyndonArray_eq_laFromIsa`: for any word `T`
  over any linearly ordered alphabet `α`, `LA[i] = NSV_ISA(i) - i` (`eq:NSVisa`).
* `Papers.arxiv_2512_20869.lyndonLen_eq_min_suffix_ge`: repaired suffix-comparison
  characterization of `LA[i]` (`main.tex:246`).
* `Papers.arxiv_2512_20869.counterexample_literalLaFormula_AA`,
  `counterexample_literalLaFormula_banana`: compiling counterexamples showing that the literal
  substring comparison `¬ (T[i, j-1] < T[j, n-1])` in `main.tex:246` disagrees with `LA[i]`
  whenever `T[i, j-1]` is a proper prefix of `T[j, n-1]`.
* `Papers.arxiv_2512_20869.nsvOverwrite_eq_laFromIsa`, `nsvOverwrite_inverseSuffixArray`:
  overwriting `ISA[i] := NSV_ISA(i) - i` in place for `i = 0, …, n - 1` produces `LA`.
-/

public section

namespace Papers.arxiv_2512_20869

/-! ## Lexicographic helpers on lists -/

private theorem exists_mismatch_of_lt_of_length_lt {α : Type*} [LinearOrder α] {u v : List α}
    (huv : u < v) (hlen : v.length < u.length) :
    ∃ d, ∃ (hdu : d < u.length) (hdv : d < v.length), u.take d = v.take d ∧ u[d] < v[d] := by
  change List.Lex (· < ·) u v at huv
  induction huv with
  | nil => simp at hlen
  | @rel a l₁ b l₂ hab =>
    exact ⟨0, by simp, by simp, rfl, hab⟩
  | @cons a l₁ l₂ _ ih =>
    simp only [List.length_cons] at hlen
    obtain ⟨d, hdu, hdv, htake, hlt⟩ := ih (by omega)
    exact ⟨d + 1, by simp; omega, by simp; omega, by simp [htake], hlt⟩

private theorem lt_of_take_eq_of_getElem_lt {α : Type*} [LinearOrder α] {u v : List α} {d : ℕ}
    (hdu : d < u.length) (hdv : d < v.length) (htake : u.take d = v.take d)
    (hlt : u[d] < v[d]) : u < v := by
  induction d generalizing u v with
  | zero =>
    cases u with
    | nil => simp at hdu
    | cons a l₁ =>
      cases v with
      | nil => simp at hdv
      | cons b l₂ => exact List.Lex.rel hlt
  | succ d ih =>
    cases u with
    | nil => simp at hdu
    | cons a l₁ =>
      cases v with
      | nil => simp at hdv
      | cons b l₂ =>
        simp only [List.take_succ_cons, List.cons.injEq] at htake
        obtain ⟨rfl, htake'⟩ := htake
        exact List.Lex.cons (ih (by simpa using hdu) (by simpa using hdv) htake' hlt)

private theorem append_lt_append_left_iff {α : Type*} [LinearOrder α] (p a b : List α) :
    p ++ a < p ++ b ↔ a < b := by
  induction p with
  | nil => simp
  | cons x p ih =>
    simp only [List.cons_append]
    exact List.lex_cons_iff.trans ih

private theorem not_lt_nil {α : Type*} [LinearOrder α] (u : List α) : ¬ (u < []) := by
  intro h
  cases h

private theorem drop_take_eq_take_drop {α : Type*} (T : List α) (i k ℓ : ℕ) :
    ((T.drop i).take ℓ).drop k = (T.drop (i + k)).take (ℓ - k) := by
  rw [List.drop_take, List.drop_drop]

/-! ## Equivalence `LA[i] = NSV_ISA(i) - i` (`eq:NSVisa`, `main.tex:251-257`) -/

/-- For every position `i < |T|`, the substring `T[i, NSV_ISA(i) - 1]` is a Lyndon word. -/
theorem isLyndon_take_nsv_sub {α : Type*} [LinearOrder α] (T : List α) {i : ℕ}
    (hi : i < T.length) :
    IsLyndon ((T.drop i).take (nsv (inverseSuffixArray T) i - i)) := by
  set isa := inverseSuffixArray T
  have hisa_len : isa.length = T.length := length_inverseSuffixArray T
  have hi_isa : i < isa.length := hisa_len.symm ▸ hi
  set j := nsv isa i
  have hij : i < j := lt_nsv isa hi_isa
  have hjle : j ≤ T.length := hisa_len ▸ nsv_le_length isa i
  rw [isLyndon_iff]
  refine ⟨List.ne_nil_of_length_pos (by simp; omega), fun k hk hlt ↦ ?_⟩
  have hlen_w : ((T.drop i).take (j - i)).length = j - i := by
    rw [List.length_take_of_le (by simp; omega)]
  rw [hlen_w] at hlt
  set m := i + k
  have him : i < m := by omega
  have hmj : m < j := by omega
  have hmT : m < T.length := by omega
  have hisa_le : isa[i]'hi_isa ≤ isa[m]'(hisa_len.symm ▸ hmT) :=
    le_getElem_of_lt_nsv isa hi_isa him hmj
  have hisa_ne : isa[i]'hi_isa ≠ isa[m]'(hisa_len.symm ▸ hmT) := fun heq ↦
    by have := inverseSuffixArray_inj T hi hmT heq; omega
  have hdrop_lt : T.drop i < T.drop m :=
    (inverseSuffixArray_lt_iff T hi hmT).mp (lt_of_le_of_ne hisa_le hisa_ne)
  obtain ⟨d, hdi, hdm, htake_d, hget_d⟩ := exists_mismatch_of_lt_of_length_lt hdrop_lt
    (by simp only [List.length_drop]; omega)
  rw [drop_take_eq_take_drop]
  have hsub : j - i - k = j - m := by omega
  rw [hsub]
  by_cases hd : d < j - m
  · refine lt_of_take_eq_of_getElem_lt (d := d)
      (by rw [List.length_take_of_le (by simp; omega)]; omega)
      (by rw [List.length_take_of_le (by simp; omega)]; omega) ?_ ?_
    · rw [List.take_take, List.take_take, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      exact htake_d
    · simp only [List.getElem_take]
      exact hget_d
  · exfalso
    have hv_eq : (T.drop i).take (j - m) = (T.drop m).take (j - m) := by
      have := congrArg (List.take (j - m)) htake_d
      simpa only [List.take_take, Nat.min_eq_left (by omega : j - m ≤ d)] using this
    have hsplit_i : T.drop i = (T.drop i).take (j - m) ++ T.drop (i + (j - m)) := by
      rw [← List.drop_drop, List.take_append_drop]
    have hsplit_m : T.drop m = (T.drop m).take (j - m) ++ T.drop j := by
      have hm_add : m + (j - m) = j := by omega
      conv_lhs => rw [← List.take_append_drop (j - m) (T.drop m)]
      rw [List.drop_drop, hm_add]
    rw [hsplit_i, hsplit_m, hv_eq, append_lt_append_left_iff] at hdrop_lt
    set m' := i + (j - m)
    have him' : i < m' := by omega
    have hm'j : m' < j := by omega
    have hm'T : m' < T.length := by omega
    rcases Nat.lt_or_eq_of_le hjle with hjT | hj_eq
    · have hj_isa : j < isa.length := hisa_len.symm ▸ hjT
      have hj_lt_i : isa[j]'hj_isa < isa[i]'hi_isa := getElem_nsv_lt isa hi_isa hj_isa
      have hdrop_ji : T.drop j < T.drop i := (inverseSuffixArray_lt_iff T hjT hi).mp hj_lt_i
      have hdrop_m'i : T.drop m' < T.drop i := lt_trans hdrop_lt hdrop_ji
      have hisa_m'i : isa[m']'(hisa_len.symm ▸ hm'T) < isa[i]'hi_isa :=
        (inverseSuffixArray_lt_iff T hm'T hi).mpr hdrop_m'i
      have hisa_im' : isa[i]'hi_isa ≤ isa[m']'(hisa_len.symm ▸ hm'T) :=
        le_getElem_of_lt_nsv isa hi_isa him' hm'j
      omega
    · rw [hj_eq, List.drop_length] at hdrop_lt
      exact not_lt_nil _ hdrop_lt

/-- No substring `T[i, i + ℓ - 1]` strictly longer than `NSV_ISA(i) - i` is a Lyndon word. -/
theorem not_isLyndon_take_of_gt_nsv_sub {α : Type*} [LinearOrder α] (T : List α) {i ℓ : ℕ}
    (hi : i < T.length) (hgt : nsv (inverseSuffixArray T) i - i < ℓ) (hle : ℓ ≤ T.length - i) :
    ¬ IsLyndon ((T.drop i).take ℓ) := by
  intro hlyn
  set isa := inverseSuffixArray T
  have hisa_len : isa.length = T.length := length_inverseSuffixArray T
  have hi_isa : i < isa.length := hisa_len.symm ▸ hi
  set j := nsv isa i
  have hij : i < j := lt_nsv isa hi_isa
  have hjT : j < T.length := by omega
  have hj_isa : j < isa.length := hisa_len.symm ▸ hjT
  have hj_lt_i : isa[j]'hj_isa < isa[i]'hi_isa := getElem_nsv_lt isa hi_isa hj_isa
  have hdrop_ji : T.drop j < T.drop i := (inverseSuffixArray_lt_iff T hjT hi).mp hj_lt_i
  have hlen_u : ((T.drop i).take ℓ).length = ℓ := List.length_take_of_le (by simp; omega)
  have hus : (T.drop i).take ℓ < ((T.drop i).take ℓ).drop (j - i) :=
    (isLyndon_iff.mp hlyn).2 (j - i) (by omega) (by rw [hlen_u]; omega)
  rw [drop_take_eq_take_drop] at hus
  have hij_add : i + (j - i) = j := by omega
  rw [hij_add] at hus
  have hlen_s : ((T.drop j).take (ℓ - (j - i))).length = ℓ - (j - i) :=
    List.length_take_of_le (by simp; omega)
  obtain ⟨d, hdu, hds, htake_d, hget_d⟩ := exists_mismatch_of_lt_of_length_lt hus
    (by rw [hlen_u, hlen_s]; omega)
  rw [hlen_s] at hds
  have htake_drop : (T.drop i).take d = (T.drop j).take d := by
    simpa only [List.take_take, Nat.min_eq_left (by omega : d ≤ ℓ),
      Nat.min_eq_left (by omega : d ≤ ℓ - (j - i))] using htake_d
  have hget_drop : (T.drop i)[d]'(by simp; omega) < (T.drop j)[d]'(by simp; omega) := by
    simpa only [List.getElem_take] using hget_d
  have hdrop_ij : T.drop i < T.drop j :=
    lt_of_take_eq_of_getElem_lt (by simp; omega) (by simp; omega) htake_drop hget_drop
  exact lt_asymm hdrop_ji hdrop_ij

/-- **Equation (1) (`eq:NSVisa`, `main.tex:251-257`)**: at every position `i < |T|`, the Lyndon
array entry equals `NSV_ISA(i) - i`. -/
theorem lyndonLen_eq_nsv_sub {α : Type*} [LinearOrder α] (T : List α) {i : ℕ}
    (hi : i < T.length) :
    lyndonLen T i = nsv (inverseSuffixArray T) i - i := by
  have hisa_len : (inverseSuffixArray T).length = T.length := length_inverseSuffixArray T
  have hi_isa : i < (inverseSuffixArray T).length := hisa_len.symm ▸ hi
  have hij := lt_nsv (inverseSuffixArray T) hi_isa
  have hjle : nsv (inverseSuffixArray T) i ≤ T.length :=
    hisa_len ▸ nsv_le_length (inverseSuffixArray T) i
  exact (lyndonLen_eq_iff T hi).mpr ⟨by omega, by omega, isLyndon_take_nsv_sub T hi,
    fun m hm hle ↦ not_isLyndon_take_of_gt_nsv_sub T hi hm hle⟩

/-- **Lyndon array via `NSV_ISA` (`main.tex:251`)**: for any word `T` over any linearly ordered
alphabet `α`, `lyndonArray T = laFromIsa (inverseSuffixArray T)`. -/
theorem lyndonArray_eq_laFromIsa {α : Type*} [LinearOrder α] (T : List α) :
    lyndonArray T = laFromIsa (inverseSuffixArray T) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hiT : i < T.length := by simpa using hi₁
  rw [getElem_lyndonArray, getElem_laFromIsa, lyndonLen_eq_nsv_sub T hiT]

/-! ## Repaired suffix-comparison characterization (`main.tex:246`) and counterexamples -/

/-- Repaired suffix-comparison characterization of `LA[i]` (`main.tex:246`): `LA[i] = j - i` where
`j > i` is minimal with `j = |T|` or `¬ (T.drop i < T.drop j)` (equivalently `T_j < T_i`). -/
theorem lyndonLen_eq_iff_min_suffix_not_lt {α : Type*} [LinearOrder α] (T : List α) {i ℓ : ℕ}
    (hi : i < T.length) :
    lyndonLen T i = ℓ ↔
      1 ≤ ℓ ∧ i + ℓ ≤ T.length ∧
        (∀ j, i < j → j < i + ℓ → T.drop i < T.drop j) ∧
        (i + ℓ < T.length → ¬ (T.drop i < T.drop (i + ℓ))) := by
  rw [lyndonLen_eq_nsv_sub T hi]
  set isa := inverseSuffixArray T
  have hisa_len : isa.length = T.length := length_inverseSuffixArray T
  have hi_isa : i < isa.length := hisa_len.symm ▸ hi
  have hij : i < nsv isa i := lt_nsv isa hi_isa
  have hnsv_eq : nsv isa i - i = ℓ ↔ nsv isa i = i + ℓ := by omega
  rw [hnsv_eq, nsv_eq_iff isa hi_isa]
  constructor
  · rintro ⟨h1, h2, hmin, hlt⟩
    refine ⟨by omega, hisa_len ▸ h2, fun j hj1 hj2 ↦ ?_, fun hlt' hbad ↦ ?_⟩
    · have hjT : j < T.length := by omega
      have hle := hmin j (hisa_len.symm ▸ hjT) hj1 hj2
      have hne : isa[i]'hi_isa ≠ isa[j]'(hisa_len.symm ▸ hjT) := fun heq ↦
        by have := inverseSuffixArray_inj T hi hjT heq; omega
      exact (inverseSuffixArray_lt_iff T hi hjT).mp (lt_of_le_of_ne hle hne)
    · have hsmall := hlt (hisa_len.symm ▸ hlt')
      have hdrop := (inverseSuffixArray_lt_iff T hlt' hi).mp hsmall
      exact lt_asymm hdrop hbad
  · rintro ⟨h1, h2, hmin, hnot⟩
    refine ⟨by omega, hisa_len.symm ▸ h2, fun m hm hm1 hm2 ↦ ?_, fun hlt' ↦ ?_⟩
    · have hmT : m < T.length := hisa_len ▸ hm
      exact le_of_lt ((inverseSuffixArray_lt_iff T hi hmT).mpr (hmin m hm1 hm2))
    · have hltT : i + ℓ < T.length := hisa_len ▸ hlt'
      have hne : T.drop (i + ℓ) ≠ T.drop i := fun heq ↦ by
        have := congrArg List.length heq
        simp only [List.length_drop] at this
        omega
      have hgt : T.drop (i + ℓ) < T.drop i := lt_of_le_of_ne (not_lt.mp (hnot hltT)) hne
      exact (inverseSuffixArray_lt_iff T hltT hi).mpr hgt

/-- For a sentineled string `T ∈ Σ$` and any non-terminal position `i < |T| - 1`, there always
exists `j < |T|` with `j > i` and `T_j < T_i` (in particular `j = |T| - 1`, since `T_{n-1} = [$]`),
so `NSV_ISA(i) < |T|`. -/
theorem nsv_inverseSuffixArray_lt_of_lt_pred {α : Type*} [LinearOrder α] {T : List (WithBot α)}
    (hT : HasUniqueEndMarker T) {i : ℕ} (hi : i < T.length - 1) :
    nsv (inverseSuffixArray T) i < T.length := by
  set isa := inverseSuffixArray T
  have hisa_len : isa.length = T.length := length_inverseSuffixArray T
  have hiT : i < T.length := by omega
  have hi_isa : i < isa.length := hisa_len.symm ▸ hiT
  have hlast_lt : T.length - 1 < T.length := Nat.sub_lt hT.length_pos Nat.zero_lt_one
  have hdrop_lt : T.drop (T.length - 1) < T.drop i := by
    rw [hT.drop_singleton, List.drop_eq_getElem_cons hiT]
    exact List.Lex.rel (hT.bot_lt_getElem hi)
  have hisa_lt : isa[T.length - 1]'(hisa_len.symm ▸ hlast_lt) < isa[i]'hi_isa :=
    (inverseSuffixArray_lt_iff T hlast_lt hiT).mpr hdrop_lt
  by_contra hge
  have hnsv_eq : nsv isa i = T.length :=
    le_antisymm (hisa_len ▸ nsv_le_length isa i) (not_lt.mp hge)
  have hbig := le_getElem_of_lt_nsv isa hi_isa (j := T.length - 1) (by omega) (by omega)
  omega

/-- Auxiliary structurally recursive scan implementing the literal formula of `main.tex:246`: find
the first `j ∈ [k, k + fuel)` (`j < T.length`) such that `¬ (T[i, j-1] < T[j, n-1])`, returning
`T.length` if none exists. -/
@[expose] def literalLaScan {α : Type*} [LinearOrder α] (T : List α) (i : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => T.length
  | fuel + 1, k =>
    if k < T.length then
      if ¬ ((T.drop i).take (k - i) < T.drop k) then k else literalLaScan T i fuel (k + 1)
    else T.length

/-- Literal transcription of the displayed formula in `main.tex:246`:
`min { j - i | j > i, ¬ (T[i, j-1] < T[j, n-1]) }` (with fallback `T.length - i`). -/
@[expose] def literalLaFormula {α : Type*} [LinearOrder α] (T : List α) (i : ℕ) : ℕ :=
  literalLaScan T i (T.length - (i + 1)) (i + 1) - i

/-- **Counterexample to literal `main.tex:246` on `T = AA$`**: `T = withSentinel [0, 0]` is a valid
sentineled string in `Σ$`, its longest Lyndon word at `i = 0` has length `1` (`A`), yet
`T[0, 0] = A < A$ = T[1, 2]` (proper prefix), so the literal formula in `main.tex:246` evaluates to
`2 ≠ 1`. -/
theorem counterexample_literalLaFormula_AA :
    let T : List (WithBot ℕ) := withSentinel [0, 0]
    IsSentineled T ∧ lyndonLen T 0 = 1 ∧ literalLaFormula T 0 = 2 ∧
      literalLaFormula T 0 ≠ lyndonLen T 0 := by
  intro T
  refine ⟨isSentineled_withSentinel (by decide), ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-- **Counterexample to literal `main.tex:246` on `T = BANANA$`** (the paper's own Figure 1
example): representing `A = 0`, `B = 1`, `N = 2`, at `i = 1` the longest Lyndon word is `AN` of
length `2`, yet `T[1, 2] = AN < ANA$ = T[3, 6]` and `T[1, 3] = ANA < NA$ = T[4, 6]`, so the
literal formula in `main.tex:246` evaluates to `4 ≠ 2`. -/
theorem counterexample_literalLaFormula_banana :
    let T : List (WithBot ℕ) := withSentinel [1, 0, 2, 0, 2, 0]
    IsSentineled T ∧ lyndonLen T 1 = 2 ∧ literalLaFormula T 1 = 4 ∧
      literalLaFormula T 1 ≠ lyndonLen T 1 := by
  intro T
  refine ⟨isSentineled_withSentinel (by decide), ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-! ## In-place left-to-right ISA-to-LA overwrite pass (`main.tex:467-478`, `main.tex:590-596`) -/

/-- One iteration of the in-place ISA-to-LA conversion: overwrite position `i` by `NSV(arr, i) - i`
while leaving all other entries untouched (`main.tex:473`, `main.tex:595`). -/
@[expose] def nsvOverwriteStep (arr : List ℕ) (i : ℕ) : List ℕ :=
  arr.set i (nsv arr i - i)

/-- Left-to-right in-place loop overwriting `arr[i]` for `i = k, k + 1, …, arr.length - 1`
(`main.tex:468-478`, `main.tex:590-596`). -/
@[expose] def nsvOverwriteLoop (arr : List ℕ) (k : ℕ) : List ℕ :=
  if hk : k < arr.length then
    nsvOverwriteLoop (nsvOverwriteStep arr k) (k + 1)
  else arr
termination_by arr.length - k
decreasing_by
  simp only [nsvOverwriteStep, List.length_set]
  omega

/-- Full in-place ISA-to-LA conversion (`main.tex:467-478`, `main.tex:590-596`). -/
@[expose] def nsvOverwrite (arr : List ℕ) : List ℕ :=
  nsvOverwriteLoop arr 0

/-- `nsvOverwriteLoop` stops and returns `arr` once `k ≥ arr.length`. -/
theorem nsvOverwriteLoop_of_ge {arr : List ℕ} {k : ℕ} (hk : arr.length ≤ k) :
    nsvOverwriteLoop arr k = arr := by
  rw [nsvOverwriteLoop]
  simp [not_lt.mpr hk]

/-- One step of `nsvOverwriteLoop` at an in-bounds index `k < arr.length`. -/
theorem nsvOverwriteLoop_of_lt {arr : List ℕ} {k : ℕ} (hk : k < arr.length) :
    nsvOverwriteLoop arr k = nsvOverwriteLoop (arr.set k (nsv arr k - k)) (k + 1) := by
  rw [nsvOverwriteLoop]
  simp [hk, nsvOverwriteStep]

private theorem nsvScan_congr_from {a b : List ℕ} (hlen : a.length = b.length) (v k : ℕ)
    (heq : ∀ j (hj : j < a.length), k ≤ j → a[j] = b[j]'(hlen ▸ hj)) :
    nsvScan a v k = nsvScan b v k := by
  by_cases hk : k < a.length
  · have hkb : k < b.length := hlen ▸ hk
    have hval : a[k] = b[k] := heq k hk le_rfl
    by_cases hlt : a[k] < v
    · rw [nsvScan_of_lt_of_lt hk hlt, nsvScan_of_lt_of_lt hkb (hval ▸ hlt)]
    · have hle : v ≤ a[k] := not_lt.mp hlt
      rw [nsvScan_of_lt_of_le hk hle, nsvScan_of_lt_of_le hkb (hval ▸ hle)]
      exact nsvScan_congr_from hlen v (k + 1) (fun j hj hkj ↦ heq j hj (by omega))
  · rw [nsvScan_of_ge (by omega), nsvScan_of_ge (by omega), hlen]
termination_by a.length - k

/-- Modifying array entries strictly to the left of `i` does not change `nsv arr i`. -/
theorem nsv_congr_from {a b : List ℕ} (hlen : a.length = b.length) {i : ℕ}
    (heq : ∀ j (hj : j < a.length), i ≤ j → a[j] = b[j]'(hlen ▸ hj)) :
    nsv a i = nsv b i := by
  by_cases hi : i < a.length
  · have hib : i < b.length := hlen ▸ hi
    rw [nsv_eq_nsvScan hi, nsv_eq_nsvScan hib, heq i hi le_rfl]
    exact nsvScan_congr_from hlen _ (i + 1) (fun j hj hkj ↦ heq j hj (by omega))
  · rw [nsv_of_ge (by omega), nsv_of_ge (by omega), hlen]

private theorem nsvOverwriteLoop_invariant (isa arr : List ℕ) (k : ℕ)
    (hlen : arr.length = isa.length)
    (hleft : ∀ j (hj : j < arr.length), j < k → arr[j] = nsv isa j - j)
    (hright : ∀ j (hj : j < arr.length), k ≤ j → arr[j] = isa[j]'(hlen ▸ hj)) :
    nsvOverwriteLoop arr k = laFromIsa isa := by
  by_cases hk : k < arr.length
  · rw [nsvOverwriteLoop]
    simp only [hk, ↓reduceDIte]
    have hnsv : nsv arr k = nsv isa k := nsv_congr_from hlen hright
    refine nsvOverwriteLoop_invariant isa (nsvOverwriteStep arr k) (k + 1)
      (by simp [nsvOverwriteStep, hlen]) ?_ ?_
    · intro j hj hjk
      simp only [nsvOverwriteStep]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with hlt | rfl
      · rw [List.getElem_set_of_ne (by omega)]
        exact hleft j (by simpa [nsvOverwriteStep] using hj) hlt
      · rw [List.getElem_set_self, hnsv]
    · intro j hj hkj
      simp only [nsvOverwriteStep]
      rw [List.getElem_set_of_ne (by omega)]
      exact hright j (by simpa [nsvOverwriteStep] using hj) (by omega)
  · rw [nsvOverwriteLoop]
    simp only [hk, ↓reduceDIte]
    refine List.ext_getElem (by simp [hlen]) fun j hj₁ hj₂ ↦ ?_
    rw [getElem_laFromIsa, hleft j hj₁ (by omega)]
termination_by arr.length - k
decreasing_by
  simp only [nsvOverwriteStep, List.length_set]
  omega

/-- Overwriting `isa[i] := NSV_isa(i) - i` in place for `i = 0, …, n - 1` produces
`laFromIsa isa` (`main.tex:467-478`). -/
theorem nsvOverwrite_eq_laFromIsa (isa : List ℕ) :
    nsvOverwrite isa = laFromIsa isa :=
  nsvOverwriteLoop_invariant isa isa 0 rfl (fun _ _ h ↦ absurd h (Nat.not_lt_zero _))
    (fun _ _ _ ↦ rfl)

/-- **Correctness of in-place ISA-to-LA conversion (`main.tex:467-478`, `main.tex:590-596`)**:
running the in-place NSV overwrite pass on `inverseSuffixArray T` yields `lyndonArray T`. -/
theorem nsvOverwrite_inverseSuffixArray {α : Type*} [LinearOrder α] (T : List α) :
    nsvOverwrite (inverseSuffixArray T) = lyndonArray T := by
  rw [nsvOverwrite_eq_laFromIsa, ← lyndonArray_eq_laFromIsa]

end Papers.arxiv_2512_20869
