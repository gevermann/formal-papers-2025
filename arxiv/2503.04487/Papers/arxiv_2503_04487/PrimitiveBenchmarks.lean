module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savinien Kreczman, Sébastien Labbé, Manon
   Stipulanti, "Positionality of Dumont--Thomas numeration systems for integers",
   arXiv:2503.04487, https://arxiv.org/abs/2503.04487. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_04487/README.md.
-/
public import Papers.arxiv_2503_04487.MainResult

import Mathlib.Tactic.FinCases

/-!
# Primitive Specialization and Concrete Positionality Benchmarks

This module formalizes the primitive-substitution specialization of the main positionality
characterization (`IsPrimitiveMorph.letterSetE_eq_nonFinalLetters`,
`IsPrimitiveMorph.isPositionalInt_dtRepInt_iff`, `IsPrimitiveMorph.evalPosInt_dtRepInt_eq`, and
`isPositionalInt_silverMeanPos`) together with all concrete benchmarks from Sections 2.2, 3.1,
and 3.2 (`remarkEmptyESubst`, `phiPhiSqSubst`, `bcaSubst`, `bcdColTwoSubst`, `cursedSubst`, and
`cursedModifiedSubst`), all proved under standard Lean axioms following Kreczman, Labbé, and
Stipulanti (`arXiv:2503.04487`).

## Main declarations

* **Primitive specialization**: `IsPrimitiveMorph.letterSetE_eq_nonFinalLetters`,
  `IsPrimitiveMorph.isPositionalInt_dtRepInt_iff`, `IsPrimitiveMorph.evalPosInt_dtRepInt_eq`,
  `isPositionalInt_silverMeanPos`.
* **Benchmarks**: `remarkEmptyESubst`, `letterSetE_remarkEmptyESubst_one_eq_empty`,
  `phiPhiSqSubst`, `isPositionalInt_phiPhiSqSubst`, `not_isPositionalInt_phiPhiSqSubst_pow_two`,
  `bcaSubst`, `isPositionalInt_bcaSubst`, `bcdColTwoSubst`, `example_bcdColTwoSubst`,
  `cursedSubst`, `not_isPositionalInt_cursedSubst`, `cursedModifiedSubst`,
  `isPositionalInt_cursedModifiedSubst`.

## Source correspondence

Corresponds to `paper-long.tex`:
* `\label{cor: primitive case}` and `\label{tab:DTNS silver mean}`:
  `IsPrimitiveMorph.letterSetE_eq_nonFinalLetters`,
  `IsPrimitiveMorph.isPositionalInt_dtRepInt_iff`,
  `IsPrimitiveMorph.evalPosInt_dtRepInt_eq`, `isPositionalInt_silverMeanPos`.
* `\label{ex: phi and phi-squared}`,
  and Remarks 3.9 and 3.11 (lines 1155–1159, 1336–1342): `remarkEmptyESubst`, `phiPhiSqSubst`,
  `bcaSubst`, `bcdColTwoSubst`, `cursedSubst`, `cursedModifiedSubst`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_04487

/-! ### 1. Primitive Case -/

section PrimitiveCase

/-- For a primitive substitution `μ` and any `j < p`, `letterSetE μ b a p j` coincides with
`nonFinalLetters μ`. -/
theorem IsPrimitiveMorph.letterSetE_eq_nonFinalLetters {A : Type*} {μ : WordMorphism A}
    (hμ : IsSubstitution μ) (hprim : IsPrimitiveMorph μ) (b a : A) {p j : ℕ} (hj : j < p) :
    letterSetE μ b a p j = nonFinalLetters μ := by
  refine Set.Subset.antisymm (letterSetE_subset_nonFinalLetters μ b a p j) ?_
  intro c hc; rw [mem_nonFinalLetters_iff] at hc; obtain ⟨d, x, y, hy, hd⟩ := hc
  obtain ⟨K, hK⟩ := hprim.exists_forall_ge hμ.isNonerasing
  let m := K + 1; have hp : 1 ≤ p := by omega
  have hmp : K + 1 ≤ m * p := by simpa [m, Nat.mul_one] using Nat.mul_le_mul_left m hp
  have hm_pos : 1 ≤ m * p + j := by omega
  have hk_ge : K ≤ m * p + j - 1 := by omega
  obtain ⟨pref_d, suff_d, hd_eq⟩ := List.append_of_mem (hK d a (m * p + j - 1) hk_ge)
  have hpref_ne : pref_d ≠ μ.iterWord a (m * p + j - 1) := fun heq ↦ by
    have hlen := congrArg List.length (heq ▸ hd_eq)
    simp only [List.length_append, List.length_cons] at hlen; omega
  obtain ⟨rest, ⟨hlen_r, hadm_r, heval_r⟩, _⟩ :=
    hμ.existsUnique_letterAdmissible_of_properPrefix (m * p + j - 1) a
      ⟨d :: suff_d, by simpa [List.append_assoc] using hd_eq.symm⟩ hpref_ne
  have hhead_r : admissibleHeadLetter a rest = d := by
    have hpr := admissibleEval_append_singleton_prefix_iterWord μ a rest hadm_r
    rw [heval_r, hlen_r, hd_eq] at hpr
    have hg := hpr.getElem
      (by simp : pref_d.length < (pref_d ++ [admissibleHeadLetter a rest]).length)
    simpa [List.getElem_append_right le_rfl] using hg
  obtain ⟨y₀, ys, hy_eq⟩ := List.exists_cons_of_ne_nil hy
  let p₀ : List A × A := (x ++ [c], y₀)
  refine Or.inl ⟨p₀ :: rest, by simp, ?_, ⟨p₀, rest, x, rfl, rfl⟩, Or.inl ?_⟩
  · have hlen_seq : (p₀ :: rest).length = m * p + j := by simp [hlen_r]; omega
    rw [hlen_seq]; simp [Nat.ModEq, Nat.add_mod]
  · rw [isLetterAdmissible_cons, hhead_r]
    exact ⟨⟨ys, by rw [hd, hy_eq]; simp [p₀, List.append_assoc]⟩, hadm_r⟩

/-- Positionality characterization for primitive substitutions: the Dumont–Thomas complement
numeration system for a primitive substitution `μ` is positional if and only if `c ↦ |μ^ℓ(c)|`
is constant on `nonFinalLetters μ` for every `ℓ : ℕ`, with canonical weights `V ℓ = |μ^ℓ(b)|`
and `U ℓ = |μ^ℓ(c)|` (`c ∈ nonFinalLetters μ`). -/
theorem IsPrimitiveMorph.isPositionalInt_dtRepInt_iff {A : Type*} {μ : WordMorphism A}
    (hμ : IsSubstitution μ) (hprim : IsPrimitiveMorph μ) {b a : A} {p : ℕ} {u : ℤ → A}
    (hu : IsTwoSidedPeriodicPt μ p u) (hseed : IsGrowingSeed μ u b a) {r : ℕ} (hr : r < p) :
    IsPositionalInt (dtRepInt μ hμ b a p u hu hseed r hr) ↔ ∀ ℓ : ℕ, ∀ c ∈ nonFinalLetters μ,
      ∀ d ∈ nonFinalLetters μ, (μ.iterWord c ℓ).length = (μ.iterWord d ℓ).length := by
  rw [Papers.arxiv_2503_04487.isPositionalInt_dtRepInt_iff hμ hu hseed hr]; constructor
  · rintro ⟨hconst, _⟩ ℓ c hc d hd
    let j := (r + p - ℓ % p) % p; have hj_lt : j < p := Nat.mod_lt _ hu.1
    have hE := hprim.letterSetE_eq_nonFinalLetters hμ b a hj_lt
    exact hconst j hj_lt ℓ (modEq_sub_mod hu.1) c (hE.symm ▸ hc) d (hE.symm ▸ hd)
  · intro hconst; refine ⟨fun j hj ℓ _ c hc e he ↦ ?_, fun j _ _ c d hcol _ e he ↦ ?_⟩
    · have hE := hprim.letterSetE_eq_nonFinalLetters hμ b a hj
      exact hconst ℓ c (hE ▸ hc) e (hE ▸ he)
    · obtain ⟨_, x, _, init, _, hx⟩ := hcol
      exact hconst (r - j) c ⟨x, init, [d], List.cons_ne_nil _ _,
        by simpa [List.append_assoc] using hx⟩ e (letterSetE_subset_nonFinalLetters μ b a p j he)

/-- Explicit weight evaluation for a positional primitive Dumont–Thomas numeration system over
`ℤ`. -/
theorem IsPrimitiveMorph.evalPosInt_dtRepInt_eq {A : Type*} {μ : WordMorphism A}
    (hμ : IsSubstitution μ) (hprim : IsPrimitiveMorph μ) {b a : A} {p : ℕ} {u : ℤ → A}
    (hu : IsTwoSidedPeriodicPt μ p u) (hseed : IsGrowingSeed μ u b a) {r : ℕ} (hr : r < p)
    (hconst : ∀ ℓ : ℕ, ∀ c ∈ nonFinalLetters μ, ∀ d ∈ nonFinalLetters μ,
      (μ.iterWord c ℓ).length = (μ.iterWord d ℓ).length)
    {c₀ : A} (hc₀ : c₀ ∈ nonFinalLetters μ) (n : ℤ) :
    evalPosInt (fun ℓ ↦ (μ.iterWord c₀ ℓ).length) (fun ℓ ↦ (μ.iterWord b ℓ).length)
      (dtRepInt μ hμ b a p u hu hseed r hr n) = n := by
  have heq : (fun ℓ ↦ (μ.iterWord c₀ ℓ).length) = mainWeightU μ b a p r := by
    funext ℓ; let j := (r + p - ℓ % p) % p; have hj_lt : j < p := Nat.mod_lt _ hu.1
    have hE_eq := hprim.letterSetE_eq_nonFinalLetters hμ b a hj_lt
    symm; exact mainWeightU_eq_of_mem_letterSetE hr hj_lt (modEq_sub_mod hu.1)
      (fun j' hj' ℓ' _ c hc e he ↦
        let hE' := hprim.letterSetE_eq_nonFinalLetters hμ b a hj'
        hconst ℓ' c (hE' ▸ hc) e (hE' ▸ he)) (hE_eq.symm ▸ hc₀)
  rw [heq]; exact evalPosInt_mainWeight_dtRepInt hμ hu hseed hr
    (fun j hj ℓ _ c hc e he ↦
      let hE' := hprim.letterSetE_eq_nonFinalLetters hμ b a hj
      hconst ℓ c (hE' ▸ hc) e (hE' ▸ he))
    (fun j _ _ c d hcol _ e he ↦ by
      obtain ⟨_, x, _, init, _, hx⟩ := hcol; exact hconst (r - j) c
        ⟨x, init, [d], List.cons_ne_nil _ _, by simpa [List.append_assoc] using hx⟩
        e (letterSetE_subset_nonFinalLetters μ b a p j he)) n

/-- Every Dumont–Thomas complement numeration system for `silverMeanPosSubst` (`0 ↦ 001, 1 ↦ 0`)
and `silverMeanPosPoint` (`r < 2`) is positional over `ℤ`. -/
theorem isPositionalInt_silverMeanPos {r : ℕ} (hr : r < 2) :
    IsPositionalInt (dtRepInt silverMeanPosSubst isSubstitution_silverMeanPosSubst 1 0 2
      silverMeanPosPoint isTwoSidedPeriodicPt_silverMeanPosPoint.1
      isTwoSidedPeriodicPt_silverMeanPosPoint.2 r hr) := by
  rw [isPrimitiveMorph_silverMeanPosSubst.isPositionalInt_dtRepInt_iff
    isSubstitution_silverMeanPosSubst isTwoSidedPeriodicPt_silverMeanPosPoint.1
    isTwoSidedPeriodicPt_silverMeanPosPoint.2 hr]
  intro ℓ c hc d hd
  have hnf : ∀ x ∈ nonFinalLetters silverMeanPosSubst, x = 0 := fun x hx ↦ by
    rw [mem_nonFinalLetters_iff_mem_dropLast] at hx
    obtain ⟨y, hy⟩ := hx; revert hy; fin_cases y <;> fin_cases x <;> decide
  rw [hnf c hc, hnf d hd]

end PrimitiveCase

/-! ### 2. Concrete Section 2.2, Section 3.1, and Section 3.2 Benchmarks -/

section Benchmarks

private lemma headLetter_mem_iterWord {A : Type*} (μ : WordMorphism A) (x : A)
    {seq : List (List A × A)} (hadm : IsLetterAdmissible μ x seq) :
    admissibleHeadLetter x seq ∈ μ.iterWord x seq.length :=
  (admissibleEval_append_singleton_prefix_iterWord μ x seq hadm).mem (by simp)

private lemma isGrowingLetter_of_pow_ge_two {A : Type*} {μ : WordMorphism A}
    (hne : IsNonerasing μ) {k : ℕ} (_hk : 1 ≤ k)
    (h2 : ∀ x : A, 2 ≤ ((μ.pow k).mapLetter x).length) (a : A) : IsGrowingLetter μ a := by
  refine hne.isGrowingLetter_iff.2 fun N ↦ ⟨k * N, ?_⟩
  have hmul : ∀ u : List A, 2 * u.length ≤ ((μ.pow k).expand u).length := fun u ↦ by
    induction u with | nil => simp | cons z zs ih =>
      have hz := h2 z; simp only [WordMorphism.expand_cons, List.length_append,
        List.length_cons]; omega
  have hlen : ∀ m : ℕ, 2 ^ m ≤ (μ.iterWord a (k * m)).length := fun m ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [show k * (m + 1) = k + k * m by ring, iterWord_add]
      exact le_trans (by rw [pow_succ']) ((Nat.mul_le_mul_left 2 ih).trans (hmul _))
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (hlen N)

private lemma length_iterWord_eq_pow_two_of_inv {A : Type*} {μ : WordMorphism A}
    {S : Set A} (h2 : ∀ x ∈ S, (μ.mapLetter x).length = 2 ∧ ∀ y ∈ μ.mapLetter x, y ∈ S)
    {g : A} (hg : g ∈ S) (k : ℕ) :
    (μ.iterWord g k).length = 2 ^ k ∧ ∀ y ∈ μ.iterWord g k, y ∈ S := by
  induction k with | zero => simp [hg] | succ k ih =>
    obtain ⟨hlen, hmem⟩ := ih; rw [WordMorphism.iterWord_succ]
    have hexp : ∀ w : List A, (∀ y ∈ w, y ∈ S) →
        (μ.expand w).length = 2 * w.length ∧ ∀ z ∈ μ.expand w, z ∈ S := fun w hw ↦ by
      induction w with | nil => simp | cons a u iha =>
        obtain ⟨ha_len, ha_mem⟩ := h2 a (hw a List.mem_cons_self)
        obtain ⟨hu_len, hu_mem⟩ := iha (fun y hy ↦ hw y (List.mem_cons_of_mem a hy))
        rw [WordMorphism.expand_cons, List.length_append, List.length_cons, ha_len, hu_len]
        exact ⟨by omega, fun z hz ↦ (List.mem_append.1 hz).elim (ha_mem z) (hu_mem z)⟩
    obtain ⟨hl, hm⟩ := hexp _ hmem; exact ⟨by rw [hl, hlen, pow_succ'], hm⟩

private lemma isGrowingLetter_of_mem_S {A : Type*} {μ : WordMorphism A} (hne : IsNonerasing μ)
    {S : Set A} (hgrow : ∀ g ∈ S, IsGrowingLetter μ g) {k : ℕ} (a : A)
    (hmem : ∃ g ∈ S, g ∈ μ.iterWord a k) : IsGrowingLetter μ a := by
  obtain ⟨g, hgS, hg⟩ := hmem; refine hne.isGrowingLetter_iff.2 fun N ↦ ?_
  obtain ⟨n, hn⟩ := (hgrow g hgS).exists_gt N; refine ⟨n + k, hn.trans_le ?_⟩
  rw [iterWord_add, WordMorphism.iterWord_eq_mapLetter_pow]
  obtain ⟨u, v, huv⟩ := List.append_of_mem hg
  rw [huv, WordMorphism.expand_append, WordMorphism.expand_cons]
  simp only [List.length_append, ← WordMorphism.iterWord_eq_mapLetter_pow]; omega

private lemma mem_dropLast_of_prefix {A : Type*} {c d₀ : A} {init w : List A}
    (h : (init ++ [c]) ++ [d₀] <+: w) : c ∈ w.dropLast := by
  rcases h with ⟨s, hs⟩; have h1 := congrArg List.dropLast hs
  rw [List.append_assoc, List.dropLast_append_of_ne_nil (by simp)] at h1; rw [← h1]
  cases s with | nil => simp | cons _ _ => simp [List.dropLast_cons_cons]

private lemma mem_dropLast_of_adm {A : Type*} {μ : WordMorphism A} {x c : A}
    {p₀ : List A × A} {rest : List (List A × A)} {init : List A}
    (hp₀ : p₀.1 = init ++ [c]) (h : IsLetterAdmissible μ x (p₀ :: rest)) :
    c ∈ (μ.mapLetter (admissibleHeadLetter x rest)).dropLast := by
  have h1 := ((isLetterAdmissible_cons μ x p₀ rest).1 h).1
  rw [hp₀] at h1; exact mem_dropLast_of_prefix h1

private lemma eval_eq_of_not_mem_prefix {A : Type*} {eval p : List A} {x : A}
    (hpref : eval ++ [x] <+: p ++ [x]) (hx : x ∉ p) : eval = p := by
  rcases hpref with ⟨s, hs⟩
  have hlen : eval.length ≤ p.length := by
    have h1 := congrArg List.length hs; simp only [List.length_append, List.length_singleton] at h1
    omega
  rcases Nat.lt_or_eq_of_le hlen with hlt | heq
  · exfalso; have hg := congrArg (·[eval.length]?) hs
    rw [List.getElem?_append_left (by simp), List.getElem?_append_right le_rfl,
      List.getElem?_append_left hlt] at hg
    simp only [Nat.sub_self, List.getElem?_cons_zero] at hg
    exact hx (List.mem_of_getElem? hg.symm)
  · have htake := congrArg (List.take p.length) hs
    rw [List.take_left' rfl, List.append_assoc, ← heq, List.take_left' rfl] at htake; exact htake

private lemma prefix_triple_cases {A : Type*} {init : List A} {c d₀ x y z : A}
    (h : (init ++ [c]) ++ [d₀] <+: [x, y, z]) :
    (init = [] ∧ c = x ∧ d₀ = y) ∨ (init = [x] ∧ c = y ∧ d₀ = z) := by
  rcases h with ⟨s, hs⟩; have hlen := congrArg List.length hs
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  cases init with
  | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at hs
           exact Or.inl ⟨rfl, hs.1, hs.2.1⟩
  | cons u us => cases us with
    | nil => simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
             exact Or.inr ⟨congrArg (· :: []) hs.1, hs.2.1, hs.2.2.1⟩
    | cons _ _ => simp only [List.length_cons] at hlen; omega

private lemma ne_full_of_triple_end {A : Type*} (μ : WordMorphism A) (b c₁ c₂ c₃ : A)
    (rest : List (List A × A)) (p : List A) (hp_eq : μ.iterWord b rest.length = p ++ [b])
    (heval_p : admissibleEval μ rest = p) (hmap : μ.mapLetter b = [c₁, c₂, c₃]) :
    admissibleEval μ (([c₁, c₂], c₃) :: rest) ++ [admissibleHeadLetter b (([c₁, c₂], c₃) :: rest)] =
      μ.iterWord b (([c₁, c₂], c₃) :: rest).length := by
  simp only [admissibleEval_cons, admissibleHeadLetter_cons, heval_p, List.append_assoc,
    List.length_cons]
  rw [WordMorphism.iterWord_succ, hp_eq, WordMorphism.expand_append,
    WordMorphism.expand_singleton, hmap]; simp

/-! #### Benchmark 1: Remark 3.9 (`0 ↦ 1`, `1 ↦ 00`, `p = 2`, `E_1 = ∅`) -/

/-- Substitution `μ : 0 ↦ [1], 1 ↦ [0, 0]` on `Fin 2` exhibiting an empty letter set `E_1`. -/
def remarkEmptyESubst : WordMorphism (Fin 2) := ⟨fun | 0 => [1] | 1 => [0, 0]⟩

private lemma isNonerasing_remarkEmptyESubst : IsNonerasing remarkEmptyESubst := fun a ↦ by
  fin_cases a <;> decide

/-- Every letter is growing for `remarkEmptyESubst`. -/
theorem isGrowingLetter_remarkEmptyESubst (a : Fin 2) : IsGrowingLetter remarkEmptyESubst a :=
  isGrowingLetter_of_pow_ge_two isNonerasing_remarkEmptyESubst (k := 2) (by omega)
    (fun x ↦ by fin_cases x <;> decide) a

/-- `remarkEmptyESubst` is a substitution. -/
theorem isSubstitution_remarkEmptyESubst : IsSubstitution remarkEmptyESubst :=
  ⟨inferInstance, isNonerasing_remarkEmptyESubst, 0, isGrowingLetter_remarkEmptyESubst 0⟩

private lemma iterWord_remarkEmptyESubst_mem (x : Fin 2) (k : ℕ) :
    ∀ z ∈ remarkEmptyESubst.iterWord x k, z = if k % 2 = 0 then x else 1 - x := by
  induction k with | zero => simp | succ k ih =>
    intro z hz; rw [WordMorphism.iterWord_succ, WordMorphism.expand_def, List.mem_flatMap] at hz
    obtain ⟨w, hw, hzw⟩ := hz; have hwk := ih w hw; subst hwk
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp only [hk, ↓reduceIte, hk1, show (1 : ℕ) ≠ 0 by decide] at hzw ⊢
      fin_cases x <;> simp_all [remarkEmptyESubst]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [hk, ↓reduceIte, hk1] at hzw ⊢; fin_cases x <;> simp_all [remarkEmptyESubst]

/-- For `remarkEmptyESubst` with seed `0 | 0` and period `2`, `letterSetE` at level `1` is
empty. -/
theorem letterSetE_remarkEmptyESubst_one_eq_empty : letterSetE remarkEmptyESubst 0 0 2 1 = ∅ := by
  ext c; simp only [Set.mem_empty_iff_false, iff_false, mem_letterSetE_iff, not_or]; constructor
  · rintro ⟨seq, _, hmod, ⟨p₀, rest, init, rfl, hp₀⟩, hadm⟩
    have hrest_even : rest.length % 2 = 0 := by
      have h1 : (rest.length + 1) % 2 = 1 % 2 := hmod; omega
    have hdl : c ∈ (remarkEmptyESubst.mapLetter 0).dropLast := by
      rcases hadm with ha | ⟨hb, _⟩
      · have h0 : admissibleHeadLetter 0 rest = 0 := by
          have hm := headLetter_mem_iterWord _ _ ((isLetterAdmissible_cons _ _ _ _).1 ha).2
          simpa [hrest_even] using iterWord_remarkEmptyESubst_mem 0 rest.length _ hm
        simpa [h0] using mem_dropLast_of_adm hp₀ ha
      · have h0 : admissibleHeadLetter 0 rest = 0 := by
          have hm := headLetter_mem_iterWord _ _ ((isLetterAdmissible_cons _ _ _ _).1 hb).2
          simpa [hrest_even] using iterWord_remarkEmptyESubst_mem 0 rest.length _ hm
        simpa [h0] using mem_dropLast_of_adm hp₀ hb
    rw [show (remarkEmptyESubst.mapLetter 0).dropLast = [] by decide] at hdl; simp at hdl
  · rintro ⟨_, d, ⟨_, x, pref, init, hprev, hx⟩, _⟩
    rw [show remarkEmptyESubst.iterWord 0 0 = [0] from rfl] at hprev
    have hx0 : x = 0 := Option.some.inj (by simpa using (congrArg List.getLast? hprev).symm)
    subst hx0; have hx_len := congrArg List.length hx
    rw [show (remarkEmptyESubst.mapLetter 0).length = 1 by decide] at hx_len; simp at hx_len

/-! #### Benchmark 2: Examples 2.16, 3.2, 3.7, and Remark 3.11 (`a↦ccd, b↦cd, c↦ab, d↦a`) -/

/-- Substitution `μ : 0 ↦ [2, 2, 3], 1 ↦ [2, 3], 2 ↦ [0, 1], 3 ↦ [0]` on `Fin 4`
(`0=a, 1=b, 2=c, 3=d`) intertwining the Fibonacci and squared-Fibonacci substitutions. -/
def phiPhiSqSubst : WordMorphism (Fin 4) :=
  ⟨fun | 0 => [2, 2, 3] | 1 => [2, 3] | 2 => [0, 1] | 3 => [0]⟩

private lemma isNonerasing_phiPhiSqSubst : IsNonerasing phiPhiSqSubst := fun a ↦ by
  fin_cases a <;> decide

/-- Every letter is growing for `phiPhiSqSubst`. -/
theorem isGrowingLetter_phiPhiSqSubst (a : Fin 4) : IsGrowingLetter phiPhiSqSubst a :=
  isGrowingLetter_of_pow_ge_two isNonerasing_phiPhiSqSubst (k := 2) (by omega)
    (fun x ↦ by fin_cases x <;> decide) a

/-- `phiPhiSqSubst` is a substitution. -/
theorem isSubstitution_phiPhiSqSubst : IsSubstitution phiPhiSqSubst :=
  ⟨inferInstance, isNonerasing_phiPhiSqSubst, 0, isGrowingLetter_phiPhiSqSubst 0⟩

/-- Existence of a two-sided periodic point of period `2` and seed `0 | 0` for `phiPhiSqSubst`. -/
theorem exists_phiPhiSqPoint : ∃ u : ℤ → Fin 4,
    IsTwoSidedPeriodicPt phiPhiSqSubst 2 u ∧ IsGrowingSeed phiPhiSqSubst u 0 0 :=
  exists_twoSidedPeriodicPt isNonerasing_phiPhiSqSubst (isGrowingLetter_phiPhiSqSubst 0)
    (isGrowingLetter_phiPhiSqSubst 0) (by decide)
    (by decide : [0] <:+ phiPhiSqSubst.iterWord 0 2)
    (by decide : [0] <+: phiPhiSqSubst.iterWord 0 2)

/-- Two-sided periodic point `u` of `phiPhiSqSubst` with period `2` and seed `0 | 0`. -/
noncomputable def phiPhiSqPoint : ℤ → Fin 4 := Classical.choose exists_phiPhiSqPoint

/-- `phiPhiSqPoint` is two-sided periodic of period `2` with growing seed `0 | 0`. -/
theorem isTwoSidedPeriodicPt_phiPhiSqPoint :
    IsTwoSidedPeriodicPt phiPhiSqSubst 2 phiPhiSqPoint ∧
      IsGrowingSeed phiPhiSqSubst phiPhiSqPoint 0 0 := Classical.choose_spec exists_phiPhiSqPoint

private lemma iterWord_phiPhiSqSubst_mem (k : ℕ) :
    ∀ z ∈ phiPhiSqSubst.iterWord 0 k, if k % 2 = 0 then z = 0 ∨ z = 1 else z = 2 ∨ z = 3 := by
  induction k with | zero => simp | succ k ih =>
    intro z hz; rw [WordMorphism.iterWord_succ, WordMorphism.expand_def, List.mem_flatMap] at hz
    obtain ⟨w, hw, hzw⟩ := hz; have hw' := ih w hw
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp only [hk, ↓reduceIte] at hw'; simp only [hk1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rcases hw' with rfl | rfl <;> simp_all [phiPhiSqSubst]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [hk, ↓reduceIte] at hw'; simp only [hk1, ↓reduceIte]
      rcases hw' with rfl | rfl <;> simp_all [phiPhiSqSubst]

/-- For `phiPhiSqSubst` with seed `0 | 0` and period `2`, `letterSetE ... 0 = {0}`. -/
theorem letterSetE_phiPhiSqSubst_zero : letterSetE phiPhiSqSubst 0 0 2 0 = {0} := by
  ext c; rw [Set.mem_singleton_iff]; constructor
  · rintro (⟨seq, _, hmod, ⟨p₀, rest, init, rfl, hp₀⟩, hadm⟩ | ⟨_, d, ⟨hpos, _⟩, _⟩)
    · have hrest_odd : rest.length % 2 = 1 := by
        have h1 : (rest.length + 1) % 2 = 0 % 2 := hmod; omega
      have hdl : ∃ x, (x = 2 ∨ x = 3) ∧ c ∈ (phiPhiSqSubst.mapLetter x).dropLast := by
        rcases hadm with ha | ⟨hb, _⟩
        · have hm := headLetter_mem_iterWord _ _ ((isLetterAdmissible_cons _ _ _ _).1 ha).2
          have hx := iterWord_phiPhiSqSubst_mem rest.length _ hm
          exact ⟨_, by simpa [hrest_odd] using hx, mem_dropLast_of_adm hp₀ ha⟩
        · have hm := headLetter_mem_iterWord _ _ ((isLetterAdmissible_cons _ _ _ _).1 hb).2
          have hx := iterWord_phiPhiSqSubst_mem rest.length _ hm
          exact ⟨_, by simpa [hrest_odd] using hx, mem_dropLast_of_adm hp₀ hb⟩
      rcases hdl with ⟨x, rfl | rfl, hc⟩ <;> simp_all [phiPhiSqSubst]
    · omega
  · rintro rfl; exact Or.inl ⟨[([0], 1), ([], 2)], by decide, by decide,
      ⟨([0], 1), [([], 2)], [], rfl, rfl⟩, Or.inl (by simp [phiPhiSqSubst])⟩

/-- For `phiPhiSqSubst` with seed `0 | 0` and period `2`, `letterSetE ... 1 = {2}`. -/
theorem letterSetE_phiPhiSqSubst_one : letterSetE phiPhiSqSubst 0 0 2 1 = {2} := by
  ext c; rw [Set.mem_singleton_iff]; constructor
  · rintro (⟨seq, _, hmod, ⟨p₀, rest, init, rfl, hp₀⟩, hadm⟩ |
      ⟨_, d, ⟨_, x, pref, init, hprev, hx⟩, _⟩)
    · have hrest_even : rest.length % 2 = 0 := by
        have h1 : (rest.length + 1) % 2 = 1 % 2 := hmod; omega
      have hdl : ∃ x, (x = 0 ∨ x = 1) ∧ c ∈ (phiPhiSqSubst.mapLetter x).dropLast := by
        rcases hadm with ha | ⟨hb, _⟩
        · have hm := headLetter_mem_iterWord _ _ ((isLetterAdmissible_cons _ _ _ _).1 ha).2
          have hx := iterWord_phiPhiSqSubst_mem rest.length _ hm
          exact ⟨_, by simpa [hrest_even] using hx, mem_dropLast_of_adm hp₀ ha⟩
        · have hm := headLetter_mem_iterWord _ _ ((isLetterAdmissible_cons _ _ _ _).1 hb).2
          have hx := iterWord_phiPhiSqSubst_mem rest.length _ hm
          exact ⟨_, by simpa [hrest_even] using hx, mem_dropLast_of_adm hp₀ hb⟩
      rcases hdl with ⟨x, rfl | rfl, hc⟩ <;> simp_all [phiPhiSqSubst]
    · rw [show phiPhiSqSubst.iterWord 0 0 = [0] from rfl] at hprev
      have hx0 : x = 0 := Option.some.inj (by simpa using (congrArg List.getLast? hprev).symm)
      subst hx0
      have hmem_dl := mem_dropLast_of_prefix ⟨[], by simpa [List.append_assoc] using hx.symm⟩
      rw [show (phiPhiSqSubst.mapLetter 0).dropLast = [2, 2] by decide] at hmem_dl; simp_all
  · rintro rfl; exact Or.inl ⟨[([2], 2)], by decide, by decide, ⟨([2], 2), [], [], rfl, rfl⟩,
      Or.inl (by simp [phiPhiSqSubst])⟩

/-- `phiPhiSqSubst` with seed `0 | 0` and period `2` is positional for BOTH `r = 0` and `r = 1`. -/
theorem isPositionalInt_phiPhiSqSubst {r : ℕ} (hr : r < 2) :
    IsPositionalInt (dtRepInt phiPhiSqSubst isSubstitution_phiPhiSqSubst 0 0 2
      phiPhiSqPoint isTwoSidedPeriodicPt_phiPhiSqPoint.1
      isTwoSidedPeriodicPt_phiPhiSqPoint.2 r hr) := by
  rw [isPositionalInt_dtRepInt_iff isSubstitution_phiPhiSqSubst
    isTwoSidedPeriodicPt_phiPhiSqPoint.1 isTwoSidedPeriodicPt_phiPhiSqPoint.2 hr]
  refine ⟨fun j hj ℓ _ c hc e he ↦ ?_, fun j hj _ c d hcol _ e he ↦ ?_⟩
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [letterSetE_phiPhiSqSubst_zero] at hc he; rw [hc, he]
    · rw [letterSetE_phiPhiSqSubst_one] at hc he; rw [hc, he]
  · obtain ⟨hj_pos, x, pref, init, hprev, hx⟩ := hcol; obtain rfl : j = 1 := by omega
    rw [show phiPhiSqSubst.iterWord 0 0 = [0] from rfl] at hprev
    have hx0 : x = 0 := Option.some.inj (by simpa using (congrArg List.getLast? hprev).symm)
    subst hx0
    have hmem_dl := mem_dropLast_of_prefix ⟨[], by simpa [List.append_assoc] using hx.symm⟩
    rw [show (phiPhiSqSubst.mapLetter 0).dropLast = [2, 2] by decide] at hmem_dl
    have hc2 : c = 2 := by simp_all
    rw [letterSetE_phiPhiSqSubst_one] at he; rw [hc2, he]

/-- Existence of a two-sided fixed point with seed `0 | 0` for `phiPhiSqSubst.pow 2`. -/
theorem exists_phiPhiSqSqPoint : ∃ u : ℤ → Fin 4,
    IsTwoSidedPeriodicPt (phiPhiSqSubst.pow 2) 1 u ∧ IsGrowingSeed (phiPhiSqSubst.pow 2) u 0 0 :=
  exists_twoSidedPeriodicPt (isNonerasing_phiPhiSqSubst.pow 2)
    ((isGrowingLetter_phiPhiSqSubst 0).pow (by decide))
    ((isGrowingLetter_phiPhiSqSubst 0).pow (by decide)) le_rfl
    (by decide : [0] <:+ (phiPhiSqSubst.pow 2).iterWord 0 1)
    (by decide : [0] <+: (phiPhiSqSubst.pow 2).iterWord 0 1)

/-- Two-sided fixed point of `phiPhiSqSubst.pow 2` with seed `0 | 0`. -/
noncomputable def phiPhiSqSqPoint : ℤ → Fin 4 := Classical.choose exists_phiPhiSqSqPoint

/-- `phiPhiSqSqPoint` is two-sided periodic of period `1` with growing seed `0 | 0`. -/
theorem isTwoSidedPeriodicPt_phiPhiSqSqPoint :
    IsTwoSidedPeriodicPt (phiPhiSqSubst.pow 2) 1 phiPhiSqSqPoint ∧
      IsGrowingSeed (phiPhiSqSubst.pow 2) phiPhiSqSqPoint 0 0 :=
  Classical.choose_spec exists_phiPhiSqSqPoint

/-- Squaring `phiPhiSqSubst` loses positionality (`p = 1, r = 0`). -/
theorem not_isPositionalInt_phiPhiSqSubst_pow_two :
    ¬ IsPositionalInt (dtRepInt (phiPhiSqSubst.pow 2) (isSubstitution_phiPhiSqSubst.pow (by decide))
      0 0 1 phiPhiSqSqPoint isTwoSidedPeriodicPt_phiPhiSqSqPoint.1
      isTwoSidedPeriodicPt_phiPhiSqSqPoint.2 0 zero_lt_one) := by
  rw [isPositionalInt_dtRepInt_iff (isSubstitution_phiPhiSqSubst.pow (by decide))
    isTwoSidedPeriodicPt_phiPhiSqSqPoint.1 isTwoSidedPeriodicPt_phiPhiSqSqPoint.2 zero_lt_one]
  rintro ⟨hconst, _⟩
  have h0 : (0 : Fin 4) ∈ letterSetE (phiPhiSqSubst.pow 2) 0 0 1 0 :=
    Or.inl ⟨[([0], 1)], by decide, by decide, ⟨([0], 1), [], [], rfl, rfl⟩,
      Or.inl (by rw [isLetterAdmissible_cons]; exact ⟨by decide, isLetterAdmissible_nil _ _⟩)⟩
  have h1 : (1 : Fin 4) ∈ letterSetE (phiPhiSqSubst.pow 2) 0 0 1 0 :=
    Or.inl ⟨[([0, 1], 0)], by decide, by decide, ⟨([0, 1], 0), [], [0], rfl, rfl⟩,
      Or.inl (by rw [isLetterAdmissible_cons]; exact ⟨by decide, isLetterAdmissible_nil _ _⟩)⟩
  have heq := hconst 0 zero_lt_one 1 (by decide) 0 h0 1 h1
  rw [show ((phiPhiSqSubst.pow 2).iterWord 0 1).length = 5 by decide,
    show ((phiPhiSqSubst.pow 2).iterWord 1 1).length = 3 by decide] at heq; cases heq

/-! #### Benchmark 3: Example 3.3 (`a↦bca, b↦bb, c↦b`, seed `a|b`, `p = 1, r = 0`) -/

/-- Substitution `μ : 0 ↦ [1, 2, 0], 1 ↦ [1, 1], 2 ↦ [1]` on `Fin 3` (`0=a, 1=b, 2=c`). -/
def bcaSubst : WordMorphism (Fin 3) := ⟨fun | 0 => [1, 2, 0] | 1 => [1, 1] | 2 => [1]⟩

private lemma isNonerasing_bcaSubst : IsNonerasing bcaSubst := fun a ↦ by fin_cases a <;> decide

private lemma bcaSubst_inv_one (k : ℕ) :
    (bcaSubst.iterWord 1 k).length = 2 ^ k ∧ ∀ y ∈ bcaSubst.iterWord 1 k, y = 1 := by
  simpa using length_iterWord_eq_pow_two_of_inv (S := ({1} : Set (Fin 3)))
    (fun x hx ↦ by subst hx; exact ⟨rfl, fun y hy ↦ by simp_all [bcaSubst]⟩) rfl k

/-- Every letter is growing for `bcaSubst`. -/
theorem isGrowingLetter_bcaSubst (a : Fin 3) : IsGrowingLetter bcaSubst a :=
  isGrowingLetter_of_mem_S isNonerasing_bcaSubst (S := ({1} : Set (Fin 3)))
    (fun g hg ↦ by subst hg; exact isNonerasing_bcaSubst.isGrowingLetter_iff.2 fun N ↦
      ⟨N, by rw [(bcaSubst_inv_one N).1]; exact Nat.lt_two_pow_self⟩)
    (k := 1) a (by fin_cases a <;> exact ⟨1, rfl, by decide⟩)

/-- `bcaSubst` is a substitution. -/
theorem isSubstitution_bcaSubst : IsSubstitution bcaSubst :=
  ⟨inferInstance, isNonerasing_bcaSubst, 0, isGrowingLetter_bcaSubst 0⟩

/-- Existence of a two-sided fixed point of seed `0 | 1` for `bcaSubst`. -/
theorem exists_bcaPoint : ∃ u : ℤ → Fin 3,
    IsTwoSidedPeriodicPt bcaSubst 1 u ∧ IsGrowingSeed bcaSubst u 0 1 :=
  exists_twoSidedPeriodicPt isNonerasing_bcaSubst (isGrowingLetter_bcaSubst 0)
    (isGrowingLetter_bcaSubst 1) le_rfl
    (by decide : [0] <:+ bcaSubst.iterWord 0 1) (by decide : [1] <+: bcaSubst.iterWord 1 1)

/-- Two-sided fixed point `u` of `bcaSubst` with seed `0 | 1`. -/
noncomputable def bcaPoint : ℤ → Fin 3 := Classical.choose exists_bcaPoint

/-- `bcaPoint` is two-sided periodic of period `1` with growing seed `0 | 1`. -/
theorem isTwoSidedPeriodicPt_bcaPoint :
    IsTwoSidedPeriodicPt bcaSubst 1 bcaPoint ∧ IsGrowingSeed bcaSubst bcaPoint 0 1 :=
  Classical.choose_spec exists_bcaPoint

private lemma iterWord_bcaSubst_zero (k : ℕ) :
    ∃ p : List (Fin 3), bcaSubst.iterWord 0 k = p ++ [0] ∧ (0 : Fin 3) ∉ p := by
  induction k with | zero => exact ⟨[], rfl, List.not_mem_nil⟩ | succ k ih =>
    obtain ⟨p, hp, h0⟩ := ih; refine ⟨bcaSubst.expand p ++ [1, 2], ?_, ?_⟩
    · rw [WordMorphism.iterWord_succ, hp, WordMorphism.expand_append, WordMorphism.expand_singleton]
      simp [bcaSubst, List.append_assoc]
    · intro hmem; rcases List.mem_append.1 hmem with h1 | h2
      · rw [WordMorphism.expand_def, List.mem_flatMap] at h1; obtain ⟨y, hy, hy0⟩ := h1
        have hy_ne : y ≠ 0 := fun h ↦ h0 (h ▸ hy); fin_cases y <;> simp_all [bcaSubst]
      · simp at h2

/-- For `bcaSubst` with seed `0 | 1` and period `1`, `letterSetE bcaSubst 0 1 1 0 = {1}`. -/
theorem letterSetE_bcaSubst_zero : letterSetE bcaSubst 0 1 1 0 = {1} := by
  ext c; rw [Set.mem_singleton_iff]; constructor
  · rintro (⟨seq, _, _, ⟨p₀, rest, init, rfl, hp₀⟩, hadm⟩ | ⟨_, d, ⟨h1, _⟩, _⟩)
    · rcases hadm with ha | ⟨hb, hne_full⟩
      · have hhead := (bcaSubst_inv_one rest.length).2 _
          (headLetter_mem_iterWord _ _ ((isLetterAdmissible_cons _ _ _ _).1 ha).2)
        have hdl := mem_dropLast_of_adm hp₀ ha
        rw [hhead, show (bcaSubst.mapLetter 1).dropLast = [1] by decide] at hdl; simpa using hdl
      · obtain ⟨hb_pref, hb_rest⟩ := (isLetterAdmissible_cons _ _ _ _).1 hb
        obtain ⟨p, hp_eq, hp0⟩ := iterWord_bcaSubst_zero rest.length
        have hhead_mem := headLetter_mem_iterWord bcaSubst 0 hb_rest; rw [hp_eq] at hhead_mem
        rcases List.mem_append.1 hhead_mem with hm | hm
        · have hx_ne : admissibleHeadLetter 0 rest ≠ 0 := fun h ↦ hp0 (h ▸ hm)
          have hdl := mem_dropLast_of_adm hp₀ hb
          generalize hx : admissibleHeadLetter 0 rest = x at *; fin_cases x <;> simp_all [bcaSubst]
        · have hm0 : admissibleHeadLetter 0 rest = 0 := by simpa using hm
          have heval_p : admissibleEval bcaSubst rest = p := by
            have hpr := admissibleEval_append_singleton_prefix_iterWord bcaSubst 0 rest hb_rest
            rw [hm0, hp_eq] at hpr; exact eval_eq_of_not_mem_prefix hpr hp0
          obtain ⟨m₀, d₀⟩ := p₀; dsimp only at hp₀; subst hp₀
          rw [hm0, show bcaSubst.mapLetter 0 = [1, 2, 0] from rfl] at hb_pref
          rcases prefix_triple_cases hb_pref with ⟨_, rfl, _⟩ | ⟨rfl, rfl, rfl⟩
          · rfl
          · exact absurd (ne_full_of_triple_end bcaSubst 0 1 2 0 rest p hp_eq heval_p rfl) hne_full
    · exact absurd h1 (by decide)
  · rintro rfl; exact Or.inl ⟨[([1], 1)], by decide, by decide, ⟨([1], 1), [], [], rfl, rfl⟩,
      Or.inl (by simp [bcaSubst])⟩

/-- The Dumont–Thomas system for `bcaSubst` (`a↦bca, b↦bb, c↦b`, seed `a|b`, `p = 1, r = 0`) is
positional. -/
theorem isPositionalInt_bcaSubst :
    IsPositionalInt (dtRepInt bcaSubst isSubstitution_bcaSubst 0 1 1 bcaPoint
      isTwoSidedPeriodicPt_bcaPoint.1 isTwoSidedPeriodicPt_bcaPoint.2 0 zero_lt_one) := by
  rw [isPositionalInt_dtRepInt_iff isSubstitution_bcaSubst isTwoSidedPeriodicPt_bcaPoint.1
    isTwoSidedPeriodicPt_bcaPoint.2 zero_lt_one]
  refine ⟨fun j hj ℓ _ c hc e he ↦ ?_, fun j hj _ _ _ ⟨h1, _⟩ _ _ _ ↦ by omega⟩
  rcases (by omega : j = 0) with rfl; rw [letterSetE_bcaSubst_zero] at hc he; rw [hc, he]

/-! #### Benchmark 4: Example 3.7 (`a↦bcd, d↦ba, b↦bb, c↦b`, seed `a|b`, `p = 2, r = 0`) -/

/-- Substitution `μ : 0 ↦ [2, 3, 1], 1 ↦ [2, 0], 2 ↦ [2, 2], 3 ↦ [2]` on `Fin 4`
(`0=a, 1=d, 2=b, 3=c`). -/
def bcdColTwoSubst : WordMorphism (Fin 4) :=
  ⟨fun | 0 => [2, 3, 1] | 1 => [2, 0] | 2 => [2, 2] | 3 => [2]⟩

private lemma isNonerasing_bcdColTwoSubst : IsNonerasing bcdColTwoSubst := fun a ↦ by
  fin_cases a <;> decide

private lemma bcdColTwoSubst_inv_two (k : ℕ) :
    (bcdColTwoSubst.iterWord 2 k).length = 2 ^ k ∧ ∀ y ∈ bcdColTwoSubst.iterWord 2 k, y = 2 := by
  simpa using length_iterWord_eq_pow_two_of_inv (S := ({2} : Set (Fin 4)))
    (fun x hx ↦ by subst hx; exact ⟨rfl, fun y hy ↦ by simp_all [bcdColTwoSubst]⟩) rfl k

/-- Every letter is growing for `bcdColTwoSubst`. -/
theorem isGrowingLetter_bcdColTwoSubst (a : Fin 4) : IsGrowingLetter bcdColTwoSubst a :=
  isGrowingLetter_of_mem_S isNonerasing_bcdColTwoSubst (S := ({2} : Set (Fin 4)))
    (fun g hg ↦ by subst hg; exact isNonerasing_bcdColTwoSubst.isGrowingLetter_iff.2 fun N ↦
      ⟨N, by rw [(bcdColTwoSubst_inv_two N).1]; exact Nat.lt_two_pow_self⟩)
    (k := 1) a (by fin_cases a <;> exact ⟨2, rfl, by decide⟩)

/-- `bcdColTwoSubst` is a substitution. -/
theorem isSubstitution_bcdColTwoSubst : IsSubstitution bcdColTwoSubst :=
  ⟨inferInstance, isNonerasing_bcdColTwoSubst, 0, isGrowingLetter_bcdColTwoSubst 0⟩

/-- Existence of a two-sided periodic point of period `2` and seed `0 | 2` for `bcdColTwoSubst`. -/
theorem exists_bcdColTwoPoint : ∃ u : ℤ → Fin 4,
    IsTwoSidedPeriodicPt bcdColTwoSubst 2 u ∧ IsGrowingSeed bcdColTwoSubst u 0 2 :=
  exists_twoSidedPeriodicPt isNonerasing_bcdColTwoSubst (isGrowingLetter_bcdColTwoSubst 0)
    (isGrowingLetter_bcdColTwoSubst 2) (by decide)
    (by decide : [0] <:+ bcdColTwoSubst.iterWord 0 2)
    (by decide : [2] <+: bcdColTwoSubst.iterWord 2 2)

/-- Two-sided periodic point `u` of `bcdColTwoSubst` with period `2` and seed `0 | 2`. -/
noncomputable def bcdColTwoPoint : ℤ → Fin 4 := Classical.choose exists_bcdColTwoPoint

/-- `bcdColTwoPoint` is two-sided periodic of period `2` with growing seed `0 | 2`. -/
theorem isTwoSidedPeriodicPt_bcdColTwoPoint :
    IsTwoSidedPeriodicPt bcdColTwoSubst 2 bcdColTwoPoint ∧
      IsGrowingSeed bcdColTwoSubst bcdColTwoPoint 0 2 := Classical.choose_spec exists_bcdColTwoPoint

private lemma iterWord_bcdColTwoSubst_even (m : ℕ) :
    ∃ p : List (Fin 4), bcdColTwoSubst.iterWord 0 (2 * m) = p ++ [0] ∧ ∀ x ∈ p, x = 2 := by
  induction m with | zero => exact ⟨[], rfl, fun _ h ↦ by simp at h⟩ | succ m ih =>
    obtain ⟨p, hp, h2⟩ := ih
    refine ⟨(bcdColTwoSubst.pow 2).expand p ++ [2, 2, 2, 2], ?_, ?_⟩
    · rw [show 2 * (m + 1) = 2 + 2 * m by omega, iterWord_add, hp, WordMorphism.expand_append,
        WordMorphism.expand_singleton, ← WordMorphism.iterWord_eq_mapLetter_pow,
        show bcdColTwoSubst.iterWord 0 2 = [2, 2, 2, 2, 0] from rfl]; simp [List.append_assoc]
    · intro x hx; rcases List.mem_append.1 hx with h1 | h3
      · rw [WordMorphism.expand_def, List.mem_flatMap] at h1
        obtain ⟨y, hy, hyx⟩ := h1; rw [h2 y hy] at hyx
        rw [show (bcdColTwoSubst.pow 2).mapLetter 2 = [2, 2, 2, 2] from rfl] at hyx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hyx
        rcases hyx with rfl | rfl | rfl | rfl <;> rfl
      · simp at h3; omega

/-- For `bcdColTwoSubst` with seed `0 | 2`, `p = 2`, and `r = 0`, letter `3` (`c`) is not in
`baseLetterSetE` at `j = 1`, belongs to `letterSetE` at `j = 1` via column `-2`, and `dtRepInt`
is not positional. -/
theorem example_bcdColTwoSubst :
    (3 : Fin 4) ∉ baseLetterSetE bcdColTwoSubst 0 2 2 1 ∧
    (3 : Fin 4) ∈ letterSetE bcdColTwoSubst 0 2 2 1 ∧
    ¬ IsPositionalInt (dtRepInt bcdColTwoSubst isSubstitution_bcdColTwoSubst 0 2 2
      bcdColTwoPoint isTwoSidedPeriodicPt_bcdColTwoPoint.1
      isTwoSidedPeriodicPt_bcdColTwoPoint.2 0 (by decide)) := by
  have hnot_base : (3 : Fin 4) ∉ baseLetterSetE bcdColTwoSubst 0 2 2 1 := by
    rintro ⟨seq, _, hmod, ⟨p₀, rest, init, rfl, hp₀⟩, hadm⟩
    rcases hadm with ha | ⟨hb, hne_full⟩
    · have hhead := (bcdColTwoSubst_inv_two rest.length).2 _
        (headLetter_mem_iterWord _ _ ((isLetterAdmissible_cons _ _ _ _).1 ha).2)
      have hdl := mem_dropLast_of_adm hp₀ ha
      rw [hhead, show (bcdColTwoSubst.mapLetter 2).dropLast = [2] by decide] at hdl; simp at hdl
    · obtain ⟨hb_pref, hb_rest⟩ := (isLetterAdmissible_cons _ _ _ _).1 hb
      have hrest_even : rest.length % 2 = 0 := by
        have h1 : (rest.length + 1) % 2 = 1 % 2 := hmod; omega
      obtain ⟨p, hp_eq, hp2⟩ := iterWord_bcdColTwoSubst_even (rest.length / 2)
      rw [show 2 * (rest.length / 2) = rest.length by omega] at hp_eq
      have hhead_mem := headLetter_mem_iterWord bcdColTwoSubst 0 hb_rest; rw [hp_eq] at hhead_mem
      have hp0 : (0 : Fin 4) ∉ p := fun h ↦ by have := hp2 0 h; omega
      rcases List.mem_append.1 hhead_mem with hm | hm
      · have hx2 : admissibleHeadLetter 0 rest = 2 := hp2 _ hm
        have hdl := mem_dropLast_of_adm hp₀ hb
        rw [hx2, show (bcdColTwoSubst.mapLetter 2).dropLast = [2] by decide] at hdl; simp at hdl
      · have hm0 : admissibleHeadLetter 0 rest = 0 := by simpa using hm
        have heval_p : admissibleEval bcdColTwoSubst rest = p := by
          have hpr := admissibleEval_append_singleton_prefix_iterWord bcdColTwoSubst 0 rest hb_rest
          rw [hm0, hp_eq] at hpr; exact eval_eq_of_not_mem_prefix hpr hp0
        obtain ⟨m₀, d₀⟩ := p₀; dsimp only at hp₀; subst hp₀
        rw [hm0, show bcdColTwoSubst.mapLetter 0 = [2, 3, 1] from rfl] at hb_pref
        rcases prefix_triple_cases hb_pref with ⟨_, hc, _⟩ | ⟨rfl, _, rfl⟩
        · simp at hc
        · exact hne_full (ne_full_of_triple_end bcdColTwoSubst 0 2 3 1 rest p hp_eq heval_p rfl)
  have hmem_E : (3 : Fin 4) ∈ letterSetE bcdColTwoSubst 0 2 2 1 :=
    Or.inr ⟨by decide, 1, ⟨le_rfl, 0, [], [2], rfl, rfl⟩, by decide⟩
  have h2_E : (2 : Fin 4) ∈ letterSetE bcdColTwoSubst 0 2 2 1 :=
    Or.inl ⟨[([2], 2)], by decide, by decide, ⟨([2], 2), [], [], rfl, rfl⟩,
      Or.inl (by simp [bcdColTwoSubst])⟩
  refine ⟨hnot_base, hmem_E, ?_⟩
  rw [isPositionalInt_dtRepInt_iff isSubstitution_bcdColTwoSubst
    isTwoSidedPeriodicPt_bcdColTwoPoint.1 isTwoSidedPeriodicPt_bcdColTwoPoint.2 (by decide)]
  rintro ⟨hconst, _⟩
  have heq := hconst 1 (by decide) 1 (by decide) 2 h2_E 3 hmem_E
  rw [show (bcdColTwoSubst.iterWord 2 1).length = 2 by decide,
    show (bcdColTwoSubst.iterWord 3 1).length = 1 by decide] at heq; cases heq

/-! #### Benchmark 5: Example 3.4 (`cursedSubst` and `cursedModifiedSubst`, `p = 3, r = 2`) -/

/-- Eight-letter non-positional substitution `cursedSubst` (`0=a1, 1=a2, 2=a3, 3=b, 4=c, 5=d,
6=e, 7=f`). -/
def cursedSubst : WordMorphism (Fin 8) :=
  ⟨fun | 0 => [3, 4, 1] | 1 => [2] | 2 => [0] | 3 => [5, 5] | 4 => [5, 5, 6]
       | 5 => [7, 7] | 6 => [7, 7, 7, 7] | 7 => [3, 3]⟩

/-- Modified eight-letter positional substitution `cursedModifiedSubst` (`4 ↦ [5, 6]`). -/
def cursedModifiedSubst : WordMorphism (Fin 8) :=
  ⟨fun | 0 => [3, 4, 1] | 1 => [2] | 2 => [0] | 3 => [5, 5] | 4 => [5, 6]
       | 5 => [7, 7] | 6 => [7, 7, 7, 7] | 7 => [3, 3]⟩

private lemma isNonerasing_cursedSubst : IsNonerasing cursedSubst := fun a ↦ by
  fin_cases a <;> decide

private lemma isNonerasing_cursedModifiedSubst : IsNonerasing cursedModifiedSubst := fun a ↦ by
  fin_cases a <;> decide

private lemma inv_357_cursed (k : ℕ) : ∀ g ∈ ({3, 5, 7} : Set (Fin 8)),
    (cursedSubst.iterWord g k).length = 2 ^ k ∧
      ∀ y ∈ cursedSubst.iterWord g k, y ∈ ({3, 5, 7} : Set (Fin 8)) := fun _ hg ↦
  length_iterWord_eq_pow_two_of_inv (S := ({3, 5, 7} : Set (Fin 8)))
    (fun x hx ↦ by
      rcases hx with rfl | rfl | rfl <;> exact ⟨rfl, fun y hy ↦ by simp_all [cursedSubst]⟩) hg k

private lemma inv_357_cursedModified (k : ℕ) : ∀ g ∈ ({3, 5, 7} : Set (Fin 8)),
    (cursedModifiedSubst.iterWord g k).length = 2 ^ k ∧
      ∀ y ∈ cursedModifiedSubst.iterWord g k, y ∈ ({3, 5, 7} : Set (Fin 8)) := fun _ hg ↦
  length_iterWord_eq_pow_two_of_inv (S := ({3, 5, 7} : Set (Fin 8)))
    (fun x hx ↦ by
      rcases hx with rfl | rfl | rfl <;>
        exact ⟨rfl, fun y hy ↦ by simp_all [cursedModifiedSubst]⟩) hg k

/-- Every letter is growing for `cursedSubst`. -/
theorem isGrowingLetter_cursedSubst (a : Fin 8) : IsGrowingLetter cursedSubst a :=
  isGrowingLetter_of_mem_S isNonerasing_cursedSubst (S := ({3, 5, 7} : Set (Fin 8)))
    (fun g hg ↦ isNonerasing_cursedSubst.isGrowingLetter_iff.2 fun N ↦
      ⟨N, by rw [(inv_357_cursed N g hg).1]; exact Nat.lt_two_pow_self⟩) (k := 3) a
    (by fin_cases a <;> first | exact ⟨3, by simp, by decide⟩ | exact ⟨5, by simp, by decide⟩ |
      exact ⟨7, by simp, by decide⟩)

/-- `cursedSubst` is a substitution. -/
theorem isSubstitution_cursedSubst : IsSubstitution cursedSubst :=
  ⟨inferInstance, isNonerasing_cursedSubst, 0, isGrowingLetter_cursedSubst 0⟩

/-- Every letter is growing for `cursedModifiedSubst`. -/
theorem isGrowingLetter_cursedModifiedSubst (a : Fin 8) :
    IsGrowingLetter cursedModifiedSubst a :=
  isGrowingLetter_of_mem_S isNonerasing_cursedModifiedSubst (S := ({3, 5, 7} : Set (Fin 8)))
    (fun g hg ↦ isNonerasing_cursedModifiedSubst.isGrowingLetter_iff.2 fun N ↦
      ⟨N, by rw [(inv_357_cursedModified N g hg).1]; exact Nat.lt_two_pow_self⟩) (k := 3) a
    (by fin_cases a <;> first | exact ⟨3, by simp, by decide⟩ | exact ⟨5, by simp, by decide⟩ |
      exact ⟨7, by simp, by decide⟩)

/-- `cursedModifiedSubst` is a substitution. -/
theorem isSubstitution_cursedModifiedSubst : IsSubstitution cursedModifiedSubst :=
  ⟨inferInstance, isNonerasing_cursedModifiedSubst, 0, isGrowingLetter_cursedModifiedSubst 0⟩

/-- Existence of a two-sided periodic point (`p = 3`, seed `0 | 3`) for `cursedSubst`. -/
theorem exists_cursedPoint : ∃ u : ℤ → Fin 8,
    IsTwoSidedPeriodicPt cursedSubst 3 u ∧ IsGrowingSeed cursedSubst u 0 3 :=
  exists_twoSidedPeriodicPt isNonerasing_cursedSubst (isGrowingLetter_cursedSubst 0)
    (isGrowingLetter_cursedSubst 3) (by decide)
    (by decide : [0] <:+ cursedSubst.iterWord 0 3) (by decide : [3] <+: cursedSubst.iterWord 3 3)

/-- Two-sided periodic point (`p = 3`, seed `0 | 3`) for `cursedSubst`. -/
noncomputable def cursedPoint : ℤ → Fin 8 := Classical.choose exists_cursedPoint

/-- Specification of `cursedPoint`. -/
theorem isTwoSidedPeriodicPt_cursedPoint :
    IsTwoSidedPeriodicPt cursedSubst 3 cursedPoint ∧ IsGrowingSeed cursedSubst cursedPoint 0 3 :=
  Classical.choose_spec exists_cursedPoint

/-- Existence of a two-sided periodic point (`p = 3`, seed `0 | 3`) for `cursedModifiedSubst`. -/
theorem exists_cursedModifiedPoint : ∃ u : ℤ → Fin 8,
    IsTwoSidedPeriodicPt cursedModifiedSubst 3 u ∧ IsGrowingSeed cursedModifiedSubst u 0 3 :=
  exists_twoSidedPeriodicPt isNonerasing_cursedModifiedSubst
    (isGrowingLetter_cursedModifiedSubst 0) (isGrowingLetter_cursedModifiedSubst 3) (by decide)
    (by decide : [0] <:+ cursedModifiedSubst.iterWord 0 3)
    (by decide : [3] <+: cursedModifiedSubst.iterWord 3 3)

/-- Two-sided periodic point (`p = 3`, seed `0 | 3`) for `cursedModifiedSubst`. -/
noncomputable def cursedModifiedPoint : ℤ → Fin 8 := Classical.choose exists_cursedModifiedPoint

/-- Specification of `cursedModifiedPoint`. -/
theorem isTwoSidedPeriodicPt_cursedModifiedPoint :
    IsTwoSidedPeriodicPt cursedModifiedSubst 3 cursedModifiedPoint ∧
      IsGrowingSeed cursedModifiedSubst cursedModifiedPoint 0 3 :=
  Classical.choose_spec exists_cursedModifiedPoint

/-- `cursedSubst` fails `SatisfiesConditionC` at `p = 3, r = 2` and is NOT positional. -/
theorem not_isPositionalInt_cursedSubst :
    ¬ SatisfiesConditionC cursedSubst 0 3 3 2 ∧
    ¬ IsPositionalInt (dtRepInt cursedSubst isSubstitution_cursedSubst 0 3 3 cursedPoint
      isTwoSidedPeriodicPt_cursedPoint.1 isTwoSidedPeriodicPt_cursedPoint.2 2 (by decide)) := by
  have hnotC : ¬ SatisfiesConditionC cursedSubst 0 3 3 2 := by
    intro hC
    have h5_E : (5 : Fin 8) ∈ letterSetE cursedSubst 0 3 3 1 :=
      Or.inl ⟨[([5], 5)], by decide, by decide, ⟨([5], 5), [], [], rfl, rfl⟩,
        Or.inl (by simp [cursedSubst])⟩
    have heq := hC 1 (by decide) (by decide) 4 1 ⟨le_rfl, 0, [], [3], rfl, rfl⟩ (by decide) 5 h5_E
    rw [show (cursedSubst.iterWord 4 (2 - 1)).length = 3 by decide,
      show (cursedSubst.iterWord 5 (2 - 1)).length = 2 by decide] at heq; cases heq
  refine ⟨hnotC, ?_⟩
  rw [isPositionalInt_dtRepInt_iff isSubstitution_cursedSubst isTwoSidedPeriodicPt_cursedPoint.1
    isTwoSidedPeriodicPt_cursedPoint.2 (by decide)]
  exact fun ⟨_, hC⟩ ↦ hnotC hC

private lemma iterWord_cursedModifiedSubst_zero (k : ℕ) :
    (k % 3 = 0 → ∃ p, cursedModifiedSubst.iterWord 0 k = p ++ [0] ∧
      ∀ x ∈ p, x ∈ ({3, 5, 7} : Set (Fin 8))) ∧
    (k % 3 = 1 → ∃ p, cursedModifiedSubst.iterWord 0 k = p ++ [4, 1] ∧
      ∀ x ∈ p, x ∈ ({3, 5, 7} : Set (Fin 8))) ∧
    (k % 3 = 2 → ∃ p, cursedModifiedSubst.iterWord 0 k = p ++ [6, 2] ∧
      ∀ x ∈ p, x ∈ ({3, 5, 7} : Set (Fin 8))) := by
  have hexp : ∀ p : List (Fin 8), (∀ x ∈ p, x ∈ ({3, 5, 7} : Set (Fin 8))) →
      ∀ z ∈ cursedModifiedSubst.expand p, z ∈ ({3, 5, 7} : Set (Fin 8)) := fun p hp z hz ↦ by
    rw [WordMorphism.expand_def, List.mem_flatMap] at hz; obtain ⟨y, hy, hyz⟩ := hz
    rcases hp y hy with rfl | rfl | rfl <;> simp_all [cursedModifiedSubst]
  induction k with
  | zero => exact ⟨fun _ ↦ ⟨[], rfl, fun _ h ↦ by simp at h⟩, fun h ↦ by omega, fun h ↦ by omega⟩
  | succ k ih =>
    refine ⟨fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_⟩
    · obtain ⟨p, hp, hp_mem⟩ := ih.2.2 (by omega)
      refine ⟨cursedModifiedSubst.expand p ++ [7, 7, 7, 7], ?_, fun z hz ↦ ?_⟩
      · rw [WordMorphism.iterWord_succ, hp, WordMorphism.expand_append]
        simp [cursedModifiedSubst, List.append_assoc]
      · rcases List.mem_append.1 hz with hz1 | hz2
        · exact hexp p hp_mem z hz1
        · simp at hz2; simp [hz2]
    · obtain ⟨p, hp, hp_mem⟩ := ih.1 (by omega)
      refine ⟨cursedModifiedSubst.expand p ++ [3], ?_, fun z hz ↦ ?_⟩
      · rw [WordMorphism.iterWord_succ, hp, WordMorphism.expand_append]
        simp [cursedModifiedSubst, List.append_assoc]
      · rcases List.mem_append.1 hz with hz1 | hz2
        · exact hexp p hp_mem z hz1
        · simp at hz2; simp [hz2]
    · obtain ⟨p, hp, hp_mem⟩ := ih.2.1 (by omega)
      refine ⟨cursedModifiedSubst.expand p ++ [5], ?_, fun z hz ↦ ?_⟩
      · rw [WordMorphism.iterWord_succ, hp, WordMorphism.expand_append]
        simp [cursedModifiedSubst, List.append_assoc]
      · rcases List.mem_append.1 hz with hz1 | hz2
        · exact hexp p hp_mem z hz1
        · simp at hz2; simp [hz2]

private lemma letterSetE_cursedModifiedSubst_subset {j : ℕ} (hj : j < 3) :
    letterSetE cursedModifiedSubst 0 3 3 j ⊆ ({3, 5, 7} : Set (Fin 8)) := by
  intro c hc
  rcases hc with ⟨seq, _, _, ⟨p₀, rest, init, rfl, hp₀⟩, hadm⟩ | ⟨_, d, hcol, hd_gt⟩
  · rcases hadm with ha | ⟨hb, hne_full⟩
    · have hhead := (inv_357_cursedModified rest.length 3 (by simp)).2 _
        (headLetter_mem_iterWord _ _ ((isLetterAdmissible_cons _ _ _ _).1 ha).2)
      have hdl := mem_dropLast_of_adm hp₀ ha
      rcases hhead with hx | hx | hx <;> rw [hx] at hdl <;> simp_all [cursedModifiedSubst]
    · obtain ⟨hb_pref, hb_rest⟩ := (isLetterAdmissible_cons _ _ _ _).1 hb
      have hhead_mem := headLetter_mem_iterWord cursedModifiedSubst 0 hb_rest
      have hdl := mem_dropLast_of_adm hp₀ hb
      have hmod3 : rest.length % 3 = 0 ∨ rest.length % 3 = 1 ∨ rest.length % 3 = 2 := by
        have hlt := Nat.mod_lt rest.length (by decide : 0 < 3); omega
      rcases hmod3 with hm | hm | hm
      · obtain ⟨p, hp_eq, hp_mem⟩ := (iterWord_cursedModifiedSubst_zero rest.length).1 hm
        rw [hp_eq] at hhead_mem; rcases List.mem_append.1 hhead_mem with h1 | h2
        · rcases hp_mem _ h1 with hx | hx | hx <;> rw [hx] at hdl <;>
            simp_all [cursedModifiedSubst]
        · have hm0 : admissibleHeadLetter 0 rest = 0 := by simpa using h2
          have hp0 : (0 : Fin 8) ∉ p := fun h ↦ by
            rcases hp_mem 0 h with h3 | h5 | h7 <;> simp at *
          have heval_p : admissibleEval cursedModifiedSubst rest = p := by
            have hpr := admissibleEval_append_singleton_prefix_iterWord cursedModifiedSubst 0 rest
              hb_rest
            rw [hm0, hp_eq] at hpr; exact eval_eq_of_not_mem_prefix hpr hp0
          obtain ⟨m₀, d₀⟩ := p₀; dsimp only at hp₀; subst hp₀
          rw [hm0, show cursedModifiedSubst.mapLetter 0 = [3, 4, 1] from rfl] at hb_pref
          rcases prefix_triple_cases hb_pref with ⟨_, rfl, _⟩ | ⟨rfl, rfl, rfl⟩
          · simp
          · exact absurd
              (ne_full_of_triple_end cursedModifiedSubst 0 3 4 1 rest p hp_eq heval_p rfl) hne_full
      · obtain ⟨p, hp_eq, hp_mem⟩ := (iterWord_cursedModifiedSubst_zero rest.length).2.1 hm
        rw [hp_eq] at hhead_mem; rcases List.mem_append.1 hhead_mem with h1 | h2
        · rcases hp_mem _ h1 with hx | hx | hx <;> rw [hx] at hdl <;>
            simp_all [cursedModifiedSubst]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with hx | hx <;> rw [hx] at hdl <;> simp_all [cursedModifiedSubst]
      · obtain ⟨p, hp_eq, hp_mem⟩ := (iterWord_cursedModifiedSubst_zero rest.length).2.2 hm
        rw [hp_eq] at hhead_mem; rcases List.mem_append.1 hhead_mem with h1 | h2
        · rcases hp_mem _ h1 with hx | hx | hx <;> rw [hx] at hdl <;>
            simp_all [cursedModifiedSubst]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with hx | hx <;> rw [hx] at hdl <;> simp_all [cursedModifiedSubst]
  · obtain ⟨hj_pos, x, pref, init, hprev, hx⟩ := hcol
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    · rw [show cursedModifiedSubst.iterWord 0 0 = [0] from rfl] at hprev
      have hx0 : x = 0 := Option.some.inj (by simpa using (congrArg List.getLast? hprev).symm)
      subst hx0; rw [show cursedModifiedSubst.mapLetter 0 = [3, 4, 1] from rfl] at hx
      have hd1 : d = 1 := Option.some.inj (by simpa using (congrArg List.getLast? hx).symm)
      subst hd1; exact absurd hd_gt (by decide)
    · rw [show cursedModifiedSubst.iterWord 0 1 = [3, 4, 1] from rfl] at hprev
      have hx1 : x = 1 := Option.some.inj (by simpa using (congrArg List.getLast? hprev).symm)
      subst hx1; have hx_len := congrArg List.length hx
      rw [show (cursedModifiedSubst.mapLetter 1).length = 1 by decide] at hx_len; simp at hx_len

/-- `cursedModifiedSubst` (`4 ↦ [5, 6]`) satisfies `SatisfiesConditionC` at `p = 3, r = 2` and IS
positional. -/
theorem isPositionalInt_cursedModifiedSubst :
    SatisfiesConditionC cursedModifiedSubst 0 3 3 2 ∧
    IsPositionalInt (dtRepInt cursedModifiedSubst isSubstitution_cursedModifiedSubst 0 3 3
      cursedModifiedPoint isTwoSidedPeriodicPt_cursedModifiedPoint.1
      isTwoSidedPeriodicPt_cursedModifiedPoint.2 2 (by decide)) := by
  have hC : SatisfiesConditionC cursedModifiedSubst 0 3 3 2 := by
    intro j hj _ c d ⟨hj_pos, x, pref, init, hprev, hx⟩ _ e he
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    · rw [show cursedModifiedSubst.iterWord 0 0 = [0] from rfl] at hprev
      have hx0 : x = 0 := Option.some.inj (by simpa using (congrArg List.getLast? hprev).symm)
      subst hx0
      have hc4 : c = 4 := by
        have h1 := congrArg List.dropLast hx
        rw [show init ++ [c, d] = (init ++ [c]) ++ [d] by simp, List.dropLast_concat,
          show cursedModifiedSubst.mapLetter 0 = [3, 4, 1] from rfl] at h1
        have h2 := congrArg List.getLast? h1.symm; simpa using h2
      subst hc4
      have hlen_e := (inv_357_cursedModified 1 e
        (letterSetE_cursedModifiedSubst_subset (by decide : 1 < 3) he)).1
      rw [show (cursedModifiedSubst.iterWord 4 (2 - 1)).length = 2 by decide, hlen_e]; rfl
    · rw [show cursedModifiedSubst.iterWord 0 1 = [3, 4, 1] from rfl] at hprev
      have hx1 : x = 1 := Option.some.inj (by simpa using (congrArg List.getLast? hprev).symm)
      subst hx1; have hx_len := congrArg List.length hx
      rw [show (cursedModifiedSubst.mapLetter 1).length = 1 by decide] at hx_len; simp at hx_len
  refine ⟨hC, ?_⟩
  rw [isPositionalInt_dtRepInt_iff isSubstitution_cursedModifiedSubst
    isTwoSidedPeriodicPt_cursedModifiedPoint.1 isTwoSidedPeriodicPt_cursedModifiedPoint.2
    (by decide)]
  refine ⟨fun j hj ℓ _ c hc e he ↦ ?_, hC⟩
  rw [(inv_357_cursedModified ℓ c (letterSetE_cursedModifiedSubst_subset hj hc)).1,
    (inv_357_cursedModified ℓ e (letterSetE_cursedModifiedSubst_subset hj he)).1]

end Benchmarks

end Papers.arxiv_2503_04487
