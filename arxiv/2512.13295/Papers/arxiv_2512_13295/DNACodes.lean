module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divya Acharya, Prasanna Poojary, Vadiraja
   Bhatta G. R, "Reversible and Reversible-Complement Double Cyclic Codes over F4+vF4 and its
   Application to DNA Codes", arXiv:2512.13295v1, https://arxiv.org/abs/2512.13295v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.DNACode.Basic
public import Papers.arxiv_2512_13295.RDoubleCyclic

/-!
# DNA Double Cyclic Codes over F₄ + vF₄: Reversibility and Reverse-Complement

Formalization of Section 5 of Acharya, Poojary, and Bhatta G. R on DNA double
cyclic codes over `F4v = F₄ + vF₄`:

1. The four-letter DNA alphabet `DNABase` (`InformationTheory.Coding.Nucleotide`), the bijection
   `dnaBaseF4Equiv` with `F4 = {0, 1, γ, γ + 1}`, the Watson–Crick complement `wccBase`, the
   16-element DNA double-pair space `DNADoublePair`, and the explicit Gray-map bijection
   `psiEquiv : F4v ≃ DNADoublePair` reproducing every entry of Table 1 (`psiEquiv_table`).
2. The injective DNA encoding `thetaMap : (Fin m → F4v) × (Fin n → F4v) → DNADoubleWord m n`
   into `S_{D_4}^{2m} × S_{D_4}^{2n}`, the ring complement `rComplement` (`rComplement r = r + 1`)
   reproducing Table 2 (`rComplement_table`), single-length and double-length reversal, complement,
   and reverse-complement predicates, and the DNA complementation identity
   `thetaMap_doubleComplement`.
3. Componentwise reversibility theorem for `F4v`-double cyclic codes
   (`isReversibleRDoubleCode_idempotentCombine_iff`) and the concrete length-`(2, 2)` reversible
   `F4v`-double cyclic code construction (`example_reversible_rDoubleCyclic_two_two`).
4. Complement identities (`rComplement_add_self`, `rComplement_add`, `doubleComplement_add_self`,
   `doubleComplement_add`), the necessary and sufficient characterization of reversible-complement
   `F4v`-double cyclic codes (`isReversibleComplementRDoubleCode_iff`), and the reversible and
   reverse-complement DNA double code theorems for symmetric idempotent combinations
   (`isReversibleDNADoubleCode_idempotentCombine_self`,
   `isDNADoubleCode_idempotentCombine_self`).

## Main declarations

* `Papers.arxiv_2512_13295.DNABase`, `Papers.arxiv_2512_13295.card_dnaBase`,
  `Papers.arxiv_2512_13295.wccBase`, `Papers.arxiv_2512_13295.dnaBaseF4Equiv`,
  `Papers.arxiv_2512_13295.f4ToDNABase`, `Papers.arxiv_2512_13295.DNADoublePair`,
  `Papers.arxiv_2512_13295.psiEquiv`, `Papers.arxiv_2512_13295.psiEquiv_table`,
  `Papers.arxiv_2512_13295.psiEquiv_rComplement`.
* `Papers.arxiv_2512_13295.DNADoubleWord`, `Papers.arxiv_2512_13295.thetaEquiv`,
  `Papers.arxiv_2512_13295.thetaMap`, `Papers.arxiv_2512_13295.thetaMap_injective`,
  `Papers.arxiv_2512_13295.thetaMap_doubleComplement`,
  `Papers.arxiv_2512_13295.rComplement`, `Papers.arxiv_2512_13295.rComplement_eq_add_one`,
  `Papers.arxiv_2512_13295.rComplement_table`.
* `Papers.arxiv_2512_13295.rWordComplement`,
  `Papers.arxiv_2512_13295.rWordRevComplement`,
  `Papers.arxiv_2512_13295.IsReversibleRCode`,
  `Papers.arxiv_2512_13295.IsComplementRCode`,
  `Papers.arxiv_2512_13295.IsReversibleComplementRCode`,
  `Papers.arxiv_2512_13295.isReversibleComplementRCode_iff`.
* `Papers.arxiv_2512_13295.IsReversibleRDoubleCode`,
  `Papers.arxiv_2512_13295.IsComplementRDoubleCode`,
  `Papers.arxiv_2512_13295.IsReversibleComplementRDoubleCode`,
  `Papers.arxiv_2512_13295.dnaReverse`, `Papers.arxiv_2512_13295.dnaComplement`,
  `Papers.arxiv_2512_13295.dnaRevComplement`,
  `Papers.arxiv_2512_13295.dnaRevComplement_eq_dnaComplement_dnaReverse`,
  `Papers.arxiv_2512_13295.IsReversibleDNADoubleCode`,
  `Papers.arxiv_2512_13295.IsDNADoubleCode`.
* `Papers.arxiv_2512_13295.isReversibleRDoubleCode_idempotentCombine_iff`,
  `Papers.arxiv_2512_13295.example_reversible_rDoubleCyclic_two_two`,
  `Papers.arxiv_2512_13295.rComplement_add_self`,
  `Papers.arxiv_2512_13295.rComplement_add`,
  `Papers.arxiv_2512_13295.doubleComplement_add_self`,
  `Papers.arxiv_2512_13295.doubleComplement_add`,
  `Papers.arxiv_2512_13295.isReversibleComplementRDoubleCode_iff`,
  `Papers.arxiv_2512_13295.isReversibleDNADoubleCode_idempotentCombine_self`,
  `Papers.arxiv_2512_13295.isDNADoubleCode_idempotentCombine_self`,
  `Papers.arxiv_2512_13295.example_reversibleComplement_rDoubleCyclic_two_two`.

## Source correspondence

* `DNA_Codes.tex`:
  `\label{Sec5}`, `\label{thm8}`.
-/

public section

namespace Papers.arxiv_2512_13295

open CodingTheory Finset Polynomial TauCeti
open scoped Papers.arxiv_2512_13295

/-! ### DNA alphabet `S_{D_4}`, double pairs `S_{D_{16}}`, and Gray bijection `ψ` -/

/-- The four-letter DNA nucleotide alphabet `S_{D_4} = {A, T, G, C}`, reusing the canonical
`InformationTheory.Coding.Nucleotide`. -/
abbrev DNABase : Type := InformationTheory.Coding.Nucleotide

/-- The DNA alphabet `DNABase` has cardinality `4`. -/
theorem card_dnaBase : Fintype.card DNABase = 4 :=
  InformationTheory.Coding.Nucleotide.card_eq

/-- Watson–Crick complement on DNA nucleotides: `A ↔ T` and `C ↔ G`. -/
abbrev wccBase : DNABase → DNABase := InformationTheory.Coding.Nucleotide.compl

/-- Watson–Crick complement of adenine is thymine. -/
theorem wccBase_A : wccBase .A = .T := InformationTheory.Coding.Nucleotide.compl_A

/-- Watson–Crick complement of thymine is adenine. -/
theorem wccBase_T : wccBase .T = .A := InformationTheory.Coding.Nucleotide.compl_T

/-- Watson–Crick complement of cytosine is guanine. -/
theorem wccBase_C : wccBase .C = .G := InformationTheory.Coding.Nucleotide.compl_C

/-- Watson–Crick complement of guanine is cytosine. -/
theorem wccBase_G : wccBase .G = .C := InformationTheory.Coding.Nucleotide.compl_G

/-- Watson–Crick complement is an involution on `DNABase`. -/
theorem wccBase_wccBase (b : DNABase) : wccBase (wccBase b) = b :=
  InformationTheory.Coding.Nucleotide.compl_compl b

/-- Identification of `DNABase` with `F4`: `A ↦ 0`, `T ↦ 1`, `C ↦ γ`, `G ↦ γ + 1`. -/
@[expose] noncomputable def dnaBaseToF4 : DNABase → F4
  | .A => 0
  | .T => 1
  | .C => gamma
  | .G => gamma + 1

@[simp] theorem dnaBaseToF4_A : dnaBaseToF4 .A = 0 := rfl
@[simp] theorem dnaBaseToF4_T : dnaBaseToF4 .T = 1 := rfl
@[simp] theorem dnaBaseToF4_C : dnaBaseToF4 .C = gamma := rfl
@[simp] theorem dnaBaseToF4_G : dnaBaseToF4 .G = gamma + 1 := rfl

/-- `dnaBaseToF4` is a bijection between `DNABase` and `F4`. -/
theorem dnaBaseToF4_bijective : Function.Bijective dnaBaseToF4 := by
  refine ⟨fun b₁ b₂ h ↦ ?_, fun x ↦ ?_⟩
  · cases b₁ <;> cases b₂
    all_goals simp only [dnaBaseToF4_A, dnaBaseToF4_T, dnaBaseToF4_C, dnaBaseToF4_G] at h
    all_goals first
      | rfl
      | exact absurd h zero_ne_one
      | exact absurd h.symm zero_ne_one
      | exact absurd h gamma_ne_zero.symm
      | exact absurd h gamma_ne_zero
      | exact absurd h gamma_add_one_ne_zero.symm
      | exact absurd h gamma_add_one_ne_zero
      | exact absurd h gamma_ne_one.symm
      | exact absurd h gamma_ne_one
      | exact absurd h gamma_add_one_ne_one.symm
      | exact absurd h gamma_add_one_ne_one
      | exact absurd h gamma_add_one_ne_gamma.symm
      | exact absurd h gamma_add_one_ne_gamma
  · rcases eq_f4_cases x with rfl | rfl | rfl | rfl
    · exact ⟨.A, rfl⟩
    · exact ⟨.T, rfl⟩
    · exact ⟨.C, rfl⟩
    · exact ⟨.G, rfl⟩

/-- Explicit equivalence `DNABase ≃ F4` matching `A, T, C, G` with `0, 1, γ, γ + 1`. -/
noncomputable def dnaBaseF4Equiv : DNABase ≃ F4 :=
  Equiv.ofBijective dnaBaseToF4 dnaBaseToF4_bijective

/-- Inverse map `F4 → DNABase` sending `0 ↦ A`, `1 ↦ T`, `γ ↦ C`, `γ + 1 ↦ G`. -/
noncomputable abbrev f4ToDNABase : F4 → DNABase := dnaBaseF4Equiv.symm

@[simp]
theorem f4ToDNABase_zero : f4ToDNABase 0 = .A :=
  dnaBaseF4Equiv.symm_apply_eq.mpr rfl

@[simp]
theorem f4ToDNABase_one : f4ToDNABase 1 = .T :=
  dnaBaseF4Equiv.symm_apply_eq.mpr rfl

@[simp]
theorem f4ToDNABase_gamma : f4ToDNABase gamma = .C :=
  dnaBaseF4Equiv.symm_apply_eq.mpr rfl

@[simp]
theorem f4ToDNABase_gamma_add_one : f4ToDNABase (gamma + 1) = .G :=
  dnaBaseF4Equiv.symm_apply_eq.mpr rfl

/-- Under `dnaBaseToF4`, Watson–Crick complement corresponds to adding `1` in `F4`. -/
theorem dnaBaseToF4_wccBase (b : DNABase) :
    dnaBaseToF4 (wccBase b) = dnaBaseToF4 b + 1 := by
  cases b <;> simp [add_assoc, CharTwo.add_self_eq_zero]

/-- Under `f4ToDNABase`, adding `1` in `F4` corresponds to Watson–Crick complement. -/
theorem wccBase_f4ToDNABase (x : F4) :
    wccBase (f4ToDNABase x) = f4ToDNABase (x + 1) := by
  apply dnaBaseF4Equiv.injective
  change dnaBaseToF4 (wccBase (dnaBaseF4Equiv.symm x)) =
    dnaBaseF4Equiv (dnaBaseF4Equiv.symm (x + 1))
  rw [dnaBaseToF4_wccBase, Equiv.apply_symm_apply]
  change dnaBaseF4Equiv (dnaBaseF4Equiv.symm x) + 1 = x + 1
  rw [Equiv.apply_symm_apply]

/-- The 16-element set `S_{D_{16}}` of DNA double pairs. -/
abbrev DNADoublePair : Type := DNABase × DNABase

/-- `DNADoublePair` has cardinality `16`. -/
theorem card_dnaDoublePair : Fintype.card DNADoublePair = 16 := by
  rw [Fintype.card_prod, card_dnaBase]

/-- The Gray-induced bijection `ψ : F4v ≃ DNADoublePair` sending `r ∈ F4v` to the DNA double pair
corresponding to its Gray image `grayEquiv r ∈ F4 × F4`. -/
@[expose] noncomputable def psiEquiv : F4v ≃ DNADoublePair :=
  grayEquiv.toEquiv.trans (dnaBaseF4Equiv.symm.prodCongr dnaBaseF4Equiv.symm)

/-- Evaluation formula for `psiEquiv`. -/
theorem psiEquiv_apply (r : F4v) :
    psiEquiv r = (f4ToDNABase (grayEquiv r).1, f4ToDNABase (grayEquiv r).2) := (rfl)

/-- Verification of all 16 entries of Table 1, matching each
element of `F4v = F₄ + vF₄` with its Gray image and DNA double pair in `S_{D_{16}}`. -/
theorem psiEquiv_table :
    psiEquiv 0 = (.A, .A) ∧
      psiEquiv 1 = (.T, .T) ∧
      psiEquiv gammaV = (.C, .C) ∧
      psiEquiv (1 + gammaV) = (.G, .G) ∧
      psiEquiv vElem = (.T, .A) ∧
      psiEquiv (1 + vElem) = (.A, .T) ∧
      psiEquiv (vElem + gammaV) = (.G, .C) ∧
      psiEquiv (1 + vElem + gammaV) = (.C, .G) ∧
      psiEquiv (vElem * gammaV) = (.C, .A) ∧
      psiEquiv (1 + vElem * gammaV) = (.G, .T) ∧
      psiEquiv (gammaV + vElem * gammaV) = (.A, .C) ∧
      psiEquiv (1 + gammaV + vElem * gammaV) = (.T, .G) ∧
      psiEquiv (vElem + vElem * gammaV) = (.G, .A) ∧
      psiEquiv (1 + vElem + vElem * gammaV) = (.C, .T) ∧
      psiEquiv (gammaV + vElem + vElem * gammaV) = (.T, .C) ∧
      psiEquiv (1 + gammaV + vElem + vElem * gammaV) = (.A, .G) := by
  have h2 : (2 : F4) = 0 := CharTwo.two_eq_zero
  have hg : grayEquiv gammaV = (gamma, gamma) := by
    rw [← mkF4v_gamma_zero, grayEquiv_mkF4v, add_zero]
  have h1g : grayEquiv (1 + gammaV) = (gamma + 1, gamma + 1) := by
    rw [map_add, map_one, hg]; ext <;> simp [add_comm]
  have hvg : grayEquiv (vElem + gammaV) = (gamma + 1, gamma) := by
    rw [map_add, grayEquiv_vElem, hg]; ext <;> simp [add_comm]
  have h1vg : grayEquiv (1 + vElem + gammaV) = (gamma, gamma + 1) := by
    rw [map_add, map_add, map_one, grayEquiv_vElem, hg]
    ext <;> simp [CharTwo.add_self_eq_zero, add_comm]
  have hv_g : grayEquiv (vElem * gammaV) = (gamma, 0) := by
    rw [map_mul, grayEquiv_vElem, hg]; ext <;> simp
  have h1_vg : grayEquiv (1 + vElem * gammaV) = (gamma + 1, 1) := by
    rw [map_add, map_one, hv_g]; ext <;> simp [add_comm]
  have hg_vg : grayEquiv (gammaV + vElem * gammaV) = (0, gamma) := by
    rw [map_add, hg, hv_g]; ext
    · simp only [Prod.fst_add]; linear_combination gamma * h2
    · simp
  have h1g_vg : grayEquiv (1 + gammaV + vElem * gammaV) = (1, gamma + 1) := by
    rw [map_add, h1g, hv_g]; ext
    · simp only [Prod.fst_add]; linear_combination gamma * h2
    · simp
  have hv_vg : grayEquiv (vElem + vElem * gammaV) = (gamma + 1, 0) := by
    rw [map_add, grayEquiv_vElem, hv_g]; ext <;> simp [add_comm]
  have h1v_vg : grayEquiv (1 + vElem + vElem * gammaV) = (gamma, 1) := by
    rw [map_add, grayEquiv_one_add_vElem, hv_g]; ext <;> simp
  have hgv_vg : grayEquiv (gammaV + vElem + vElem * gammaV) = (1, gamma) := by
    rw [map_add, add_comm gammaV vElem, hvg, hv_g]; ext
    · simp only [Prod.fst_add]; linear_combination gamma * h2
    · simp
  have h1gv_vg : grayEquiv (1 + gammaV + vElem + vElem * gammaV) = (0, gamma + 1) := by
    rw [map_add, add_assoc 1 gammaV vElem, add_comm gammaV vElem, ← add_assoc, h1vg, hv_g]
    ext <;> simp [CharTwo.add_self_eq_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [psiEquiv_apply, map_zero, map_one, grayEquiv_vElem,
    grayEquiv_one_add_vElem, hg, h1g, hvg, h1vg, hv_g, h1_vg, hg_vg, h1g_vg, hv_vg, h1v_vg,
    hgv_vg, h1gv_vg, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one,
    f4ToDNABase_zero, f4ToDNABase_one, f4ToDNABase_gamma, f4ToDNABase_gamma_add_one]

/-! ### Encoding map `θ`, ring complement, and DNA reversibility / WCC predicates -/

/-- The DNA double-strand codeword space `S_{D_4}^{2m} × S_{D_4}^{2n}`, reusing the canonical
`InformationTheory.Coding.DNAWord`. -/
abbrev DNADoubleWord (m n : ℕ) : Type :=
  InformationTheory.Coding.DNAWord (2 * m) × InformationTheory.Coding.DNAWord (2 * n)

/-- Canonical flattening equivalence `(Fin k → DNADoublePair) ≃ (Fin (2 * k) → DNABase)`. -/
@[expose] def flattenDNAPairs (k : ℕ) : (Fin k → DNADoublePair) ≃ (Fin (2 * k) → DNABase) where
  toFun w i :=
    if (i : ℕ) % 2 = 0 then (w ⟨(i : ℕ) / 2, by omega⟩).1
    else (w ⟨(i : ℕ) / 2, by omega⟩).2
  invFun f j := (f ⟨2 * (j : ℕ), by omega⟩, f ⟨2 * (j : ℕ) + 1, by omega⟩)
  left_inv w := funext fun j ↦ by
    have hdiv : (2 * (j : ℕ) + 1) / 2 = (j : ℕ) := by omega
    ext <;> simp [hdiv]
  right_inv f := funext fun i ↦ by
    dsimp only
    split_ifs with h
    · congr 1; exact Fin.ext (by dsimp only; omega)
    · congr 1; exact Fin.ext (by dsimp only; omega)

/-- Evaluation formula for `flattenDNAPairs k`. -/
@[simp, grind =]
theorem flattenDNAPairs_apply (k : ℕ) (w : Fin k → DNADoublePair) (i : Fin (2 * k)) :
    flattenDNAPairs k w i =
      if (i : ℕ) % 2 = 0 then (w ⟨(i : ℕ) / 2, by omega⟩).1
      else (w ⟨(i : ℕ) / 2, by omega⟩).2 := rfl

/-- Inverse evaluation formula for `flattenDNAPairs k`. -/
@[simp, grind =]
theorem flattenDNAPairs_symm_apply (k : ℕ) (f : Fin (2 * k) → DNABase) (j : Fin k) :
    (flattenDNAPairs k).symm f j =
      (f ⟨2 * (j : ℕ), by omega⟩, f ⟨2 * (j : ℕ) + 1, by omega⟩) := rfl

/-- The bijection `θ : (Fin m → F4v) × (Fin n → F4v) ≃ DNADoubleWord m n` mapping each `F4v`
entry to its DNA double pair under `psiEquiv`. -/
@[expose] noncomputable def thetaEquiv (m n : ℕ) :
    ((Fin m → F4v) × (Fin n → F4v)) ≃ DNADoubleWord m n :=
  ((Equiv.piCongrRight fun _ ↦ psiEquiv).trans (flattenDNAPairs m)).prodCongr
    ((Equiv.piCongrRight fun _ ↦ psiEquiv).trans (flattenDNAPairs n))

/-- The DNA encoding map `θ : (Fin m → F4v) × (Fin n → F4v) → DNADoubleWord m n`. -/
@[expose] noncomputable def thetaMap (m n : ℕ) (w : (Fin m → F4v) × (Fin n → F4v)) :
    DNADoubleWord m n :=
  thetaEquiv m n w

/-- Defining equation for `thetaMap`. -/
theorem thetaMap_def (m n : ℕ) (w : (Fin m → F4v) × (Fin n → F4v)) :
    thetaMap m n w = thetaEquiv m n w := (rfl)

/-- The DNA encoding map `thetaMap m n` is injective. -/
theorem thetaMap_injective (m n : ℕ) : Function.Injective (thetaMap m n) :=
  (thetaEquiv m n).injective

/-- The DNA code `θ(C) ⊆ S_{D_4}^{2m} × S_{D_4}^{2n}` associated with an `F4v`-double code `C`. -/
noncomputable def thetaCode {m n : ℕ} (C : RDoubleLinearCode m n) : Set (DNADoubleWord m n) :=
  thetaMap m n '' (C : Set ((Fin m → F4v) × (Fin n → F4v)))

/-- The Watson–Crick complement `r̄` of `r ∈ F4v`, defined as the unique element of `F4v` whose
DNA double pair under `psiEquiv` is the componentwise Watson–Crick complement of `psiEquiv r`. -/
@[expose] noncomputable def rComplement (r : F4v) : F4v :=
  psiEquiv.symm (wccBase (psiEquiv r).1, wccBase (psiEquiv r).2)

/-- Defining equation for `rComplement`. -/
theorem rComplement_def (r : F4v) :
    rComplement r = psiEquiv.symm (wccBase (psiEquiv r).1, wccBase (psiEquiv r).2) := (rfl)

/-- Under `psiEquiv`, the ring complement `rComplement` corresponds to componentwise Watson–Crick
complement on `DNADoublePair`. -/
theorem psiEquiv_rComplement (r : F4v) :
    psiEquiv (rComplement r) = (wccBase (psiEquiv r).1, wccBase (psiEquiv r).2) := by
  rw [rComplement_def, Equiv.apply_symm_apply]

/-- For every `r ∈ F4v`, the Watson–Crick complement `rComplement r` equals `r + 1`. -/
@[simp, grind =]
theorem rComplement_eq_add_one (r : F4v) : rComplement r = r + 1 := by
  apply psiEquiv.injective
  rw [psiEquiv_rComplement]
  ext <;> simp [psiEquiv_apply, wccBase_f4ToDNABase, add_comm]

/-- `rComplement` is an involution on `F4v`. -/
theorem rComplement_rComplement (r : F4v) : rComplement (rComplement r) = r := by
  simp [rComplement_eq_add_one, add_assoc, add_self_f4v]

/-- Verification of all 16 entries of Table 2 for `rComplement`. -/
theorem rComplement_table :
    rComplement 0 = 1 ∧
      rComplement 1 = 0 ∧
      rComplement gammaV = 1 + gammaV ∧
      rComplement (1 + gammaV) = gammaV ∧
      rComplement vElem = 1 + vElem ∧
      rComplement (1 + vElem) = vElem ∧
      rComplement (vElem + gammaV) = 1 + vElem + gammaV ∧
      rComplement (1 + vElem + gammaV) = vElem + gammaV ∧
      rComplement (vElem * gammaV) = 1 + vElem * gammaV ∧
      rComplement (1 + vElem * gammaV) = vElem * gammaV ∧
      rComplement (gammaV + vElem * gammaV) = 1 + gammaV + vElem * gammaV ∧
      rComplement (1 + gammaV + vElem * gammaV) = gammaV + vElem * gammaV ∧
      rComplement (vElem + vElem * gammaV) = 1 + vElem + vElem * gammaV ∧
      rComplement (1 + vElem + vElem * gammaV) = vElem + vElem * gammaV ∧
      rComplement (gammaV + vElem + vElem * gammaV) = 1 + gammaV + vElem + vElem * gammaV ∧
      rComplement (1 + gammaV + vElem + vElem * gammaV) = gammaV + vElem + vElem * gammaV := by
  have h2 : (2 : F4v) = 0 := CharTwo.two_eq_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [rComplement_eq_add_one]
  · ring
  · linear_combination 1 * h2
  · ring
  · linear_combination 1 * h2
  · ring
  · linear_combination 1 * h2
  · ring
  · linear_combination 1 * h2
  · ring
  · linear_combination 1 * h2
  · ring
  · linear_combination 1 * h2
  · ring
  · linear_combination 1 * h2
  · ring
  · linear_combination 1 * h2

/-- Coordinatewise complement `x̄` of a single codeword `x ∈ Fin n → F4v`. -/
noncomputable def rWordComplement {n : ℕ} (x : Fin n → F4v) : Fin n → F4v :=
  fun i ↦ rComplement (x i)

/-- Coordinatewise evaluation of `rWordComplement`. -/
theorem rWordComplement_apply {n : ℕ} (x : Fin n → F4v) (i : Fin n) :
    rWordComplement x i = rComplement (x i) := by rfl

/-- Reverse-complement (Watson–Crick complement) `(x^r)̄` of a single codeword `x ∈ Fin n → F4v`. -/
noncomputable def rWordRevComplement {n : ℕ} (x : Fin n → F4v) : Fin n → F4v :=
  rWordComplement (wordReverse F4v n x)

/-- Coordinatewise evaluation of `rWordRevComplement`. -/
theorem rWordRevComplement_apply {n : ℕ} (x : Fin n → F4v) (i : Fin n) :
    rWordRevComplement x i = rComplement (x i.rev) := by
  simp [rWordRevComplement, rWordComplement_apply, wordReverse_apply]

/-- A linear code `C` of length `n` over `F4v` is reversible if `x^r ∈ C` for every `x ∈ C`. -/
def IsReversibleRCode {n : ℕ} (C : LinearCode F4v (Fin n)) : Prop :=
  ∀ x ∈ C, wordReverse F4v n x ∈ C

/-- A linear code `C` of length `n` over `F4v` is a complement code if `x̄ ∈ C` for every
`x ∈ C`. -/
def IsComplementRCode {n : ℕ} (C : LinearCode F4v (Fin n)) : Prop :=
  ∀ x ∈ C, rWordComplement x ∈ C

/-- A linear code `C` of length `n` over `F4v` is reversible-complement if `(x^r)̄ ∈ C` for every
`x ∈ C`. -/
def IsReversibleComplementRCode {n : ℕ} (C : LinearCode F4v (Fin n)) : Prop :=
  ∀ x ∈ C, rWordRevComplement x ∈ C

/-- A linear code `C` of length `n` over `F4v` is reversible-complement if and only if `C` is
reversible and contains the all-ones codeword `(1, ..., 1)`. -/
theorem isReversibleComplementRCode_iff {n : ℕ} {C : LinearCode F4v (Fin n)} :
    IsReversibleComplementRCode C ↔
      IsReversibleRCode C ∧ (fun _ : Fin n ↦ (1 : F4v)) ∈ C := by
  have hzero : rWordRevComplement (0 : Fin n → F4v) = fun _ : Fin n ↦ (1 : F4v) := by
    funext i
    simp [rWordRevComplement_apply]
  have hrev_eq : ∀ x : Fin n → F4v,
      rWordRevComplement x = wordReverse F4v n x + fun _ : Fin n ↦ (1 : F4v) := fun x ↦ by
    funext i
    simp [rWordRevComplement_apply, wordReverse_apply]
  refine ⟨fun hrc ↦ ⟨fun x hx ↦ ?_, ?_⟩, fun ⟨hrev, hones⟩ x hx ↦ ?_⟩
  · have h1 : (fun _ : Fin n ↦ (1 : F4v)) ∈ C := by
      have h0 := hrc 0 C.zero_mem
      rwa [hzero] at h0
    have hsum : wordReverse F4v n x = rWordRevComplement x + fun _ : Fin n ↦ (1 : F4v) := by
      funext i
      simp [hrev_eq x, add_assoc, add_self_f4v]
    rw [hsum]
    exact C.add_mem (hrc x hx) h1
  · have h0 := hrc 0 C.zero_mem
    rwa [hzero] at h0
  · rw [hrev_eq x]
    exact C.add_mem (hrev x hx) hones

/-- Coordinatewise complement `x̄` of a double codeword `x ∈ (Fin m → F4v) × (Fin n → F4v)`. -/
noncomputable def doubleComplement (m n : ℕ) (w : (Fin m → F4v) × (Fin n → F4v)) :
    (Fin m → F4v) × (Fin n → F4v) :=
  (fun i ↦ rComplement (w.1 i), fun j ↦ rComplement (w.2 j))

/-- Reverse-complement (Watson–Crick complement) `(x^r)̄` of a double codeword over `F4v`. -/
noncomputable def doubleRevComplement (m n : ℕ) (w : (Fin m → F4v) × (Fin n → F4v)) :
    (Fin m → F4v) × (Fin n → F4v) :=
  doubleComplement m n (doubleReverse F4v m n w)

/-- An `F4v`-double linear code `C` is reversible if `x^r ∈ C` for every `x ∈ C`. -/
abbrev IsReversibleRDoubleCode {m n : ℕ} (C : RDoubleLinearCode m n) : Prop :=
  IsReversibleDoubleCode C

/-- An `F4v`-double linear code `C` is a complement code if `x̄ ∈ C` for every `x ∈ C`. -/
def IsComplementRDoubleCode {m n : ℕ} (C : RDoubleLinearCode m n) : Prop :=
  ∀ w ∈ C, doubleComplement m n w ∈ C

/-- An `F4v`-double linear code `C` is reversible-complement if `(x^r)̄ ∈ C` for every `x ∈ C`. -/
def IsReversibleComplementRDoubleCode {m n : ℕ} (C : RDoubleLinearCode m n) : Prop :=
  ∀ w ∈ C, doubleRevComplement m n w ∈ C

/-- Coordinate reversal on DNA double words `S_{D_4}^{2m} × S_{D_4}^{2n}`, defined componentwise
from `InformationTheory.Coding.dnaRev`. -/
@[expose] def dnaReverse {m n : ℕ} (y : DNADoubleWord m n) : DNADoubleWord m n :=
  (InformationTheory.Coding.dnaRev y.1, InformationTheory.Coding.dnaRev y.2)

/-- Evaluation formula for `dnaReverse`. -/
@[simp]
theorem dnaReverse_apply {m n : ℕ} (y : DNADoubleWord m n) :
    dnaReverse y = (InformationTheory.Coding.dnaRev y.1, InformationTheory.Coding.dnaRev y.2) :=
  rfl

/-- Coordinatewise Watson–Crick complement on DNA double words `S_{D_4}^{2m} × S_{D_4}^{2n}`,
defined componentwise from `InformationTheory.Coding.dnaCompl`. -/
@[expose] def dnaComplement {m n : ℕ} (y : DNADoubleWord m n) : DNADoubleWord m n :=
  (InformationTheory.Coding.dnaCompl y.1, InformationTheory.Coding.dnaCompl y.2)

/-- Evaluation formula for `dnaComplement`. -/
@[simp]
theorem dnaComplement_apply {m n : ℕ} (y : DNADoubleWord m n) :
    dnaComplement y =
      (InformationTheory.Coding.dnaCompl y.1, InformationTheory.Coding.dnaCompl y.2) :=
  rfl

/-- Reverse-complement on DNA double words `S_{D_4}^{2m} × S_{D_4}^{2n}`, defined componentwise
from `InformationTheory.Coding.dnaRevCompl`. -/
@[expose] def dnaRevComplement {m n : ℕ} (y : DNADoubleWord m n) : DNADoubleWord m n :=
  (InformationTheory.Coding.dnaRevCompl y.1, InformationTheory.Coding.dnaRevCompl y.2)

/-- Evaluation formula for `dnaRevComplement`. -/
@[simp]
theorem dnaRevComplement_apply {m n : ℕ} (y : DNADoubleWord m n) :
    dnaRevComplement y =
      (InformationTheory.Coding.dnaRevCompl y.1, InformationTheory.Coding.dnaRevCompl y.2) :=
  rfl

/-- Reverse-complement on DNA double words equals complement after reversal. -/
theorem dnaRevComplement_eq_dnaComplement_dnaReverse {m n : ℕ} (y : DNADoubleWord m n) :
    dnaRevComplement y = dnaComplement (dnaReverse y) :=
  rfl

private lemma flattenDNAPairs_psiEquiv_rComplement (k : ℕ) (u : Fin k → F4v) :
    flattenDNAPairs k (fun j ↦ psiEquiv (rComplement (u j))) =
      InformationTheory.Coding.dnaCompl (flattenDNAPairs k (fun j ↦ psiEquiv (u j))) := by
  funext i
  simp only [flattenDNAPairs_apply, InformationTheory.Coding.dnaCompl_apply, psiEquiv_rComplement]
  split_ifs <;> rfl

/-- Under `thetaMap`, the double-codeword ring complement corresponds to DNA complementation. -/
theorem thetaMap_doubleComplement (m n : ℕ) (w : (Fin m → F4v) × (Fin n → F4v)) :
    thetaMap m n (doubleComplement m n w) = dnaComplement (thetaMap m n w) :=
  Prod.ext (flattenDNAPairs_psiEquiv_rComplement m w.1)
    (flattenDNAPairs_psiEquiv_rComplement n w.2)

/-- `C` (or `θ(C)`) is a reversible double cyclic DNA code if `θ(x)^r ∈ θ(C)` for all `x ∈ C`. -/
def IsReversibleDNADoubleCode {m n : ℕ} (C : RDoubleLinearCode m n) : Prop :=
  ∀ x ∈ C, dnaReverse (thetaMap m n x) ∈ thetaCode C

/-- `C` (or `θ(C)`) is a double cyclic DNA code if `overline{θ(x)^r} ∈ θ(C)` for all `x ∈ C`. -/
def IsDNADoubleCode {m n : ℕ} (C : RDoubleLinearCode m n) : Prop :=
  ∀ x ∈ C, dnaRevComplement (thetaMap m n x) ∈ thetaCode C

/-! ### Reversibility and reverse-complement characterizations -/

private lemma doubleReverse_embedF4Double {m n : ℕ} (u : (Fin m → F4) × (Fin n → F4)) :
    doubleReverse F4v m n (embedF4Double m n u) =
      embedF4Double m n (doubleReverse F4 m n u) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · simp [doubleReverse_apply, wordReverse_apply, embedF4Double_fst]
  · simp [doubleReverse_apply, wordReverse_apply, embedF4Double_snd]

private lemma idempotent_double_unique {m n : ℕ} {u₁ u₂ v₁ v₂ : (Fin m → F4) × (Fin n → F4)} :
    (1 + vElem) • embedF4Double m n u₁ + vElem • embedF4Double m n u₂ =
      (1 + vElem) • embedF4Double m n v₁ + vElem • embedF4Double m n v₂ ↔
      u₁ = v₁ ∧ u₂ = v₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have hf : ∀ i : Fin m, u₁.1 i = v₁.1 i ∧ u₂.1 i = v₂.1 i := fun i ↦
    idempotent_decomp_unique.mp (by simpa using congrFun (congrArg Prod.fst h) i)
  have hs : ∀ j : Fin n, u₁.2 j = v₁.2 j ∧ u₂.2 j = v₂.2 j := fun j ↦
    idempotent_decomp_unique.mp (by simpa using congrFun (congrArg Prod.snd h) j)
  exact ⟨Prod.ext (funext fun i ↦ (hf i).1) (funext fun j ↦ (hs j).1),
    Prod.ext (funext fun i ↦ (hf i).2) (funext fun j ↦ (hs j).2)⟩

/-- **Reversibility of `F4v`-double cyclic codes**: let `C = (1 + v) C₁ ⊕ v C₂` be an `F4v`-double
linear code of length `(m, n)`. Then `C` is reversible if and only if both `C₁` and `C₂` are
reversible `F4`-double codes. -/
theorem isReversibleRDoubleCode_idempotentCombine_iff {m n : ℕ}
    {C₁ C₂ : F4DoubleLinearCode m n} :
    IsReversibleRDoubleCode (idempotentCombine C₁ C₂) ↔
      IsReversibleF4DoubleCode C₁ ∧ IsReversibleF4DoubleCode C₂ := by
  refine ⟨fun hC ↦ ⟨fun u₁ hu₁ ↦ ?_, fun u₂ hu₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ w hw ↦ ?_⟩
  · have hmem : (1 + vElem) • embedF4Double m n u₁ ∈ idempotentCombine C₁ C₂ :=
      mem_idempotentCombine_iff.mpr ⟨u₁, hu₁, 0, C₂.zero_mem, by simp⟩
    obtain ⟨v₁, hv₁, v₂, _, heq⟩ := mem_idempotentCombine_iff.mp (hC _ hmem)
    rw [map_smul, doubleReverse_embedF4Double] at heq
    have h0 : (1 + vElem) • embedF4Double m n (doubleReverse F4 m n u₁) +
        vElem • embedF4Double m n 0 =
        (1 + vElem) • embedF4Double m n v₁ + vElem • embedF4Double m n v₂ := by
      simpa using heq
    exact (idempotent_double_unique.mp h0).1 ▸ hv₁
  · have hmem : vElem • embedF4Double m n u₂ ∈ idempotentCombine C₁ C₂ :=
      mem_idempotentCombine_iff.mpr ⟨0, C₁.zero_mem, u₂, hu₂, by simp⟩
    obtain ⟨v₁, _, v₂, hv₂, heq⟩ := mem_idempotentCombine_iff.mp (hC _ hmem)
    rw [map_smul, doubleReverse_embedF4Double] at heq
    have h0 : (1 + vElem) • embedF4Double m n 0 +
        vElem • embedF4Double m n (doubleReverse F4 m n u₂) =
        (1 + vElem) • embedF4Double m n v₁ + vElem • embedF4Double m n v₂ := by
      simpa using heq
    exact (idempotent_double_unique.mp h0).2 ▸ hv₂
  · obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_idempotentCombine_iff.mp hw
    refine mem_idempotentCombine_iff.mpr
      ⟨doubleReverse F4 m n u₁, h₁ u₁ hu₁, doubleReverse F4 m n u₂, h₂ u₂ hu₂, ?_⟩
    rw [map_add, map_smul, map_smul, doubleReverse_embedF4Double, doubleReverse_embedF4Double]

/-- **Concrete example of a reversible `F4v`-double cyclic code of length `(2, 2)`**:
taking `C₁ = ⟨(X + 1 | 0), (γ + 1 | 1)⟩` and `C₂ = ⟨(X + 1 | 0), (γ | X + 1)⟩` over `F4`, both
`C₁` and `C₂` are reversible `F4`-double cyclic codes, and `C = (1 + v) C₁ ⊕ v C₂` is a reversible
`F4v`-double cyclic code generated by
`((1 + v)(X + 1) + v(X + 1) | 0)` and `((1 + v)(γ + 1) + vγ | (1 + v) + v(X + 1))`. -/
theorem example_reversible_rDoubleCyclic_two_two :
    let C₁ : F4DoubleLinearCode 2 2 := f4DoubleCyclicCodeOfPolys 2 2 (X + 1) (C (gamma + 1)) 1
    let C₂ : F4DoubleLinearCode 2 2 := f4DoubleCyclicCodeOfPolys 2 2 (X + 1) (C gamma) (X + 1)
    let C : RDoubleLinearCode 2 2 := idempotentCombine C₁ C₂
    IsReversibleF4DoubleCode C₁ ∧
      IsReversibleF4DoubleCode C₂ ∧
      IsRDoubleCyclicCode C ∧
      IsReversibleRDoubleCode C ∧
      C = rDoubleCyclicCodeOfPolys 2 2
        (Polynomial.C (1 + vElem) * liftF4Poly (X + 1) +
          Polynomial.C vElem * liftF4Poly (X + 1))
        (Polynomial.C (1 + vElem) * liftF4Poly (Polynomial.C (gamma + 1)) +
          Polynomial.C vElem * liftF4Poly (Polynomial.C gamma))
        (Polynomial.C (1 + vElem) * liftF4Poly 1 +
          Polynomial.C vElem * liftF4Poly (X + 1)) := by
  have h2 : (2 : F4[X]) = 0 := CharP.cast_eq_zero _ 2
  have hX2 : (X + 1 : F4[X]) * (X + 1) = X ^ 2 - 1 := by
    calc (X + 1 : F4[X]) * (X + 1) = (X ^ 2 - 1) + 2 * (X + 1) := by ring
      _ = X ^ 2 - 1 := by rw [h2]; ring
  have hdvd : (X + 1 : F4[X]) ∣ X ^ 2 - 1 := ⟨X + 1, hX2.symm⟩
  have hdeg_x1 : (X + 1 : F4[X]).natDegree = 1 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C]
  have hrev_x1 : (X + 1 : F4[X]) = (X + 1 : F4[X]).reverse := by
    ext k
    rcases k with _ | _ | k
    · rw [coeff_reverse_of_le (X + 1 : F4[X]) (by omega)]
      simp [hdeg_x1, Polynomial.coeff_one]
    · rw [coeff_reverse_of_le (X + 1 : F4[X]) (by omega)]
      simp [hdeg_x1, Polynomial.coeff_one]
    · simp [Polynomial.coeff_reverse, Polynomial.coeff_one, revAt]
  have hrev_1 : (1 : F4[X]) = (1 : F4[X]).reverse := by
    rw [← Polynomial.C_1, Polynomial.reverse_C]
  have hrev_c : ∀ c : F4, (Polynomial.C c).reverse = Polynomial.C c := fun c ↦
    Polynomial.reverse_C c
  have h1 : IsReversibleF4DoubleCode (f4DoubleCyclicCodeOfPolys 2 2 (X + 1) (C (gamma + 1)) 1) := by
    have hdeg : (Polynomial.C (gamma + 1)).degree < (X + 1 : F4[X]).degree := by
      rw [Polynomial.degree_eq_natDegree (ne_zero_of_dvd_X_pow_sub_one hdvd), hdeg_x1]
      exact (Polynomial.degree_C_le).trans_lt (by decide)
    have hdiv : (X + 1 : F4[X]) ∣ Polynomial.C (gamma + 1) * ((X ^ 2 - 1) / 1) := by
      rw [EuclideanDomain.div_one, ← hX2]; exact ⟨Polynomial.C (gamma + 1) * (X + 1), by ring⟩
    have hlen : 2 - (1 : F4[X]).natDegree ≤ 2 - (Polynomial.C (gamma + 1)).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_C]
    rw [isReversibleF4DoubleCode_iff hdvd (one_dvd _) hdeg hdiv hlen]
    refine ⟨hrev_x1, hrev_1, ?_⟩
    rw [Polynomial.natDegree_one, Polynomial.natDegree_C, hrev_c]
    simp
  have h2_rev :
      IsReversibleF4DoubleCode (f4DoubleCyclicCodeOfPolys 2 2 (X + 1) (C gamma) (X + 1)) := by
    have hdeg : (Polynomial.C gamma).degree < (X + 1 : F4[X]).degree := by
      rw [Polynomial.degree_eq_natDegree (ne_zero_of_dvd_X_pow_sub_one hdvd), hdeg_x1]
      exact (Polynomial.degree_C_le).trans_lt (by decide)
    have hquot : (X ^ 2 - 1 : F4[X]) / (X + 1) = X + 1 :=
      mul_left_cancel₀ (ne_zero_of_dvd_X_pow_sub_one hdvd)
        (by rw [EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_X_pow_sub_one hdvd) hdvd, hX2])
    have hdiv : (X + 1 : F4[X]) ∣ Polynomial.C gamma * ((X ^ 2 - 1) / (X + 1)) := by
      rw [hquot]; exact dvd_mul_left _ _
    have hlen : 2 - (X + 1 : F4[X]).natDegree ≤ 2 - (Polynomial.C gamma).natDegree := by
      rw [hdeg_x1, Polynomial.natDegree_C]; omega
    rw [isReversibleF4DoubleCode_iff hdvd hdvd hdeg hdiv hlen]
    refine ⟨hrev_x1, hrev_x1, ?_⟩
    rw [hdeg_x1, Polynomial.natDegree_C, hrev_c, show (2 + 1) - (2 + 0) = 1 from rfl, pow_one]
    refine ⟨Polynomial.C gamma, ?_⟩
    calc X * Polynomial.C gamma - Polynomial.C gamma
        = Polynomial.C gamma * (X + 1) - 2 * Polynomial.C gamma := by ring
      _ = (X + 1) * Polynomial.C gamma := by rw [h2]; ring
  refine ⟨h1, h2_rev, ?_, isReversibleRDoubleCode_idempotentCombine_iff.mpr ⟨h1, h2_rev⟩, ?_⟩
  · exact isRDoubleCyclicCode_idempotentCombine_iff.mpr
      ⟨isF4DoubleCyclicCode_f4DoubleCyclicCodeOfPolys _ _ _ _ _,
        isF4DoubleCyclicCode_f4DoubleCyclicCodeOfPolys _ _ _ _ _⟩
  · exact idempotentCombine_ofPolys _ _ _ _ _ _

/-- **Complement sum identity (`\label{lemma3}`(1))**: for any `a ∈ F4v`, `a + ā = 1`. -/
theorem rComplement_add_self (a : F4v) : a + rComplement a = 1 := by
  rw [rComplement_eq_add_one, ← add_assoc, add_self_f4v, zero_add]

/-- **Complement of sum (`\label{lemma3}`(2))**: for any `a, b ∈ F4v`,
`\overline{a + b} = ā + b̄ + 1`. -/
theorem rComplement_add (a b : F4v) :
    rComplement (a + b) = rComplement a + rComplement b + 1 := by
  have h2 : (2 : F4v) = 0 := CharTwo.two_eq_zero
  simp only [rComplement_eq_add_one]
  linear_combination -1 * h2

/-- The all-ones double codeword `(1, ..., 1 | 1, ..., 1)` of length `(m, n)` over `F4v`. -/
noncomputable def allOnesDouble (m n : ℕ) : (Fin m → F4v) × (Fin n → F4v) :=
  (fun _ ↦ 1, fun _ ↦ 1)

/-- **Double codeword complement sum (`\label{lemma4}`(1))**: `a + ā = (1, ..., 1 | 1, ..., 1)`. -/
theorem doubleComplement_add_self (m n : ℕ) (a : (Fin m → F4v) × (Fin n → F4v)) :
    a + doubleComplement m n a = allOnesDouble m n :=
  Prod.ext (funext fun i ↦ rComplement_add_self (a.1 i))
    (funext fun j ↦ rComplement_add_self (a.2 j))

/-- **Double codeword complement of sum (`\label{lemma4}`(2))**:
`\overline{a + b} = ā + b̄ + (1, ..., 1 | 1, ..., 1)`. -/
theorem doubleComplement_add (m n : ℕ) (a b : (Fin m → F4v) × (Fin n → F4v)) :
    doubleComplement m n (a + b) =
      doubleComplement m n a + doubleComplement m n b + allOnesDouble m n :=
  Prod.ext (funext fun i ↦ rComplement_add (a.1 i) (b.1 i))
    (funext fun j ↦ rComplement_add (a.2 j) (b.2 j))

private lemma doubleRevComplement_zero (m n : ℕ) :
    doubleRevComplement m n 0 = allOnesDouble m n :=
  Prod.ext
    (funext fun _ ↦ by
      simp [doubleRevComplement, doubleComplement, rComplement_eq_add_one, allOnesDouble])
    (funext fun _ ↦ by
      simp [doubleRevComplement, doubleComplement, rComplement_eq_add_one, allOnesDouble])

/-- **Necessary and sufficient reversible-complement criterion**: an `F4v`-double
linear code `C` of length `(m, n)` is reversible-complement if and only if `C` is reversible and
contains the all-ones codeword `(1, ..., 1 | 1, ..., 1)`. -/
theorem isReversibleComplementRDoubleCode_iff {m n : ℕ} {C : RDoubleLinearCode m n} :
    IsReversibleComplementRDoubleCode C ↔
      IsReversibleRDoubleCode C ∧ allOnesDouble m n ∈ C := by
  refine ⟨fun hrc ↦ ⟨fun u hu ↦ ?_, ?_⟩, fun ⟨hrev, hones⟩ w hw ↦ ?_⟩
  · have h1 : allOnesDouble m n ∈ C := by
      have h0 := hrc 0 C.zero_mem
      rwa [doubleRevComplement_zero] at h0
    have hsum : doubleReverse F4v m n u =
        doubleRevComplement m n u + allOnesDouble m n := by
      have h : doubleReverse F4v m n u + doubleRevComplement m n u = allOnesDouble m n :=
        doubleComplement_add_self m n (doubleReverse F4v m n u)
      calc doubleReverse F4v m n u
          = (doubleReverse F4v m n u + doubleRevComplement m n u) +
              doubleRevComplement m n u := by
            rw [add_assoc]
            have hself : doubleRevComplement m n u + doubleRevComplement m n u = 0 :=
              Prod.ext (funext fun _ ↦ add_self_f4v _) (funext fun _ ↦ add_self_f4v _)
            rw [hself, add_zero]
        _ = doubleRevComplement m n u + allOnesDouble m n := by
            rw [h, add_comm]
    rw [hsum]
    exact C.add_mem (hrc u hu) h1
  · have h0 := hrc 0 C.zero_mem
    rwa [doubleRevComplement_zero] at h0
  · have hsum : doubleRevComplement m n w = doubleReverse F4v m n w + allOnesDouble m n := by
      have h : doubleReverse F4v m n w + doubleRevComplement m n w = allOnesDouble m n :=
        doubleComplement_add_self m n (doubleReverse F4v m n w)
      calc doubleRevComplement m n w
          = doubleReverse F4v m n w +
              (doubleReverse F4v m n w + doubleRevComplement m n w) := by
            rw [← add_assoc]
            have hself : doubleReverse F4v m n w + doubleReverse F4v m n w = 0 :=
              Prod.ext (funext fun _ ↦ add_self_f4v _) (funext fun _ ↦ add_self_f4v _)
            rw [hself, zero_add]
        _ = doubleReverse F4v m n w + allOnesDouble m n := by rw [h]
    rw [hsum]
    exact C.add_mem (hrev w hw) hones

private lemma grayEquiv_idempotent_pair (a b : F4) :
    grayEquiv ((1 + vElem) * algebraMap F4 F4v a + vElem * algebraMap F4 F4v b) = (b, a) := by
  have ha : grayEquiv (algebraMap F4 F4v a) = (a, a) := AlgEquiv.commutes grayEquiv a
  have hb : grayEquiv (algebraMap F4 F4v b) = (b, b) := AlgEquiv.commutes grayEquiv b
  rw [map_add, map_mul, map_mul, grayEquiv_one_add_vElem, grayEquiv_vElem, ha, hb]
  ext <;> simp

private lemma dnaRev_flattenDNAPairs_idempotent (k : ℕ) (u₁ u₂ : Fin k → F4) :
    InformationTheory.Coding.dnaRev
        (flattenDNAPairs k fun j ↦
          psiEquiv ((1 + vElem) * algebraMap F4 F4v (u₁ j) +
            vElem * algebraMap F4 F4v (u₂ j))) =
      flattenDNAPairs k fun j ↦
        psiEquiv ((1 + vElem) * algebraMap F4 F4v (u₂ j.rev) +
          vElem * algebraMap F4 F4v (u₁ j.rev)) := by
  funext i
  simp only [InformationTheory.Coding.dnaRev_apply, flattenDNAPairs_apply, psiEquiv_apply,
    grayEquiv_idempotent_pair]
  have hrev_val : (i.rev : ℕ) = 2 * k - ((i : ℕ) + 1) := Fin.val_rev i
  have hdiv : (⟨(i.rev : ℕ) / 2, by omega⟩ : Fin k) = (⟨(i : ℕ) / 2, by omega⟩ : Fin k).rev := by
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  split_ifs with h1 h2 h2
  · omega
  · rw [hdiv]
  · rw [hdiv]
  · omega

private lemma dnaReverse_thetaMap_idempotent {m n : ℕ}
    (u₁ u₂ : (Fin m → F4) × (Fin n → F4)) :
    dnaReverse (thetaMap m n
        ((1 + vElem) • embedF4Double m n u₁ + vElem • embedF4Double m n u₂)) =
      thetaMap m n
        ((1 + vElem) • embedF4Double m n (doubleReverse F4 m n u₂) +
          vElem • embedF4Double m n (doubleReverse F4 m n u₁)) := by
  refine Prod.ext ?_ ?_
  · change InformationTheory.Coding.dnaRev (flattenDNAPairs m _) = flattenDNAPairs m _
    convert dnaRev_flattenDNAPairs_idempotent m u₁.1 u₂.1 using 2
    · funext j; simp [embedF4Double_fst]
    · funext j; simp [embedF4Double_fst, doubleReverse_apply, wordReverse_apply]
  · change InformationTheory.Coding.dnaRev (flattenDNAPairs n _) = flattenDNAPairs n _
    convert dnaRev_flattenDNAPairs_idempotent n u₁.2 u₂.2 using 2
    · funext j; simp [embedF4Double_snd]
    · funext j; simp [embedF4Double_snd, doubleReverse_apply, wordReverse_apply]

/-- **Reversible DNA double code from symmetric idempotent combination**: if `C₁` is a reversible
`F4`-double linear code of block lengths `(m, n)`, then `C = (1 + v) C₁ ⊕ v C₁` is a reversible
double cyclic DNA code (`θ(x)^r ∈ θ(C)` for all `x ∈ C`). -/
theorem isReversibleDNADoubleCode_idempotentCombine_self {m n : ℕ}
    {C₁ : F4DoubleLinearCode m n} (hrev : IsReversibleF4DoubleCode C₁) :
    IsReversibleDNADoubleCode (idempotentCombine C₁ C₁) := by
  intro x hx
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_idempotentCombine_iff.mp hx
  refine ⟨(1 + vElem) • embedF4Double m n (doubleReverse F4 m n u₂) +
      vElem • embedF4Double m n (doubleReverse F4 m n u₁), ?_, ?_⟩
  · exact mem_idempotentCombine_iff.mpr
      ⟨doubleReverse F4 m n u₂, hrev u₂ hu₂, doubleReverse F4 m n u₁, hrev u₁ hu₁, rfl⟩
  · exact (dnaReverse_thetaMap_idempotent u₁ u₂).symm

/-- **Double cyclic DNA code from symmetric idempotent combination**: if `C₁` is a reversible
`F4`-double linear code of block lengths `(m, n)` containing `(1, ..., 1 | 1, ..., 1)`, then
`C = (1 + v) C₁ ⊕ v C₁` is a double cyclic DNA code (`overline{θ(x)^r} ∈ θ(C)` for all
`x ∈ C`). -/
theorem isDNADoubleCode_idempotentCombine_self {m n : ℕ}
    {C₁ : F4DoubleLinearCode m n} (hrev : IsReversibleF4DoubleCode C₁)
    (hones : ((fun _ : Fin m ↦ (1 : F4)), (fun _ : Fin n ↦ (1 : F4))) ∈ C₁) :
    IsDNADoubleCode (idempotentCombine C₁ C₁) := by
  have hall : allOnesDouble m n ∈ idempotentCombine C₁ C₁ := by
    refine mem_idempotentCombine_iff.mpr ⟨_, hones, _, hones, ?_⟩
    refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_)
    · change (1 : F4v) = (1 + vElem) * algebraMap F4 F4v 1 + vElem * algebraMap F4 F4v 1
      rw [map_one, mul_one, mul_one]
      linear_combination -vElem * (CharTwo.two_eq_zero (R := F4v))
    · change (1 : F4v) = (1 + vElem) * algebraMap F4 F4v 1 + vElem * algebraMap F4 F4v 1
      rw [map_one, mul_one, mul_one]
      linear_combination -vElem * (CharTwo.two_eq_zero (R := F4v))
  intro x hx
  obtain ⟨y, hy, hrev_eq⟩ := isReversibleDNADoubleCode_idempotentCombine_self hrev x hx
  have hcomp_mem : doubleComplement m n y ∈ idempotentCombine C₁ C₁ := by
    have heq : doubleComplement m n y = y + allOnesDouble m n :=
      Prod.ext (funext fun i ↦ rComplement_eq_add_one (y.1 i))
        (funext fun j ↦ rComplement_eq_add_one (y.2 j))
    rw [heq]
    exact (idempotentCombine C₁ C₁).add_mem hy hall
  refine ⟨doubleComplement m n y, hcomp_mem, ?_⟩
  rw [thetaMap_doubleComplement, hrev_eq, dnaRevComplement_eq_dnaComplement_dnaReverse]

/-- **Non-degenerate reversible-complement and DNA `F4v`-double cyclic code witness**: taking
`C₁ = ⟨(X + 1 | 0), (γ + 1 | 1)⟩` over `F4`, the `F4v`-double cyclic code
`C = (1 + v) C₁ ⊕ v C₁` of block lengths `(2, 2)` is reversible-complement, a reversible double
cyclic DNA code, a double cyclic DNA code, contains `allOnesDouble 2 2`, has cardinality `4096`
(`1 < 4096 < 16^4`), and is proper and nontrivial (`C ≠ ⊥` and `C ≠ ⊤`). -/
theorem example_reversibleComplement_rDoubleCyclic_two_two :
    let C₁ : F4DoubleLinearCode 2 2 := f4DoubleCyclicCodeOfPolys 2 2 (X + 1) (C (gamma + 1)) 1
    let C : RDoubleLinearCode 2 2 := idempotentCombine C₁ C₁
    IsRDoubleCyclicCode C ∧
      IsReversibleComplementRDoubleCode C ∧
      IsReversibleDNADoubleCode C ∧
      IsDNADoubleCode C ∧
      allOnesDouble 2 2 ∈ C ∧
      Nat.card C = 4096 ∧
      C ≠ ⊥ ∧
      C ≠ ⊤ := by
  intro C₁ C
  have h1 := example_f4DoubleCyclic_nondegenerate
  dsimp only at h1
  obtain ⟨hcyc1, hrev1, hcard1, _, _⟩ := h1
  have h2 : (2 : F4) = 0 := CharTwo.two_eq_zero
  have hu1_mem : ((fun _ : Fin 2 ↦ (1 : F4)), (fun _ : Fin 2 ↦ (1 : F4))) ∈ C₁ := by
    change ((fun _ : Fin 2 ↦ (1 : F4)), (fun _ : Fin 2 ↦ (1 : F4))) ∈
      doubleCyclicCodeOfPolys 2 2 (X + 1) (Polynomial.C (gamma + 1)) 1
    rw [mem_doubleCyclicCodeOfPolys_iff]
    refine ⟨Polynomial.C gamma, X + 1, ?_⟩
    rw [doubleCodewordPolyEquiv_apply, mkDoublePolyQuot_eq_iff]
    have hpoly : codewordToPoly (fun _ : Fin 2 ↦ (1 : F4)) = X + 1 := by
      ext k
      rcases k with _ | _ | k
      · change (codewordToPoly fun _ : Fin 2 ↦ (1 : F4)).coeff (0 : Fin 2) = _
        rw [coeff_codewordToPoly]; simp
      · change (codewordToPoly fun _ : Fin 2 ↦ (1 : F4)).coeff (1 : Fin 2) = _
        rw [coeff_codewordToPoly]; simp [Polynomial.coeff_one]
      · rw [coeff_codewordToPoly_of_ge _ (by omega)]; simp [Polynomial.coeff_X,
        Polynomial.coeff_one]
    have hlin : Polynomial.C gamma * (X + 1) + (X + 1) * Polynomial.C (gamma + 1) = X + 1 := by
      have hg1 : gamma + (gamma + 1) = 1 := by linear_combination gamma * h2
      calc Polynomial.C gamma * (X + 1) + (X + 1) * Polynomial.C (gamma + 1)
          = (Polynomial.C gamma + Polynomial.C (gamma + 1)) * (X + 1) := by ring
        _ = Polynomial.C (gamma + (gamma + 1)) * (X + 1) := by rw [← Polynomial.C_add]
        _ = X + 1 := by rw [hg1, map_one, one_mul]
    rw [hpoly, hlin, mul_one, sub_self]
    exact ⟨dvd_zero _, dvd_zero _⟩
  have hones : allOnesDouble 2 2 ∈ C := by
    refine mem_idempotentCombine_iff.mpr
      ⟨(fun _ ↦ 1, fun _ ↦ 1), hu1_mem, (fun _ ↦ 1, fun _ ↦ 1), hu1_mem, ?_⟩
    refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_)
    · change (1 : F4v) = (1 + vElem) * algebraMap F4 F4v 1 + vElem * algebraMap F4 F4v 1
      rw [map_one, mul_one, mul_one]
      linear_combination -vElem * (CharTwo.two_eq_zero (R := F4v))
    · change (1 : F4v) = (1 + vElem) * algebraMap F4 F4v 1 + vElem * algebraMap F4 F4v 1
      rw [map_one, mul_one, mul_one]
      linear_combination -vElem * (CharTwo.two_eq_zero (R := F4v))
  have hcyc : IsRDoubleCyclicCode C :=
    isRDoubleCyclicCode_idempotentCombine_iff.mpr ⟨hcyc1, hcyc1⟩
  have hrev : IsReversibleRDoubleCode C :=
    isReversibleRDoubleCode_idempotentCombine_iff.mpr ⟨hrev1, hrev1⟩
  have hrc : IsReversibleComplementRDoubleCode C :=
    isReversibleComplementRDoubleCode_iff.mpr ⟨hrev, hones⟩
  have hdna_rev : IsReversibleDNADoubleCode C :=
    isReversibleDNADoubleCode_idempotentCombine_self hrev1
  have hdna : IsDNADoubleCode C :=
    isDNADoubleCode_idempotentCombine_self hrev1 hu1_mem
  have hcard : Nat.card C = 4096 := by
    rw [natCard_idempotentCombine, hcard1]
  have hne_bot : C ≠ ⊥ := by
    intro hbot
    have h0 : Nat.card (⊥ : RDoubleLinearCode 2 2) = 1 := Nat.card_unique
    rw [hbot, h0] at hcard
    exact absurd hcard (by decide)
  have hne_top : C ≠ ⊤ := by
    intro htop
    have htop_card : Nat.card (⊤ : RDoubleLinearCode 2 2) = 65536 := by
      rw [Nat.card_congr (Submodule.topEquiv (R := F4v)
        (M := (Fin 2 → F4v) × (Fin 2 → F4v))).toEquiv, Nat.card_prod, Nat.card_fun,
        natCard_f4v, Nat.card_fin]
      rfl
    rw [htop, htop_card] at hcard
    exact absurd hcard (by decide)
  exact ⟨hcyc, hrc, hdna_rev, hdna, hones, hcard, hne_bot, hne_top⟩

end Papers.arxiv_2512_13295
