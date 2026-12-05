module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Vega, Félix Hernández, "The
   Complete Weight Distribution of a Family of Irreducible Cyclic Codes of Dimension Two",
   arXiv:2506.11349, https://arxiv.org/abs/2506.11349, DOI:
   https://doi.org/10.1109/tit.2025.3639204. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CompleteWeight
public import Papers.arxiv_2506_11349.CyclicCodeWeightAndMultiplicity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Systematic Cartesian Authentication Codes from Irreducible Cyclic Codes

Formalization of Section VI of Vega and Hernández, constructing systematic
Cartesian authentication codes from irreducible cyclic codes $\mathcal{C}_N$ (Definition 3),
specializing the impersonation and substitution attack probabilities (Theorem 5), and proving
that the authentication codes built from $\mathcal{C}_{q-1}$ achieve $P_I = 1/q$ and
$P_S = 2/(q + 1)$, being optimal when $q$ is odd and almost optimal when $q$ is even (Theorem 6).

## Main declarations

* `Papers.arxiv_2506_11349.irreducibleCyclicAuthRule` and
  `Papers.arxiv_2506_11349.canonicalIrreducibleCyclicAuthRule`: systematic Cartesian
  authentication encoding rules $E_{(k_1, k_2)}(s) = (\mathrm{enc}(s))_{k_1} + k_2$ attached to
  `irreducibleCyclicCode F γ N n` (Definition 3).
* `Papers.arxiv_2506_11349.impersonationProb_irreducibleCyclicCode`,
  `Papers.arxiv_2506_11349.substitutionProb_irreducibleCyclicCode_eq_max`, and
  `Papers.arxiv_2506_11349.one_sub_hammingMinDist_div_le_substitutionProb_irreducibleCyclicCode`:
  exact impersonation probability $P_I = 1/q$, exact substitution probability formula, and lower
  bound $P_S \ge 1 - d/n$ (Theorem 5).
* `Papers.arxiv_2506_11349.finrank_irreducibleCyclicCode_sub_one`,
  `Papers.arxiv_2506_11349.card_irreducibleCyclicCode_sub_one`, and
  `Papers.arxiv_2506_11349.hammingMinDist_irreducibleCyclicCode_sub_one`: dimension $2$,
  cardinality $q^2$, and minimum Hamming distance ($q$ for even $q$, $q - 1$ for odd $q$) of
  $\mathcal{C}_{q-1}$ (Theorem 3).
* `Papers.arxiv_2506_11349.substitutionProb_irreducibleCyclicCode_sub_one`,
  `Papers.arxiv_2506_11349.isOptimalLinearAuthCode_irreducibleCyclicCode_sub_one_of_odd`,
  `Papers.arxiv_2506_11349.isAlmostOptimalLinearAuthCode_irreducibleCyclicCode_sub_one_of_even`,
  and `Papers.arxiv_2506_11349.auth_code_irreducibleCyclicCode_sub_one`: exact substitution
  probability $P_S = 2/(q + 1)$, optimality for odd $q$, and almost-optimality for even $q$
  (Theorem 6).

## Source correspondence

* `GVegaIEEE25.tex`:
  - Definition 3 (`\label{defultima}`, lines 865–872): systematic Cartesian authentication code
    $(\mathcal{S}, \mathcal{T}, \mathcal{K}, \mathcal{E})$ based on a linear code $\mathcal{C}$.
  - Theorem 5 (`\label{teosieste}`, lines 876–883): $P_I = 1/q$ and
    $P_S = \max_{0 \ne \mathbf{c} \in \mathcal{C}, u \in \mathbb{F}_q}
    \mathrm{Occ}(u, \mathbf{c}) / n \ge 1 - d/n$.
  - Theorem 6 (`\label{teoocho}`, lines 887–903): $P_S = 2/(q + 1)$ for $\mathcal{C}_{q-1}$,
    optimal for odd $q$ and almost optimal for even $q$.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2506_11349

/-! ### Systematic Cartesian authentication codes from $\mathcal{C}_N$ (Definition 3 & Theorem 5) -/

section SystematicAuthenticationDefinition

/-- Encoding rules `E_{(k₁, k₂)}(s) = (enc s)_{k₁} + k₂` of the systematic Cartesian
authentication code associated with `irreducibleCyclicCode F γ N n` and source-state bijection
`enc : S ≃ irreducibleCyclicCode F γ N n` (Definition 3). -/
@[expose] noncomputable def irreducibleCyclicAuthRule (F : Type*) {E S : Type*}
    [Field F] [Field E] [Algebra F E] (γ : E) (N n : ℕ)
    (enc : S ≃ irreducibleCyclicCode F γ N n) (k : Fin n × F) (s : S) : F :=
  CodingTheory.linearCodeAuthRule (irreducibleCyclicCode F γ N n) enc k s

theorem irreducibleCyclicAuthRule_def (F : Type*) {E S : Type*} [Field F] [Field E] [Algebra F E]
    (γ : E) (N n : ℕ) (enc : S ≃ irreducibleCyclicCode F γ N n)
    (k : Fin n × F) (s : S) :
    irreducibleCyclicAuthRule F γ N n enc k s =
      CodingTheory.linearCodeAuthRule (irreducibleCyclicCode F γ N n) enc k s := rfl

theorem irreducibleCyclicAuthRule_eq_linearCodeAuthRule (F : Type*) {E S : Type*}
    [Field F] [Field E] [Algebra F E] (γ : E) (N n : ℕ)
    (enc : S ≃ irreducibleCyclicCode F γ N n) :
    irreducibleCyclicAuthRule F γ N n enc =
      CodingTheory.linearCodeAuthRule (irreducibleCyclicCode F γ N n) enc := rfl

@[simp, grind =]
theorem irreducibleCyclicAuthRule_apply (F : Type*) {E S : Type*} [Field F] [Field E]
    [Algebra F E] (γ : E) (N n : ℕ) (enc : S ≃ irreducibleCyclicCode F γ N n)
    (k : Fin n × F) (s : S) :
    irreducibleCyclicAuthRule F γ N n enc k s = (enc s : Fin n → F) k.1 + k.2 := rfl

/-- Canonical systematic Cartesian authentication rules on `irreducibleCyclicCode F γ N n` with
source state space `irreducibleCyclicCode F γ N n` itself (`enc = Equiv.refl _`). -/
@[expose] noncomputable def canonicalIrreducibleCyclicAuthRule (F : Type*) {E : Type*}
    [Field F] [Field E] [Algebra F E] (γ : E) (N n : ℕ)
    (k : Fin n × F) (s : irreducibleCyclicCode F γ N n) : F :=
  irreducibleCyclicAuthRule F γ N n (Equiv.refl _) k s

theorem canonicalIrreducibleCyclicAuthRule_def (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] (γ : E) (N n : ℕ) (k : Fin n × F) (s : irreducibleCyclicCode F γ N n) :
    canonicalIrreducibleCyclicAuthRule F γ N n k s =
      irreducibleCyclicAuthRule F γ N n (Equiv.refl _) k s := rfl

theorem canonicalIrreducibleCyclicAuthRule_eq_canonicalLinearCodeAuthRule (F : Type*) {E : Type*}
    [Field F] [Field E] [Algebra F E] (γ : E) (N n : ℕ) :
    canonicalIrreducibleCyclicAuthRule F γ N n =
      CodingTheory.canonicalLinearCodeAuthRule (irreducibleCyclicCode F γ N n) := rfl

@[simp, grind =]
theorem canonicalIrreducibleCyclicAuthRule_apply (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] (γ : E) (N n : ℕ) (k : Fin n × F) (s : irreducibleCyclicCode F γ N n) :
    canonicalIrreducibleCyclicAuthRule F γ N n k s = (s : Fin n → F) k.1 + k.2 := rfl

/-- **Theorem 5 (`\label{teosieste}`, first part)** (`\cite[Theorem 1]{Ding1}`): for `0 < n`, the
maximum impersonation attack success probability of the systematic authentication code built from
`irreducibleCyclicCode F γ N n` is `1 / q`. -/
theorem impersonationProb_irreducibleCyclicCode
    {F E S : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Fintype S]
    {γ : E} {N n : ℕ} (hn : 0 < n) (enc : S ≃ irreducibleCyclicCode F γ N n) :
    CodingTheory.impersonationProb (irreducibleCyclicAuthRule F γ N n enc) =
      (1 : ℚ) / (Fintype.card F : ℚ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact CodingTheory.impersonationProb_linearCodeAuthRule (irreducibleCyclicCode F γ N n) enc

/-- **Theorem 5 (`\label{teosieste}`, second part, equality)** (`\cite[Theorem 1]{Ding1}`): for a
nontrivial irreducible cyclic code `irreducibleCyclicCode F γ N n` of length `0 < n`, the maximum
substitution attack success probability equals
`max_{0 ≠ c ∈ C_N, u ∈ F} wordSymbolCount c u / n`. -/
theorem substitutionProb_irreducibleCyclicCode_eq_max
    {F E S : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Fintype S]
    {γ : E} {N n : ℕ} (hn : 0 < n) (enc : S ≃ irreducibleCyclicCode F γ N n)
    (hC : Nontrivial (irreducibleCyclicCode F γ N n)) :
    CodingTheory.substitutionProb (irreducibleCyclicAuthRule F γ N n enc) =
      (CodingTheory.nonzeroCodewordSymbolPairs (irreducibleCyclicCode F γ N n)).sup'
        (CodingTheory.nonzeroCodewordSymbolPairs_nonempty (irreducibleCyclicCode F γ N n) hC)
        fun cu ↦ (CodingTheory.wordSymbolCount cu.1 cu.2 : ℚ) / (n : ℚ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [irreducibleCyclicAuthRule_eq_linearCodeAuthRule F]
  have h := CodingTheory.substitutionProb_linearCodeAuthRule (irreducibleCyclicCode F γ N n) enc hC
  rwa [Fintype.card_fin] at h

/-- **Theorem 5 (`\label{teosieste}`, second part, lower bound)** (`\cite[Theorem 1]{Ding1}`): for
a nontrivial irreducible cyclic code `irreducibleCyclicCode F γ N n` of length `0 < n`,
`1 - d_H(C_N) / n ≤ substitutionProb`. -/
theorem one_sub_hammingMinDist_div_le_substitutionProb_irreducibleCyclicCode
    {F E S : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Algebra F E] [Fintype S]
    {γ : E} {N n : ℕ} (hn : 0 < n) (enc : S ≃ irreducibleCyclicCode F γ N n)
    (hC : Nontrivial (irreducibleCyclicCode F γ N n)) :
    1 - (Set.hammingMinDist (irreducibleCyclicCode F γ N n : Set (Fin n → F)) : ℚ) / (n : ℚ) ≤
      CodingTheory.substitutionProb (irreducibleCyclicAuthRule F γ N n enc) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [irreducibleCyclicAuthRule_eq_linearCodeAuthRule F]
  have h := CodingTheory.one_sub_hammingMinDist_div_le_substitutionProb
    (irreducibleCyclicCode F γ N n) enc hC
  rwa [Fintype.card_fin] at h

/-- Characterization of optimality for the systematic authentication code built from
`irreducibleCyclicCode F γ N n`. -/
theorem isOptimalLinearAuthCode_irreducibleCyclicCode_iff
    {F E S : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Algebra F E] [Fintype S]
    {γ : E} {N n : ℕ} (enc : S ≃ irreducibleCyclicCode F γ N n) :
    CodingTheory.IsOptimalLinearAuthCode (irreducibleCyclicCode F γ N n) enc ↔
      CodingTheory.substitutionProb (irreducibleCyclicAuthRule F γ N n enc) =
        1 - (Set.hammingMinDist (irreducibleCyclicCode F γ N n : Set (Fin n → F)) : ℚ) /
          (n : ℚ) := by
  rw [CodingTheory.isOptimalLinearAuthCode_iff, Fintype.card_fin,
    irreducibleCyclicAuthRule_eq_linearCodeAuthRule]

/-- Characterization of almost-optimality for the systematic authentication code built from
`irreducibleCyclicCode F γ N n`. -/
theorem isAlmostOptimalLinearAuthCode_irreducibleCyclicCode_iff
    {F E S : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Algebra F E] [Fintype S]
    {γ : E} {N n : ℕ} (enc : S ≃ irreducibleCyclicCode F γ N n) :
    CodingTheory.IsAlmostOptimalLinearAuthCode (irreducibleCyclicCode F γ N n) enc ↔
      CodingTheory.substitutionProb (irreducibleCyclicAuthRule F γ N n enc) =
        1 - ((Set.hammingMinDist (irreducibleCyclicCode F γ N n : Set (Fin n → F)) : ℚ) - 1) /
          (n : ℚ) := by
  rw [CodingTheory.isAlmostOptimalLinearAuthCode_iff, Fintype.card_fin,
    irreducibleCyclicAuthRule_eq_linearCodeAuthRule]

end SystematicAuthenticationDefinition

/-! ### Parameters and minimum Hamming distance of $\mathcal{C}_{q-1}$ -/

section CodeSubOneParameters

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]

private lemma one_lt_card_field : 1 < Fintype.card F := Fintype.one_lt_card

private lemma gcd_succ_sub_one_of_even {q : ℕ} (hq : 1 < q) (hq_even : Even q) :
    Nat.gcd (q + 1) (q - 1) = 1 := by
  have hdvd_two : Nat.gcd (q + 1) (q - 1) ∣ 2 := by
    have hsub : (q + 1) - (q - 1) = 2 := by omega
    rw [← hsub]
    exact Nat.dvd_sub (Nat.gcd_dvd_left (q + 1) (q - 1)) (Nat.gcd_dvd_right (q + 1) (q - 1))
  have hdvd_gcd : Nat.gcd (q + 1) (q - 1) ∣ Nat.gcd (q + 1) 2 :=
    Nat.dvd_gcd (Nat.gcd_dvd_left (q + 1) (q - 1)) hdvd_two
  rw [Nat.gcd_comm (q + 1) 2, (hq_even.add_odd odd_one).coprime_two_left.gcd_eq_one] at hdvd_gcd
  exact Nat.eq_one_of_dvd_one hdvd_gcd

private lemma gcd_succ_sub_one_of_odd {q : ℕ} (hq : 1 < q) (hq_odd : Odd q) :
    Nat.gcd (q + 1) (q - 1) = 2 := by
  have hdvd_two : Nat.gcd (q + 1) (q - 1) ∣ 2 := by
    have hsub : (q + 1) - (q - 1) = 2 := by omega
    rw [← hsub]
    exact Nat.dvd_sub (Nat.gcd_dvd_left (q + 1) (q - 1)) (Nat.gcd_dvd_right (q + 1) (q - 1))
  have htwo_dvd : 2 ∣ Nat.gcd (q + 1) (q - 1) := by
    refine Nat.dvd_gcd (even_iff_two_dvd.mp (hq_odd.add_odd odd_one)) ?_
    rcases hq_odd with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  exact Nat.dvd_antisymm hdvd_two htwo_dvd

/-- **Theorem 3 (`\label{teodos}`, dimension)**: for `q = Fintype.card F`, `Fintype.card E = q ^ 2`,
and `IsPrimitiveRoot γ (q ^ 2 - 1)`, the irreducible cyclic code `C_{q-1}` has `F`-dimension `2`. -/
theorem finrank_irreducibleCyclicCode_sub_one
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) :
    Module.finrank F
      (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) = 2 := by
  obtain ⟨hq, _, _, hprod_q, _, _⟩ := quad_cyclotomic_setup hq2 hγ
  rcases Nat.even_or_odd (Fintype.card F) with hq_even | hq_odd
  · exact finrank_irreducibleCyclicCode_of_gcd_eq_one hq2 hγ hprod_q
      (gcd_succ_sub_one_of_even hq hq_even)
  · have hgcd := gcd_succ_sub_one_of_odd hq hq_odd
    exact finrank_irreducibleCyclicCode_of_two_le_gcd hq2 hγ hprod_q
      (by omega) (by omega)

/-- **Theorem 3 (`\label{teodos}`, cardinality)**: `C_{q-1}` has `q ^ 2` codewords. -/
theorem card_irreducibleCyclicCode_sub_one
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) :
    Nat.card (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) =
      Fintype.card F ^ 2 := by
  classical
  let _ : Fintype (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F),
    finrank_irreducibleCyclicCode_sub_one hq2 hγ]

/-- **Theorem 3 (`\label{teodos}`, nontriviality)**: `C_{q-1}` is nontrivial. -/
theorem nontrivial_irreducibleCyclicCode_sub_one
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) :
    Nontrivial (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) := by
  have hq : 1 < Fintype.card F := one_lt_card_field
  have hcard := card_irreducibleCyclicCode_sub_one hq2 hγ
  exact Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; nlinarith)

/-- **Theorem 3 (`\label{teodos}`, minimum distance)**: for `q = Fintype.card F`,
`Fintype.card E = q ^ 2`, and `IsPrimitiveRoot γ (q ^ 2 - 1)`, the minimum Hamming distance of
`C_{q-1}` is `q` when `q` is even and `q - 1` when `q` is odd. -/
theorem hammingMinDist_irreducibleCyclicCode_sub_one [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) :
    Set.hammingMinDist
        (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1) :
          Set (Fin (Fintype.card F + 1) → F)) =
      if Even (Fintype.card F) then Fintype.card F else Fintype.card F - 1 := by
  obtain ⟨hq, _, _, hprod_q, _, _⟩ := quad_cyclotomic_setup hq2 hγ
  rcases Nat.even_or_odd (Fintype.card F) with hq_even | hq_odd
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq_even h)]
    have hu := gcd_succ_sub_one_of_even hq hq_even
    have hw_const : ∀ a : E, a ≠ 0 →
        hammingNorm (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) a) =
          Fintype.card F := by
      intro a ha
      rw [hammingNorm_traceCodeword_of_gcd_eq_one hq2 hγ hprod_q hu ha,
        Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
    let c₁ : Fin (Fintype.card F + 1) → F :=
      traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) 1
    have hc₁_mem : c₁ ∈ irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1) :=
      traceCodeword_mem_irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1) 1
    have hc₁_norm : hammingNorm c₁ = Fintype.card F := hw_const 1 one_ne_zero
    have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hc₁_norm; omega
    have hbot :
        (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)).toAddSubgroup ≠ ⊥ :=
      fun h ↦ hc₁_ne (AddSubgroup.mem_bot.mp (by rw [← h]; exact hc₁_mem))
    refine le_antisymm ?_ ((Set.le_hammingMinDist_iff_hammingNorm hbot).mpr fun v hv hv_ne ↦ ?_)
    · exact (Set.hammingMinDist_le_hammingNorm
        (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)).zero_mem
        hc₁_mem hc₁_ne).trans_eq hc₁_norm
    · obtain ⟨a, rfl⟩ := mem_irreducibleCyclicCode_iff.mp hv
      have ha_ne : a ≠ 0 := fun ha0 ↦ hv_ne (by subst ha0; ext k; simp)
      exact (hw_const a ha_ne).ge
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hq_odd))]
    have hgcd := gcd_succ_sub_one_of_odd hq hq_odd
    have hd := hammingMinDist_irreducibleCyclicCode_of_two_le_gcd hq2 hγ hprod_q
      (by omega) (by omega)
    rw [hd, hgcd, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
    omega

end CodeSubOneParameters

/-! ### Optimality and almost-optimality of authentication codes from $\mathcal{C}_{q-1}$
    (Theorem 6) -/

section TheoremSixOptimality

private lemma wordSymbolCount_traceCodeword_sub_one_le_two
    {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {a : E} (ha : a ≠ 0) (u : F) :
    CodingTheory.wordSymbolCount
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) a) u ≤ 2 := by
  obtain ⟨i, _, rfl⟩ := exists_pow_eq_of_isPrimitiveRoot (by rwa [hq2] : IsPrimitiveRoot γ _) ha
  have hmem : γ ^ i ∈ cyclotomicClass γ (Fintype.card F - 1) i :=
    ⟨0, by rw [mul_zero, add_zero]⟩
  exact wordSymbolCount_traceCodeword_le_two hq2 hγ hα hmem u

private lemma exists_witness_wordSymbolCount_sub_one_eq_two
    {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) :
    ∃ c ∈ irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1),
      c ≠ 0 ∧ ∃ u : F, CodingTheory.wordSymbolCount c u = 2 := by
  classical
  have hq : 1 < Fintype.card F := one_lt_card_field
  have hmem : (1 : E) ∈ cyclotomicClass γ (Fintype.card F - 1) 0 := ⟨0, by simp⟩
  obtain ⟨u₀, hu₀⟩ := exists_wordSymbolCount_traceCodeword_eq_two hq2 hγ hα hmem
  let c₀ : Fin (Fintype.card F + 1) → F :=
    traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) 1
  have hc₀_cnt : CodingTheory.wordSymbolCount c₀ u₀ = 2 := hu₀
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    rw [h0] at hc₀_cnt
    have hc₀_const :
        CodingTheory.wordSymbolCount (fun _ : Fin (Fintype.card F + 1) ↦ (0 : F)) u₀ = 2 :=
      hc₀_cnt
    rw [CodingTheory.wordSymbolCount_const, Fintype.card_fin] at hc₀_const
    split_ifs at hc₀_const
    omega
  exact ⟨c₀,
    traceCodeword_mem_irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1) 1,
    hc₀_ne, u₀, hc₀_cnt⟩

private lemma two_div_succ_eq_one_sub {q : ℚ} (hq1 : q + 1 ≠ 0) :
    (2 : ℚ) / (q + 1) = 1 - (q - 1) / (q + 1) := by
  field_simp
  ring

/-- **Theorem 6 (`\label{teoocho}`, first part)**: for `q = Fintype.card F`,
`Fintype.card E = q ^ 2`, `IsPrimitiveRoot γ (q ^ 2 - 1)`, `algebraMap F E α = γ ^ (q + 1)`, and
any source bijection `enc : S ≃ irreducibleCyclicCode F γ (q - 1) (q + 1)`, the maximum
substitution attack success probability of the systematic Cartesian authentication code based on
`C_{q-1}` is `2 / (q + 1)`. -/
theorem substitutionProb_irreducibleCyclicCode_sub_one
    {F E S : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] [Fintype S]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1))
    (enc : S ≃ irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) :
    CodingTheory.substitutionProb
        (irreducibleCyclicAuthRule F γ (Fintype.card F - 1) (Fintype.card F + 1) enc) =
      (2 : ℚ) / ((Fintype.card F : ℚ) + 1) := by
  have heq := CodingTheory.substitutionProb_linearCodeAuthRule_eq_div_of_bounds
    (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) enc (m := 2)
    (fun c hc hc_ne u ↦ by
      obtain ⟨a, rfl⟩ := mem_irreducibleCyclicCode_iff.mp hc
      have ha_ne : a ≠ 0 := fun ha0 ↦ hc_ne (by subst ha0; ext k; simp)
      exact wordSymbolCount_traceCodeword_sub_one_le_two hq2 hγ hα ha_ne u)
    (exists_witness_wordSymbolCount_sub_one_eq_two hq2 hγ hα)
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at heq
  exact heq

/-- **Theorem 6 (`\label{teoocho}`, second part, odd `q`)**: when `q = Fintype.card F` is odd,
the systematic Cartesian authentication code based on `C_{q-1}` is optimal (and not almost
optimal). -/
theorem isOptimalLinearAuthCode_irreducibleCyclicCode_sub_one_of_odd
    {F E S : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] [Finite S]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    (enc : S ≃ irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) :
    CodingTheory.IsOptimalLinearAuthCode
        (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) enc ∧
      ¬ CodingTheory.IsAlmostOptimalLinearAuthCode
        (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) enc := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have hq : 1 < Fintype.card F := one_lt_card_field
  have hps := substitutionProb_irreducibleCyclicCode_sub_one hq2 hγ hα enc
  have hd := hammingMinDist_irreducibleCyclicCode_sub_one hq2 hγ
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hq_odd))] at hd
  have hopt : CodingTheory.IsOptimalLinearAuthCode
      (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) enc := by
    rw [isOptimalLinearAuthCode_irreducibleCyclicCode_iff, hps, hd,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_add, Nat.cast_one]
    exact two_div_succ_eq_one_sub (by positivity)
  have : Nonempty (Fin (Fintype.card F + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  exact ⟨hopt, hopt.not_isAlmostOptimalLinearAuthCode⟩

/-- **Theorem 6 (`\label{teoocho}`, second part, even `q`)**: when `q = Fintype.card F` is even,
the systematic Cartesian authentication code based on `C_{q-1}` is almost optimal (and not
optimal). -/
theorem isAlmostOptimalLinearAuthCode_irreducibleCyclicCode_sub_one_of_even
    {F E S : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] [Finite S]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_even : Even (Fintype.card F))
    (enc : S ≃ irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) :
    CodingTheory.IsAlmostOptimalLinearAuthCode
        (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) enc ∧
      ¬ CodingTheory.IsOptimalLinearAuthCode
        (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) enc := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have hps := substitutionProb_irreducibleCyclicCode_sub_one hq2 hγ hα enc
  have hd := hammingMinDist_irreducibleCyclicCode_sub_one hq2 hγ
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq_even h)] at hd
  have halmost : CodingTheory.IsAlmostOptimalLinearAuthCode
      (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) enc := by
    rw [isAlmostOptimalLinearAuthCode_irreducibleCyclicCode_iff, hps, hd,
      Nat.cast_add, Nat.cast_one]
    exact two_div_succ_eq_one_sub (by positivity)
  have : Nonempty (Fin (Fintype.card F + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  exact ⟨halmost, fun hopt ↦ hopt.not_isAlmostOptimalLinearAuthCode halmost⟩

/-- **Theorem 6 (`\label{teoocho}`, combined summary)**: for `q = Fintype.card F`,
`Fintype.card E = q ^ 2`, `IsPrimitiveRoot γ (q ^ 2 - 1)`, `algebraMap F E α = γ ^ (q + 1)`, and
any source bijection `enc : S ≃ irreducibleCyclicCode F γ (q - 1) (q + 1)`, the systematic
Cartesian authentication code built from `C_{q-1}` has impersonation probability `1 / q`,
substitution probability `2 / (q + 1)`, is optimal (and not almost optimal) when `q` is odd, and
is almost optimal (and not optimal) when `q` is even. -/
theorem auth_code_irreducibleCyclicCode_sub_one
    {F E S : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] [Fintype S]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1))
    (enc : S ≃ irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) :
    CodingTheory.impersonationProb
        (irreducibleCyclicAuthRule F γ (Fintype.card F - 1) (Fintype.card F + 1) enc) =
      (1 : ℚ) / (Fintype.card F : ℚ) ∧
    CodingTheory.substitutionProb
        (irreducibleCyclicAuthRule F γ (Fintype.card F - 1) (Fintype.card F + 1) enc) =
      (2 : ℚ) / ((Fintype.card F : ℚ) + 1) ∧
    (Odd (Fintype.card F) →
      CodingTheory.IsOptimalLinearAuthCode
        (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) enc ∧
      ¬ CodingTheory.IsAlmostOptimalLinearAuthCode
        (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) enc) ∧
    (Even (Fintype.card F) →
      CodingTheory.IsAlmostOptimalLinearAuthCode
        (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) enc ∧
      ¬ CodingTheory.IsOptimalLinearAuthCode
        (irreducibleCyclicCode F γ (Fintype.card F - 1) (Fintype.card F + 1)) enc) :=
  ⟨impersonationProb_irreducibleCyclicCode (Nat.succ_pos (Fintype.card F)) enc,
   substitutionProb_irreducibleCyclicCode_sub_one hq2 hγ hα enc,
   fun hq_odd ↦ isOptimalLinearAuthCode_irreducibleCyclicCode_sub_one_of_odd hq2 hγ hα hq_odd enc,
   fun hq_even ↦
     isAlmostOptimalLinearAuthCode_irreducibleCyclicCode_sub_one_of_even hq2 hγ hα hq_even enc⟩

end TheoremSixOptimality

end Papers.arxiv_2506_11349
