module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Armstrong-Goodall, Yvain Bruned,
   "Birkhoff normal form via decorated trees", arXiv:2505.04547 (arXiv:2505.04547v1),
   https://arxiv.org/abs/2505.04547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04547.CubicNLS

/-!
# Birkhoff Normal Form Reduction, Truncation Operators, and Recursive Symplectic Generators

Formalizes Section 3 (`Birkhoff_paper.tex:1001-1085`) of Jacob Armstrong-Goodall and Yvain Bruned,
*Birkhoff normal form via decorated trees* (`arXiv:2505.04547v1`), under standard Lean axioms.

## Main declarations
* `formalFlowComp`, `truncatedFlowComp`, `formalFlowCompChain`, `truncDeg_formalFlowComp`,
  `truncDeg_formalFlowComp_of_truncDeg`, `truncSeqSet`, `seqMultFactorial`, `nestedSeqBracket`,
  `truncationTerm`, `truncSeqSet_three_three`, `truncationTerm_three_three_eq`,
  `truncDeg_formalFlowCompChain_eq`.
* `bnfIteratedHamiltonian`, `bnfGenerator`, `bnfHamiltonian`, `bnfResonantPart`,
  `bnfHamiltonian_eq_bnfResonantPart_add_sum`, `bnfGenerator_eq_nonResPhaseFilter_truncationTerm`,
  `bnfGenerator_one`, `bnfHamiltonian_one_three`, `bnfGenerator_two`, `bnfHamiltonian_two_four`,
  `bnfGenerator_three`, `bnfGenerator_three_substituted`.

## Source correspondence
* Section 3 (`Birkhoff_paper.tex:1001-1085`), Eq., Definition
  (`\label{def::truncation-term}`, `1044-1060`), and Definition (`1061-1070`).

## Formalization Notes
* In `Birkhoff_paper.tex:1068`, `\deg R_n^m(H_0) = 2m + 2` and `\deg R_n^m(H_1) = 2m + 4`,
  giving `\sum_{k=n+2}^\ell (R_n^{k-1}(H_0) + R_n^{k-2}(H_1))`
  (`bnfHamiltonian_eq_bnfResonantPart_add_sum`).
* In `Birkhoff_paper.tex:1073`,
  `F_n = -\mathcal{F}_{n+1,N}(k)(R_{n-1}^n(H_0) + R_{n-1}^{n-1}(H_1))` multiplies by real
  `-1 / (2\Phi_{n+1})` rather than dividing by `(i/2)\Phi_{n+1}` (`nonResPhaseFilter`); see
  `bnfGenerator_eq_nonResPhaseFilter_truncationTerm` and
  `bnfGenerator_two_literal_1073_counterexample` in `ErrataWitnesses.lean`.
* In `Birkhoff_paper.tex:1032, 1077-1084`, `\mathscr{H}_2` omits two brackets and `F_3`
  double-counts `{{H_0, F_1}, F_2}_\Phi^{non-res}` while dropping half of `F_2` on substitution;
  see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_04547

open scoped BigOperators

/-! ### Part 1: Formal Lie-Series Flow Composition (`exp(ad_F) G`) -/

/-- Iterated formal Fourier Poisson brackets preserve momentum conservation. -/
theorem isMomentumConserving_iteratedBracket {d : ℕ} {G F : FourierSeries d}
    (hG : IsMomentumConserving G) (hF : IsMomentumConserving F) (k : ℕ) :
    IsMomentumConserving (iteratedBracket fourierPoissonBracket G F k) := by
  induction k with
  | zero => simpa using hG
  | succ _ ih => simpa using isMomentumConserving_fourierPoissonBracket ih hF
/-- Iterated brackets of homogeneous series (`r, s ≥ 2`) have degree `r + k * (s - 2)`. -/
theorem isHomogeneousOfDeg_iteratedBracket {d : ℕ} {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {G F : FourierSeries d} (hG : IsHomogeneousOfDeg r G) (hF : IsHomogeneousOfDeg s F) (k : ℕ) :
    IsHomogeneousOfDeg (r + k * (s - 2)) (iteratedBracket fourierPoissonBracket G F k) := by
  induction k with
  | zero => simpa using hG
  | succ k ih => simpa [(show r + k * (s - 2) + s - 2 = r + (k + 1) * (s - 2) by
      rw [Nat.succ_mul]; omega)] using isHomogeneousOfDeg_fourierPoissonBracket ih hF
/-- Iterated brackets supported from `r` and `s ≥ 2` are supported from `r + k * (s - 2)`. -/
theorem isSupportedFromDeg_iteratedBracket {d : ℕ} {r s : ℕ} (hs : 2 ≤ s) {G F : FourierSeries d}
    (hG : IsSupportedFromDeg r G) (hF : IsSupportedFromDeg s F) (k : ℕ) :
    IsSupportedFromDeg (r + k * (s - 2)) (iteratedBracket fourierPoissonBracket G F k) := by
  induction k with
  | zero => simpa using hG
  | succ k ih => simpa [(show r + k * (s - 2) + s - 2 = r + (k + 1) * (s - 2) by
      rw [Nat.succ_mul]; omega)] using isSupportedFromDeg_fourierPoissonBracket ih hF
/-- Formal Lie-series composition `G ∘ F = ∑_{k ≥ 0} (1 / k!) {G, F}^k` along the flow of `F`. -/
noncomputable def formalFlowComp {d : ℕ} (G F : FourierSeries d) : FourierSeries d := fun μ ↦
  ∑' k : ℕ, MvPowerSeries.coeff μ ((k.factorial : ℂ)⁻¹ •
    iteratedBracket fourierPoissonBracket G F k)
/-- Monomial coefficient formula for `formalFlowComp`. -/
@[simp] theorem coeff_formalFlowComp {d : ℕ} (G F : FourierSeries d) (μ : FourierVar d →₀ ℕ) :
    MvPowerSeries.coeff μ (formalFlowComp G F) = ∑' k : ℕ, MvPowerSeries.coeff μ
      ((k.factorial : ℂ)⁻¹ • iteratedBracket fourierPoissonBracket G F k) := by rfl
/-- Degree-`2ℓ` truncated Lie-series flow composition keeping brackets up to depth `ℓ`. -/
noncomputable def truncatedFlowComp {d : ℕ} (ℓ : ℕ) (G F : FourierSeries d) : FourierSeries d :=
  truncDeg ℓ (∑ k ∈ Finset.range (ℓ + 1), (k.factorial : ℂ)⁻¹ •
    iteratedBracket fourierPoissonBracket G F k)
/-- Definitional equation for `truncatedFlowComp`. -/
theorem truncatedFlowComp_def {d : ℕ} (ℓ : ℕ) (G F : FourierSeries d) : truncatedFlowComp ℓ G F =
    truncDeg ℓ (∑ k ∈ Finset.range (ℓ + 1), (k.factorial : ℂ)⁻¹ •
      iteratedBracket fourierPoissonBracket G F k) := by rfl
private lemma coeff_iteratedBracket_eq_zero_of_lt {d : ℕ} (G : FourierSeries d)
    {F : FourierSeries d} (hF : IsSupportedFromDeg 4 F) {μ : FourierVar d →₀ ℕ} {k : ℕ}
    (hk : monomialDeg μ < 2 * k) :
    MvPowerSeries.coeff μ (iteratedBracket fourierPoissonBracket G F k) = 0 := by
  have hsupp := isSupportedFromDeg_iteratedBracket (by decide : 2 ≤ 4)
    ((isSupportedFromDeg_iff 0 G).mpr fun _ _ ↦ Nat.zero_le _) hF k
  by_contra hnz; have := (isSupportedFromDeg_iff _ _).mp hsupp μ hnz; omega
/-- Local finiteness of `formalFlowComp G F` when `F` is supported in degrees `≥ 4`. -/
theorem coeff_formalFlowComp_eq_sum_of_lt {d : ℕ} (G : FourierSeries d) {F : FourierSeries d}
    (hF : IsSupportedFromDeg 4 F) {μ : FourierVar d →₀ ℕ} {M : ℕ} (hμ : monomialDeg μ < 2 * M) :
    MvPowerSeries.coeff μ (formalFlowComp G F) = ∑ k ∈ Finset.range M, MvPowerSeries.coeff μ
      ((k.factorial : ℂ)⁻¹ • iteratedBracket fourierPoissonBracket G F k) := by
  rw [coeff_formalFlowComp]; refine tsum_eq_sum fun k hk ↦ ?_; rw [Finset.mem_range, not_lt] at hk
  rw [map_smul, coeff_iteratedBracket_eq_zero_of_lt G hF (by omega), smul_zero]
/-- Truncating `formalFlowComp G F` at degree `2ℓ` coincides with `truncatedFlowComp ℓ G F`. -/
theorem truncDeg_formalFlowComp {d : ℕ} (ℓ : ℕ) (G : FourierSeries d) {F : FourierSeries d}
    (hF : IsSupportedFromDeg 4 F) : truncDeg ℓ (formalFlowComp G F) = truncatedFlowComp ℓ G F := by
  ext μ; rw [coeff_truncDeg, truncatedFlowComp_def, coeff_truncDeg]; split_ifs with hle
  · rw [coeff_formalFlowComp_eq_sum_of_lt G hF (M := ℓ + 1) (by omega), map_sum]
  · rfl
private lemma truncDeg_fourierPoissonBracket_congr_left {d : ℕ} (ℓ : ℕ) {f₁ f₂ g : FourierSeries d}
    (hfg : truncDeg ℓ f₁ = truncDeg ℓ f₂) (hg : IsSupportedFromDeg 2 g) :
    truncDeg ℓ (fourierPoissonBracket f₁ g) = truncDeg ℓ (fourierPoissonBracket f₂ g) := by
  have hmul (v₁ v₂ : FourierVar d) (m : FourierVar d →₀ ℕ) (hm : monomialDeg m ≤ 2 * ℓ) :
      MvPowerSeries.coeff m (MvPowerSeries.pderiv (R := ℂ) v₁ f₁ *
        MvPowerSeries.pderiv (R := ℂ) v₂ g) = MvPowerSeries.coeff m
        (MvPowerSeries.pderiv (R := ℂ) v₁ f₂ * MvPowerSeries.pderiv (R := ℂ) v₂ g) := by
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    by_cases hg0 : MvPowerSeries.coeff p.2 (MvPowerSeries.pderiv (R := ℂ) v₂ g) = 0
    · simp [hg0]
    · rw [MvPowerSeries.coeff_pderiv] at hg0
      have hd2 := (isSupportedFromDeg_iff 2 g).mp hg _ (left_ne_zero_of_mul hg0)
      have hpm := congrArg monomialDeg (Finset.mem_antidiagonal.mp hp)
      rw [map_add, monomialDeg_single] at hd2; rw [map_add] at hpm
      have hd1 : monomialDeg (p.1 + Finsupp.single v₁ 1) ≤ 2 * ℓ := by
        rw [map_add, monomialDeg_single]; omega
      have hc := congrArg (MvPowerSeries.coeff (p.1 + Finsupp.single v₁ 1)) hfg
      simp only [coeff_truncDeg, hd1, ↓reduceIte] at hc; simp [MvPowerSeries.coeff_pderiv, hc]
  ext m; simp only [coeff_truncDeg]; split_ifs with hm
  · simp only [coeff_fourierPoissonBracket]; congr 1; ext k
    rw [map_sub, map_sub, hmul (.inl k) (.inr k) m hm, hmul (.inr k) (.inl k) m hm]
  · rfl
private lemma truncDeg_iteratedBracket_congr_left {d : ℕ} (ℓ : ℕ) {G₁ G₂ F : FourierSeries d}
    (hG : truncDeg ℓ G₁ = truncDeg ℓ G₂) (hF : IsSupportedFromDeg 2 F) (k : ℕ) :
    truncDeg ℓ (iteratedBracket fourierPoissonBracket G₁ F k) =
      truncDeg ℓ (iteratedBracket fourierPoissonBracket G₂ F k) := by
  induction k with
  | zero => simpa using hG
  | succ _ ih => simp [truncDeg_fourierPoissonBracket_congr_left ℓ ih hF]
/-- Up to degree `2ℓ`, `formalFlowComp G F` (`IsSupportedFromDeg 4 F`) depends on `truncDeg ℓ G`. -/
theorem truncDeg_formalFlowComp_of_truncDeg {d : ℕ} (ℓ : ℕ) (G : FourierSeries d)
    {F : FourierSeries d} (hF : IsSupportedFromDeg 4 F) :
    truncDeg ℓ (formalFlowComp G F) = truncDeg ℓ (formalFlowComp (truncDeg ℓ G) F) := by
  rw [truncDeg_formalFlowComp ℓ G hF, truncDeg_formalFlowComp ℓ (truncDeg ℓ G) hF,
    truncatedFlowComp_def, truncatedFlowComp_def, truncDeg_sum, truncDeg_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [truncDeg_smul, truncDeg_smul,
    truncDeg_iteratedBracket_congr_left ℓ (by rw [truncDeg_truncDeg, min_self])
      (isSupportedFromDeg_mono (by decide) hF) k]
private lemma iteratedBracket_zero_left_fourier {d : ℕ} (F : FourierSeries d) (k : ℕ) :
    iteratedBracket fourierPoissonBracket 0 F k = 0 := by induction k <;> simp [*]
private lemma iteratedBracket_smul_left_fourier {d : ℕ} (c : ℂ) (G F : FourierSeries d) (k : ℕ) :
    iteratedBracket fourierPoissonBracket (c • G) F k =
      c • iteratedBracket fourierPoissonBracket G F k := by
  induction k <;> simp [*, fourierPoissonBracket_smul_left]
private lemma iteratedBracket_add_left_fourier {d : ℕ} (G₁ G₂ : FourierSeries d)
    {F : FourierSeries d} (hF : IsMomentumConserving F) (k : ℕ) :
    iteratedBracket fourierPoissonBracket (G₁ + G₂) F k =
      iteratedBracket fourierPoissonBracket G₁ F k +
        iteratedBracket fourierPoissonBracket G₂ F k := by
  induction k <;> simp [*, fourierPoissonBracket_add_left_of_right _ _ hF]
private lemma iteratedBracket_sum_left_fourier {d : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → FourierSeries d) {F : FourierSeries d} (hF : IsMomentumConserving F) (k : ℕ) :
    iteratedBracket fourierPoissonBracket (∑ i ∈ s, g i) F k =
      ∑ i ∈ s, iteratedBracket fourierPoissonBracket (g i) F k := by
  classical induction s using Finset.induction_on with
  | empty => simp [iteratedBracket_zero_left_fourier]
  | insert _ _ ha ih =>
    rw [Finset.sum_insert ha, iteratedBracket_add_left_fourier _ _ hF, ih, Finset.sum_insert ha]
/-- Composing the zero Hamiltonian with any formal generator yields `0`. -/
@[simp] theorem formalFlowComp_zero_left {d : ℕ} (F : FourierSeries d) : formalFlowComp 0 F = 0 :=
  by ext μ; simp [iteratedBracket_zero_left_fourier]
/-- Complex scalar linearity of `formalFlowComp` in its first argument. -/
theorem formalFlowComp_smul_left {d : ℕ} (c : ℂ) (G F : FourierSeries d) :
    formalFlowComp (c • G) F = c • formalFlowComp G F := by
  ext μ; simp only [coeff_formalFlowComp, iteratedBracket_smul_left_fourier, smul_comm _ c,
    map_smul, smul_eq_mul, tsum_mul_left]
/-- Additivity of `formalFlowComp` in its first argument for quartic momentum-conserving `F`. -/
theorem formalFlowComp_add_left {d : ℕ} (G₁ G₂ : FourierSeries d) {F : FourierSeries d}
    (hF : IsSupportedFromDeg 4 F) (hFm : IsMomentumConserving F) :
    formalFlowComp (G₁ + G₂) F = formalFlowComp G₁ F + formalFlowComp G₂ F := by
  ext μ; have hlt : monomialDeg μ < 2 * (monomialDeg μ + 1) := by omega
  rw [map_add, coeff_formalFlowComp_eq_sum_of_lt (G₁ + G₂) hF hlt,
    coeff_formalFlowComp_eq_sum_of_lt G₁ hF hlt, coeff_formalFlowComp_eq_sum_of_lt G₂ hF hlt,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [iteratedBracket_add_left_fourier G₁ G₂ hFm k, smul_add, map_add]
/-- Finite-sum linearity of `formalFlowComp` in its first argument. -/
theorem formalFlowComp_sum_left {d : ℕ} {ι : Type*} (s : Finset ι) (g : ι → FourierSeries d)
    {F : FourierSeries d} (hF : IsSupportedFromDeg 4 F) (hFm : IsMomentumConserving F) :
    formalFlowComp (∑ i ∈ s, g i) F = ∑ i ∈ s, formalFlowComp (g i) F := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih =>
    rw [Finset.sum_insert ha, formalFlowComp_add_left _ _ hF hFm, ih, Finset.sum_insert ha]
private lemma coeff_formalFlowComp_eq_zero {d : ℕ} {G F : FourierSeries d} {μ : FourierVar d →₀ ℕ}
    (hz : ∀ k : ℕ, MvPowerSeries.coeff μ (iteratedBracket fourierPoissonBracket G F k) = 0) :
    MvPowerSeries.coeff μ (formalFlowComp G F) = 0 := by simp [coeff_formalFlowComp, hz]
/-- `formalFlowComp` preserves momentum conservation. -/
theorem isMomentumConserving_formalFlowComp {d : ℕ} {G F : FourierSeries d}
    (hG : IsMomentumConserving G) (hF : IsMomentumConserving F) :
    IsMomentumConserving (formalFlowComp G F) := (isMomentumConserving_iff _).mpr fun μ hμ ↦ by
  by_contra hne
  exact hμ (coeff_formalFlowComp_eq_zero fun k ↦ not_not.mp
    (mt ((isMomentumConserving_iff _).mp (isMomentumConserving_iteratedBracket hG hF k) μ) hne))
/-- `formalFlowComp` preserves lower degree bounds `IsSupportedFromDeg r`. -/
theorem isSupportedFromDeg_formalFlowComp {d : ℕ} {r : ℕ} {G F : FourierSeries d}
    (hG : IsSupportedFromDeg r G) (hF : IsSupportedFromDeg 4 F) :
    IsSupportedFromDeg r (formalFlowComp G F) := (isSupportedFromDeg_iff _ _).mpr fun μ hμ ↦ by
  by_contra hlt; exact hμ (coeff_formalFlowComp_eq_zero fun k ↦ not_not.mp fun hnz ↦ hlt
    (le_trans (Nat.le_add_right _ _) ((isSupportedFromDeg_iff _ _).mp
      (isSupportedFromDeg_iteratedBracket (by decide : 2 ≤ 4) hG hF k) μ hnz)))
/-- Left-associated chain `(…((G ∘ F₁) ∘ F₂)… ∘ F_n)` of formal Hamiltonian flow compositions. -/
noncomputable def formalFlowCompChain {d : ℕ} (G : FourierSeries d)
    (Fs : List (FourierSeries d)) : FourierSeries d := Fs.foldl formalFlowComp G
/-- Empty generator chain leaves `G` unchanged. -/
@[simp] theorem formalFlowCompChain_nil {d : ℕ} (G : FourierSeries d) :
    formalFlowCompChain G [] = G := by rfl
/-- Prepending `F` to a generator chain composes `G` with `F` first. -/
@[simp] theorem formalFlowCompChain_cons {d : ℕ} (G F : FourierSeries d)
    (Fs : List (FourierSeries d)) :
    formalFlowCompChain G (F :: Fs) = formalFlowCompChain (formalFlowComp G F) Fs := by rfl
/-- Concatenating two generator chains composes sequentially along each chain. -/
@[simp] theorem formalFlowCompChain_append {d : ℕ} (G : FourierSeries d)
    (Fs₁ Fs₂ : List (FourierSeries d)) : formalFlowCompChain G (Fs₁ ++ Fs₂) =
      formalFlowCompChain (formalFlowCompChain G Fs₁) Fs₂ := List.foldl_append
private lemma formalFlowCompChain_add_left {d : ℕ} (G₁ G₂ : FourierSeries d)
    (Fs : List (FourierSeries d))
    (hFs : ∀ F ∈ Fs, IsSupportedFromDeg 4 F ∧ IsMomentumConserving F) :
    formalFlowCompChain (G₁ + G₂) Fs = formalFlowCompChain G₁ Fs + formalFlowCompChain G₂ Fs := by
  induction Fs generalizing G₁ G₂ with
  | nil => rfl
  | cons F Fs ih =>
    rw [formalFlowCompChain_cons, formalFlowComp_add_left G₁ G₂ (hFs F List.mem_cons_self).1
      (hFs F List.mem_cons_self).2, ih _ _ fun F' hF' ↦ hFs F' (List.mem_cons_of_mem F hF'),
      formalFlowCompChain_cons, formalFlowCompChain_cons]

/-! ### Part 2: Non-Decreasing Partition Sequences and Truncation Operators `R_n^m` -/

private def listsUpToLen (S : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | L + 1 => insert [] (S.biUnion fun a ↦
      (listsUpToLen S L).map ⟨List.cons a, fun _ _ h ↦ (List.cons.inj h).2⟩)
private lemma mem_listsUpToLen_iff {S : Finset ℕ} :
    ∀ {L : ℕ} {z : List ℕ}, z ∈ listsUpToLen S L ↔ z.length ≤ L ∧ ∀ x ∈ z, x ∈ S
  | 0, z => by
    simp only [listsUpToLen, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, by simp [h]⟩, And.left⟩
  | _ + 1, [] => by simp [listsUpToLen]
  | _ + 1, b :: tl => by
    simp only [listsUpToLen, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
      Finset.mem_map, List.length_cons, Nat.add_le_add_iff_right, List.mem_cons, forall_eq_or_imp]
    refine ⟨?_, fun ⟨hlen, hb, htl⟩ ↦ ⟨b, hb, tl, mem_listsUpToLen_iff.mpr ⟨hlen, htl⟩, rfl⟩⟩
    rintro ⟨a, ha, l, hl, heq⟩; injection heq with hab hltl; subst hab hltl
    exact ⟨(mem_listsUpToLen_iff.mp hl).1, ha, (mem_listsUpToLen_iff.mp hl).2⟩
private lemma length_le_sum_of_one_le : ∀ {z : List ℕ}, (∀ x ∈ z, 1 ≤ x) → z.length ≤ z.sum
  | [], _ => Nat.zero_le 0
  | a :: tl, h => by
    have := h a List.mem_cons_self
    have := length_le_sum_of_one_le fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons]; omega
/-- Finite set `s_n^m` of non-decreasing sequences in `{1, …, n}` whose entries sum to `m`. -/
def truncSeqSet (n m : ℕ) : Finset (List ℕ) :=
  (listsUpToLen (Finset.Icc 1 n) m).filter fun z ↦ z.Pairwise (· ≤ ·) ∧ z.sum = m
/-- Characterization of membership in `truncSeqSet n m`. -/
@[simp] theorem mem_truncSeqSet_iff {n m : ℕ} {z : List ℕ} :
    z ∈ truncSeqSet n m ↔ z.Pairwise (· ≤ ·) ∧ (∀ x ∈ z, 1 ≤ x ∧ x ≤ n) ∧ z.sum = m := by
  simp only [truncSeqSet, Finset.mem_filter, mem_listsUpToLen_iff, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, hx⟩, hp, hs⟩ ↦ ⟨hp, hx, hs⟩,
    fun ⟨hp, hx, hs⟩ ↦ ⟨⟨hs ▸ length_le_sum_of_one_le fun x h ↦ (hx x h).1, hx⟩, hp, hs⟩⟩
/-- At total weight `m = 0`, `truncSeqSet n 0` consists solely of `[]`. -/
@[simp] theorem truncSeqSet_zero_right (n : ℕ) : truncSeqSet n 0 = {[]} := by
  ext z; simp only [mem_truncSeqSet_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hx, hs⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  have hlen := length_le_sum_of_one_le fun x h ↦ (hx x h).1
  rwa [hs, Nat.le_zero, List.length_eq_zero_iff] at hlen
private lemma truncSeqSet_eq_of_le {m n₁ n₂ : ℕ} (h₁ : m ≤ n₁) (h₂ : m ≤ n₂) :
    truncSeqSet n₁ m = truncSeqSet n₂ m := by
  have hsub {a b : ℕ} (hb : m ≤ b) : truncSeqSet a m ⊆ truncSeqSet b m := fun z hz ↦ by
    obtain ⟨hp, hx, hs⟩ := mem_truncSeqSet_iff.mp hz
    exact mem_truncSeqSet_iff.mpr ⟨hp, fun x h ↦ ⟨(hx x h).1, (List.le_sum_of_mem h).trans
      (hs.le.trans hb)⟩, hs⟩
  exact Finset.Subset.antisymm (hsub h₂) (hsub h₁)
/-- Multiplicity-factorial weight `c_z = ∏_{a ∈ z} (mult_z(a))!` of a sequence `z`. -/
def seqMultFactorial (z : List ℕ) : ℕ := (z.dedup.map fun a ↦ (z.count a).factorial).prod
/-- Equivalent `Finset.prod` expression for `seqMultFactorial z` over `z.toFinset`. -/
theorem seqMultFactorial_eq_prod_toFinset (z : List ℕ) :
    seqMultFactorial z = ∏ a ∈ z.toFinset, (z.count a).factorial := by
  rw [seqMultFactorial, ← List.prod_toFinset _ (List.nodup_dedup z), List.toFinset_dedup]
/-- Strict positivity of `seqMultFactorial z`. -/
theorem seqMultFactorial_pos (z : List ℕ) : 0 < seqMultFactorial z := by
  rw [seqMultFactorial_eq_prod_toFinset]; exact Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
/-- `seqMultFactorial` of the empty sequence is `1`. -/
@[simp] theorem seqMultFactorial_nil : seqMultFactorial [] = 1 := by decide
/-- Right-nested Poisson bracket `{G, F_z}^{q(z)}` along a generator index sequence `z`. -/
noncomputable def nestedSeqBracket {d : ℕ} (F : ℕ → FourierSeries d) (G : FourierSeries d)
    (z : List ℕ) : FourierSeries d := z.foldl (fun acc i ↦ fourierPoissonBracket acc (F i)) G
/-- Empty index sequence leaves `G` unchanged in `nestedSeqBracket`. -/
@[simp] theorem nestedSeqBracket_nil {d : ℕ} (F : ℕ → FourierSeries d) (G : FourierSeries d) :
    nestedSeqBracket F G [] = G := by rfl
/-- Step equation for `nestedSeqBracket` on a `cons` list. -/
@[simp] theorem nestedSeqBracket_cons {d : ℕ} (F : ℕ → FourierSeries d) (G : FourierSeries d)
    (i : ℕ) (z : List ℕ) :
    nestedSeqBracket F G (i :: z) = nestedSeqBracket F (fourierPoissonBracket G (F i)) z := by rfl
/-- Concatenation law for `nestedSeqBracket`. -/
@[simp] theorem nestedSeqBracket_append {d : ℕ} (F : ℕ → FourierSeries d) (G : FourierSeries d)
    (z₁ z₂ : List ℕ) : nestedSeqBracket F G (z₁ ++ z₂) =
      nestedSeqBracket F (nestedSeqBracket F G z₁) z₂ := List.foldl_append
private lemma nestedSeqBracket_replicate {d : ℕ} (F : ℕ → FourierSeries d) (G : FourierSeries d)
    (i k : ℕ) : nestedSeqBracket F G (List.replicate k i) =
      iteratedBracket fourierPoissonBracket G (F i) k := by
  induction k <;> simp [*, List.replicate_succ']
private lemma nestedSeqBracket_add {d : ℕ} (F : ℕ → FourierSeries d) (G₁ G₂ : FourierSeries d)
    {z : List ℕ} (hF : ∀ i ∈ z, IsMomentumConserving (F i)) :
    nestedSeqBracket F (G₁ + G₂) z = nestedSeqBracket F G₁ z + nestedSeqBracket F G₂ z := by
  induction z generalizing G₁ G₂ with
  | nil => rfl
  | cons i _ ih => rw [nestedSeqBracket_cons,
      fourierPoissonBracket_add_left_of_right _ _ (hF i List.mem_cons_self),
      ih _ _ fun j hj ↦ hF j (List.mem_cons_of_mem i hj), nestedSeqBracket_cons,
      nestedSeqBracket_cons]
private lemma isHomogeneousOfDeg_nestedSeqBracket {d : ℕ} {F : ℕ → FourierSeries d} {n : ℕ}
    (hF : ∀ i, 1 ≤ i → i ≤ n → IsHomogeneousOfDeg (2 * i + 2) (F i)) :
    ∀ {z : List ℕ} {r : ℕ} {G : FourierSeries d}, (∀ x ∈ z, 1 ≤ x ∧ x ≤ n) → 2 ≤ r →
      IsHomogeneousOfDeg r G → IsHomogeneousOfDeg (r + 2 * z.sum) (nestedSeqBracket F G z)
  | [], _, _, _, _, hG => by simpa using hG
  | a :: tl, r, G, hz, hr, hG => by
    have ha := hz a List.mem_cons_self
    have hstep := isHomogeneousOfDeg_fourierPoissonBracket hG (hF a ha.1 ha.2)
    rw [show r + (2 * a + 2) - 2 = r + 2 * a by omega] at hstep
    have hrec := isHomogeneousOfDeg_nestedSeqBracket hF
      (fun x hx ↦ hz x (List.mem_cons_of_mem a hx)) (by omega) hstep
    rwa [show r + 2 * a + 2 * tl.sum = r + 2 * (a :: tl).sum by simp [List.sum_cons]; omega] at hrec
private lemma isSupportedFromDeg_nestedSeqBracket {d : ℕ} {F : ℕ → FourierSeries d} {n : ℕ}
    (hF : ∀ i, 1 ≤ i → i ≤ n → IsHomogeneousOfDeg (2 * i + 2) (F i)) :
    ∀ {z : List ℕ} {r : ℕ} {G : FourierSeries d}, (∀ x ∈ z, 1 ≤ x ∧ x ≤ n) →
      IsSupportedFromDeg r G → IsSupportedFromDeg (r + 2 * z.sum) (nestedSeqBracket F G z)
  | [], _, _, _, hG => by simpa using hG
  | a :: tl, r, G, hz, hG => by
    have ha := hz a List.mem_cons_self
    have hstep := isSupportedFromDeg_fourierPoissonBracket hG
      (isSupportedFromDeg_of_isHomogeneousOfDeg (le_refl _) (hF a ha.1 ha.2))
    rw [show r + (2 * a + 2) - 2 = r + 2 * a by omega] at hstep
    have hrec := isSupportedFromDeg_nestedSeqBracket hF
      (fun x hx ↦ hz x (List.mem_cons_of_mem a hx)) hstep
    rwa [show r + 2 * a + 2 * tl.sum = r + 2 * (a :: tl).sum by simp [List.sum_cons]; omega] at hrec
private lemma isMomentumConserving_nestedSeqBracket {d : ℕ} {F : ℕ → FourierSeries d} {n : ℕ}
    (hF : ∀ i, 1 ≤ i → i ≤ n → IsMomentumConserving (F i)) {z : List ℕ} {G : FourierSeries d}
    (hz : ∀ x ∈ z, 1 ≤ x ∧ x ≤ n) (hG : IsMomentumConserving G) :
    IsMomentumConserving (nestedSeqBracket F G z) := by
  induction z generalizing G with
  | nil => exact hG
  | cons a _ ih =>
    have ha := hz a List.mem_cons_self; exact ih (fun x hx ↦ hz x (List.mem_cons_of_mem a hx))
      (isMomentumConserving_fourierPoissonBracket hG (hF a ha.1 ha.2))
/-- Birkhoff truncation operator `R_n^m(G) = ∑_{z ∈ s_n^m} (1 / c_z) {G, F_z}^{q(z)}`. -/
noncomputable def truncationTerm {d : ℕ} (F : ℕ → FourierSeries d) (n m : ℕ)
    (G : FourierSeries d) : FourierSeries d :=
  ∑ z ∈ truncSeqSet n m, (seqMultFactorial z : ℂ)⁻¹ • nestedSeqBracket F G z
/-- Definitional equation for `truncationTerm`. -/
theorem truncationTerm_def {d : ℕ} (F : ℕ → FourierSeries d) (n m : ℕ) (G : FourierSeries d) :
    truncationTerm F n m G =
      ∑ z ∈ truncSeqSet n m, (seqMultFactorial z : ℂ)⁻¹ • nestedSeqBracket F G z := by rfl
/-- At weight `m = 0`, `truncationTerm F n 0 G = G`. -/
@[simp] theorem truncationTerm_zero_right {d : ℕ} (F : ℕ → FourierSeries d) (n : ℕ)
    (G : FourierSeries d) : truncationTerm F n 0 G = G := by simp [truncationTerm_def]
/-- Additivity of `truncationTerm F n m` in `G` when `F 1, …, F n` are momentum-conserving. -/
theorem truncationTerm_add {d : ℕ} {F : ℕ → FourierSeries d} {n : ℕ} (m : ℕ)
    (hF : ∀ i, 1 ≤ i → i ≤ n → IsMomentumConserving (F i)) (G₁ G₂ : FourierSeries d) :
    truncationTerm F n m (G₁ + G₂) = truncationTerm F n m G₁ + truncationTerm F n m G₂ := by
  rw [truncationTerm_def, truncationTerm_def, truncationTerm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz ↦ ?_; have hmem := (mem_truncSeqSet_iff.mp hz).2.1
  rw [nestedSeqBracket_add F G₁ G₂ fun i hi ↦ hF i (hmem i hi).1 (hmem i hi).2, smul_add]
private lemma truncationTerm_eq_of_le {d : ℕ} (F : ℕ → FourierSeries d) {m n₁ n₂ : ℕ}
    (h₁ : m ≤ n₁) (h₂ : m ≤ n₂) (G : FourierSeries d) :
    truncationTerm F n₁ m G = truncationTerm F n₂ m G := by
  rw [truncationTerm_def, truncationTerm_def, truncSeqSet_eq_of_le h₁ h₂]
/-- Homogeneity of degree `r + 2m` for `truncationTerm F n m G` when `G` has degree `r ≥ 2`. -/
theorem isHomogeneousOfDeg_truncationTerm {d : ℕ} {F : ℕ → FourierSeries d} {n m r : ℕ}
    (hr : 2 ≤ r) {G : FourierSeries d} (hG : IsHomogeneousOfDeg r G)
    (hF : ∀ i, 1 ≤ i → i ≤ n → IsHomogeneousOfDeg (2 * i + 2) (F i)) :
    IsHomogeneousOfDeg (r + 2 * m) (truncationTerm F n m G) := by
  rw [truncationTerm_def]; refine isHomogeneousOfDeg_sum _ _ fun z hz ↦ ?_
  obtain ⟨_, hmem, hsum⟩ := mem_truncSeqSet_iff.mp hz
  exact isHomogeneousOfDeg_smul _ (hsum ▸ isHomogeneousOfDeg_nestedSeqBracket hF hmem hr hG)
/-- Momentum conservation of `truncationTerm F n m G`. -/
theorem isMomentumConserving_truncationTerm {d : ℕ} {F : ℕ → FourierSeries d} {n m : ℕ}
    {G : FourierSeries d} (hG : IsMomentumConserving G)
    (hF : ∀ i, 1 ≤ i → i ≤ n → IsMomentumConserving (F i)) :
    IsMomentumConserving (truncationTerm F n m G) := by
  rw [truncationTerm_def]; exact isMomentumConserving_sum _ _ fun z hz ↦ isMomentumConserving_smul _
    (isMomentumConserving_nestedSeqBracket hF (mem_truncSeqSet_iff.mp hz).2.1 hG)
/-- Explicit enumeration `s_3^3 = {[1, 1, 1], [1, 2], [3]}`. -/
theorem truncSeqSet_three_three : truncSeqSet 3 3 = {[1, 1, 1], [1, 2], [3]} := by decide
/-- Explicit expansion of `R_3^3(H)` into three nested Poisson brackets. -/
theorem truncationTerm_three_three_eq {d : ℕ} (F : ℕ → FourierSeries d) (H : FourierSeries d) :
    truncationTerm F 3 3 H = (6 : ℂ)⁻¹ • fourierPoissonBracket
        (fourierPoissonBracket (fourierPoissonBracket H (F 1)) (F 1)) (F 1) +
      fourierPoissonBracket (fourierPoissonBracket H (F 1)) (F 2) +
      fourierPoissonBracket H (F 3) := by
  rw [truncationTerm_def, truncSeqSet_three_three, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [show seqMultFactorial [1, 1, 1] = 6 by decide,
    show seqMultFactorial [1, 2] = 1 by decide, show seqMultFactorial [3] = 1 by decide,
    Nat.cast_ofNat, Nat.cast_one, inv_one, one_smul, nestedSeqBracket_cons, nestedSeqBracket_nil,
    add_assoc]

/-! ### Combinatorial Bijection for `s_{n+1}^m` and Flow-Chain Expansion -/

private lemma pairwise_replicate_le (a k : ℕ) : (List.replicate k a).Pairwise (· ≤ ·) := by
  induction k with
  | zero => simp
  | succ _ ih => exact List.pairwise_cons.mpr ⟨fun _ hb ↦ (List.eq_of_mem_replicate hb).ge, ih⟩
private lemma mem_truncSeqSet_append_replicate {n m' k : ℕ} {z' : List ℕ}
    (hz' : z' ∈ truncSeqSet n m') :
    z' ++ List.replicate k (n + 1) ∈ truncSeqSet (n + 1) (m' + k * (n + 1)) := by
  obtain ⟨hp, hmem, hsum⟩ := mem_truncSeqSet_iff.mp hz'; rw [mem_truncSeqSet_iff]
  refine ⟨List.pairwise_append.mpr ⟨hp, pairwise_replicate_le (n + 1) k, fun a ha b hb ↦ ?_⟩,
    fun x hx ↦ ?_, by simp [hsum]⟩
  · have := List.eq_of_mem_replicate hb; have := (hmem a ha).2; omega
  · rcases List.mem_append.mp hx with hx' | hx'
    · exact ⟨(hmem x hx').1, Nat.le_succ_of_le (hmem x hx').2⟩
    · have := List.eq_of_mem_replicate hx'; omega
private lemma split_nondec_succ {n : ℕ} :
    ∀ {z : List ℕ}, z.Pairwise (· ≤ ·) → (∀ x ∈ z, 1 ≤ x ∧ x ≤ n + 1) →
      ∃ (z' : List ℕ) (k : ℕ), z'.Pairwise (· ≤ ·) ∧ (∀ x ∈ z', 1 ≤ x ∧ x ≤ n) ∧
        z = z' ++ List.replicate k (n + 1)
  | [], _, _ => ⟨[], 0, List.Pairwise.nil, by simp, rfl⟩
  | a :: tl, hp, hmem => by
    rw [List.pairwise_cons] at hp; obtain ⟨z₁, k₁, hp₁, hm₁, rfl⟩ :=
      split_nondec_succ hp.2 fun x hx ↦ hmem x (List.mem_cons_of_mem a hx)
    have ha := hmem a List.mem_cons_self; by_cases han : a ≤ n
    · exact ⟨a :: z₁, k₁, List.pairwise_cons.mpr ⟨fun b hb ↦ hp.1 b (by simp [hb]), hp₁⟩,
        fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ⟨ha.1, han⟩) (hm₁ x), rfl⟩
    · have ha_eq : a = n + 1 := by omega
      cases z₁ with
      | nil => exact ⟨[], k₁ + 1, List.Pairwise.nil, by simp, by simp [ha_eq, List.replicate_succ]⟩
      | cons b _ => exfalso; have := hp.1 b (by simp); have := (hm₁ b List.mem_cons_self).2; omega
private lemma append_replicate_succ_inj {n k₁ k₂ : ℕ} {z₁ z₂ : List ℕ}
    (hz₁ : ∀ x ∈ z₁, x ≤ n) (hz₂ : ∀ x ∈ z₂, x ≤ n)
    (heq : z₁ ++ List.replicate k₁ (n + 1) = z₂ ++ List.replicate k₂ (n + 1)) :
    z₁ = z₂ ∧ k₁ = k₂ := by
  have hc1 : z₁.count (n + 1) = 0 := List.count_eq_zero.mpr fun h ↦ by have := hz₁ _ h; omega
  have hc2 : z₂.count (n + 1) = 0 := List.count_eq_zero.mpr fun h ↦ by have := hz₂ _ h; omega
  have hcnt := congrArg (List.count (n + 1)) heq
  rw [List.count_append, List.count_append, hc1, hc2, List.count_replicate_self,
    List.count_replicate_self, zero_add, zero_add] at hcnt
  subst hcnt; exact ⟨(List.append_left_inj _).mp heq, rfl⟩
private lemma seqMultFactorial_append_replicate {n : ℕ} {z' : List ℕ}
    (hz' : ∀ x ∈ z', x ≤ n) (k : ℕ) :
    seqMultFactorial (z' ++ List.replicate k (n + 1)) = seqMultFactorial z' * k.factorial := by
  rcases eq_zero_or_pos k with rfl | hk
  · simp
  · rw [seqMultFactorial_eq_prod_toFinset, seqMultFactorial_eq_prod_toFinset]
    have hnot : n + 1 ∉ z'.toFinset := fun h ↦ by have := hz' _ (List.mem_toFinset.mp h); omega
    have htf : (z' ++ List.replicate k (n + 1)).toFinset = insert (n + 1) z'.toFinset := by
      ext a; simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset,
        List.mem_replicate, Finset.mem_insert]
      exact ⟨by rintro (ha | ⟨_, rfl⟩) <;> simp [*],
        fun | .inl rfl => Or.inr ⟨hk.ne', rfl⟩ | .inr ha => Or.inl ha⟩
    have hc_z : z'.count (n + 1) = 0 := List.count_eq_zero.mpr (hnot ∘ List.mem_toFinset.mpr)
    rw [htf, Finset.prod_insert hnot, show ((z' ++ List.replicate k (n + 1)).count (n + 1)) = k by
      rw [List.count_append, hc_z, List.count_replicate_self, zero_add], mul_comm]
    refine congrArg (· * k.factorial) (Finset.prod_congr rfl fun x hx ↦ ?_)
    have hxle := hz' x (List.mem_toFinset.mp hx)
    rw [List.count_append, show (List.replicate k (n + 1)).count x = 0 from
      List.count_eq_zero.mpr fun h ↦ by have := List.eq_of_mem_replicate h; omega, add_zero]
private lemma truncationTerm_succ_eq_sum {d : ℕ} {F : ℕ → FourierSeries d} {n : ℕ} (m : ℕ)
    (hFm : IsMomentumConserving (F (n + 1))) (G : FourierSeries d) :
    truncationTerm F (n + 1) m G =
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k ↦ k * (n + 1) ≤ m), (k.factorial : ℂ)⁻¹ •
        iteratedBracket fourierPoissonBracket
          (truncationTerm F n (m - k * (n + 1)) G) (F (n + 1)) k := by
  classical
  let K : Finset ℕ := (Finset.range (m + 1)).filter fun k ↦ k * (n + 1) ≤ m
  let extSeq : ℕ → List ℕ → List ℕ := fun k z' ↦ z' ++ List.replicate k (n + 1)
  have hbij : truncSeqSet (n + 1) m =
      K.biUnion fun k ↦ (truncSeqSet n (m - k * (n + 1))).image (extSeq k) := by
    ext z; simp only [Finset.mem_biUnion, Finset.mem_image]; constructor
    · intro hz; obtain ⟨hp, hmem, hsum⟩ := mem_truncSeqSet_iff.mp hz
      obtain ⟨z', k, hp', hm', rfl⟩ := split_nondec_succ hp hmem
      have hsum' : z'.sum + k * (n + 1) = m := by simpa using hsum
      have hk_le : k ≤ k * (n + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos n)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, z',
        mem_truncSeqSet_iff.mpr ⟨hp', hm', by omega⟩, rfl⟩
    · rintro ⟨k, hk, z', hz', rfl⟩; have hmem := mem_truncSeqSet_append_replicate (k := k) hz'
      rwa [Nat.sub_add_cancel (Finset.mem_filter.mp hk).2] at hmem
  have hdisj : (K : Set ℕ).PairwiseDisjoint
      fun k ↦ (truncSeqSet n (m - k * (n + 1))).image (extSeq k) := fun k₁ _ k₂ _ hne ↦
    Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      obtain ⟨z₁, hz₁', rfl⟩ := Finset.mem_image.mp hz₁
      obtain ⟨z₂, hz₂', heq⟩ := Finset.mem_image.mp hz₂
      exact hne (append_replicate_succ_inj (fun x hx ↦ ((mem_truncSeqSet_iff.mp hz₁').2.1 x hx).2)
        (fun x hx ↦ ((mem_truncSeqSet_iff.mp hz₂').2.1 x hx).2) heq.symm).2
  rw [truncationTerm_def, hbij, Finset.sum_biUnion hdisj]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_image fun z₁ hz₁ z₂ hz₂ heq ↦ (append_replicate_succ_inj
      (fun x hx ↦ ((mem_truncSeqSet_iff.mp hz₁).2.1 x hx).2)
      (fun x hx ↦ ((mem_truncSeqSet_iff.mp hz₂).2.1 x hx).2) heq).1,
    truncationTerm_def, iteratedBracket_sum_left_fourier _ _ hFm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z' hz' ↦ ?_
  rw [iteratedBracket_smul_left_fourier, ← nestedSeqBracket_replicate, ← nestedSeqBracket_append,
    seqMultFactorial_append_replicate (fun x hx ↦ ((mem_truncSeqSet_iff.mp hz').2.1 x hx).2) k,
    Nat.cast_mul, mul_inv, mul_comm ((seqMultFactorial z' : ℂ)⁻¹), smul_smul]
private lemma truncationTerm_succ_self {d : ℕ} {F : ℕ → FourierSeries d} (m : ℕ)
    (hFm : IsMomentumConserving (F (m + 1))) (G : FourierSeries d) :
    truncationTerm F (m + 1) (m + 1) G =
      truncationTerm F m (m + 1) G + fourierPoissonBracket G (F (m + 1)) := by
  have hK : ((Finset.range (m + 1 + 1)).filter fun k ↦ k * (m + 1) ≤ m + 1) = {0, 1} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, hle⟩ ↦ ?_, by rintro (rfl | rfl) <;> omega⟩
    by_contra! hne; have : 2 ≤ k := by omega
    have := Nat.mul_le_mul_right (m + 1) ‹2 ≤ k›; omega
  rw [truncationTerm_succ_eq_sum (m + 1) hFm G, hK, Finset.sum_pair (by decide)]; simp
private lemma truncDeg_iteratedBracket_truncationTerm_eq_zero {d : ℕ} {F : ℕ → FourierSeries d}
    {n ℓ m' k : ℕ} (hgt : ℓ < m' + k * (n + 1))
    (hFd : ∀ i, 1 ≤ i → i ≤ n + 1 → IsHomogeneousOfDeg (2 * i + 2) (F i))
    (hFm : IsMomentumConserving (F (n + 1))) (G : FourierSeries d) :
    truncDeg ℓ (iteratedBracket fourierPoissonBracket
      (truncationTerm F n m' G) (F (n + 1)) k) = 0 := by
  rw [truncationTerm_def, iteratedBracket_sum_left_fourier _ _ hFm, truncDeg_sum]
  refine Finset.sum_eq_zero fun z' hz' ↦ ?_
  have hz := mem_truncSeqSet_iff.mp (mem_truncSeqSet_append_replicate (k := k) hz')
  have hsupp := isSupportedFromDeg_nestedSeqBracket hFd hz.2.1
    ((isSupportedFromDeg_iff 0 G).mpr fun _ _ ↦ Nat.zero_le _); rw [hz.2.2, zero_add] at hsupp
  rw [iteratedBracket_smul_left_fourier, truncDeg_smul, ← nestedSeqBracket_replicate,
    ← nestedSeqBracket_append, truncDeg_eq_zero_of_isSupportedFromDeg (by omega) hsupp, smul_zero]
/-- Degree-`2ℓ` expansion of an `n`-step flow-composition chain via `truncationTerm F n m G`. -/
theorem truncDeg_formalFlowCompChain_eq {d : ℕ} {F : ℕ → FourierSeries d} {n : ℕ}
    (hF : ∀ i, 1 ≤ i → i ≤ n → IsHomogeneousOfDeg (2 * i + 2) (F i) ∧ IsMomentumConserving (F i))
    (G : FourierSeries d) (ℓ : ℕ) :
    truncDeg ℓ (formalFlowCompChain G ((List.range n).map fun j ↦ F (j + 1))) =
      truncDeg ℓ G + ∑ m ∈ Finset.Icc 1 ℓ, truncDeg ℓ (truncationTerm F n m G) := by
  have hsplit (f : ℕ → FourierSeries d) :
      ∑ m ∈ Finset.range (ℓ + 1), f m = f 0 + ∑ m ∈ Finset.Icc 1 ℓ, f m := by
    rw [show Finset.range (ℓ + 1) = insert 0 (Finset.Icc 1 ℓ) by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
  suffices hmain : truncDeg ℓ (formalFlowCompChain G ((List.range n).map fun j ↦ F (j + 1))) =
      ∑ m ∈ Finset.range (ℓ + 1), truncDeg ℓ (truncationTerm F n m G) by
    rw [hmain, hsplit, truncationTerm_zero_right]
  induction n with
  | zero =>
    rw [hsplit, truncationTerm_zero_right, Finset.sum_eq_zero fun m hm ↦ ?_, add_zero]; · rfl
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hemp : truncSeqSet 0 m = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      obtain ⟨_, hx, hs⟩ := mem_truncSeqSet_iff.mp hz; cases z with
      | nil => simp at hs; omega
      | cons a _ => have := hx a List.mem_cons_self; omega
    simp [truncationTerm_def, hemp]
  | succ n ih =>
    have hFn1 := hF (n + 1) (by omega) (le_refl _)
    have hFn1_supp : IsSupportedFromDeg 4 (F (n + 1)) :=
      isSupportedFromDeg_of_isHomogeneousOfDeg (by omega) hFn1.1
    rw [List.range_succ, List.map_append, formalFlowCompChain_append, List.map_cons, List.map_nil,
      formalFlowCompChain_cons, formalFlowCompChain_nil,
      truncDeg_formalFlowComp_of_truncDeg ℓ _ hFn1_supp,
      ih (fun i h1 hn ↦ hF i h1 (Nat.le_succ_of_le hn)),
      formalFlowComp_sum_left _ _ hFn1_supp hFn1.2, truncDeg_sum]
    simp_rw [← truncDeg_formalFlowComp_of_truncDeg ℓ _ hFn1_supp,
      truncDeg_formalFlowComp ℓ _ hFn1_supp, truncatedFlowComp_def, truncDeg_sum, truncDeg_smul]
    let term : ℕ × ℕ → FourierSeries d := fun p ↦ (p.2.factorial : ℂ)⁻¹ • truncDeg ℓ
      (iteratedBracket fourierPoissonBracket (truncationTerm F n p.1 G) (F (n + 1)) p.2)
    change ∑ m' ∈ Finset.range (ℓ + 1), ∑ k ∈ Finset.range (ℓ + 1), term (m', k) = _
    let P := Finset.range (ℓ + 1) ×ˢ Finset.range (ℓ + 1)
    let P_le := P.filter fun p ↦ p.1 + p.2 * (n + 1) ≤ ℓ
    have hvanish : ∑ p ∈ P, term p = ∑ p ∈ P_le, term p :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ by
        simp only [Finset.mem_filter, hp, true_and, not_le] at hnot
        simp only [term, truncDeg_iteratedBracket_truncationTerm_eq_zero hnot
          (fun i h1 hi ↦ (hF i h1 hi).1) hFn1.2 G, smul_zero]).symm
    rw [← Finset.sum_product', hvanish]
    symm; simp_rw [truncationTerm_succ_eq_sum _ hFn1.2 G, truncDeg_sum, truncDeg_smul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun ⟨m, k⟩ _ ↦ (m - k * (n + 1), k)) ?_ ?_ ?_ fun _ _ ↦ rfl
    · rintro ⟨m, k⟩ hmk; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hmk
      simp only [P_le, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · rintro ⟨m₁, k₁⟩ h₁ ⟨m₂, k₂⟩ h₂ heq; rcases Prod.mk.inj heq with ⟨_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter] at h₁ h₂
      have hm : m₁ = m₂ := by have := h₁.2.2; have := h₂.2.2; omega
      subst hm; rfl
    · rintro ⟨m', k⟩ hp
      simp only [P_le, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      have hk_le : k ≤ k * (n + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos n)
      refine ⟨⟨m' + k * (n + 1), k⟩, ?_, by simp⟩
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]; omega

/-! ### Part 3: Recursive Birkhoff Normal Form Generators and Truncated Normal Form -/

private noncomputable def bnfStepPair (d : ℕ) (N : ℝ) : ℕ → FourierSeries d × FourierSeries d
  | 0 => (nlsHamiltonian d, 0)
  | m + 1 =>
    let H := (bnfStepPair d N m).1; let F := nonResPhaseFilter N (homogPart (2 * m + 4) H)
    (formalFlowComp H F, F)
/-- `m`-th iterated Birkhoff normal form formal Hamiltonian `\mathscr{H}_m` of cubic NLS. -/
noncomputable def bnfIteratedHamiltonian (d : ℕ) (N : ℝ) (m : ℕ) : FourierSeries d :=
  (bnfStepPair d N m).1
/-- `i`-th symplectic generator `F_i` eliminating non-resonant monomials of degree `2i + 2`. -/
noncomputable def bnfGenerator (d : ℕ) (N : ℝ) (i : ℕ) : FourierSeries d :=
  if i = 0 then 0 else (bnfStepPair d N i).2
/-- `m`-th Birkhoff normal form Hamiltonian `\mathscr{H}_m^\ell` truncated at degree `2ℓ`. -/
noncomputable def bnfHamiltonian (d : ℕ) (N : ℝ) (m ℓ : ℕ) : FourierSeries d :=
  truncDeg ℓ (bnfIteratedHamiltonian d N m)
/-- Resonant normal form part `\mathscr{H}_m^{\mathrm{res}} = \mathscr{H}_m^{m+1}`. -/
noncomputable def bnfResonantPart (d : ℕ) (N : ℝ) (m : ℕ) : FourierSeries d :=
  truncDeg (m + 1) (bnfIteratedHamiltonian d N m)
/-- Definitional equation for `bnfResonantPart`. -/
theorem bnfResonantPart_def (d : ℕ) (N : ℝ) (m : ℕ) :
    bnfResonantPart d N m = truncDeg (m + 1) (bnfIteratedHamiltonian d N m) := by rfl
/-- Initial Hamiltonian `\mathscr{H}_0` is the cubic NLS Hamiltonian `H_0 + H_1`. -/
@[simp] theorem bnfIteratedHamiltonian_zero (d : ℕ) (N : ℝ) :
    bnfIteratedHamiltonian d N 0 = nlsHamiltonian d := by rfl
/-- Convention `F_0 = 0` at index `0`. -/
@[simp] theorem bnfGenerator_zero (d : ℕ) (N : ℝ) : bnfGenerator d N 0 = 0 := by rfl
/-- Recursive definition of `F_{m+1}` from the degree-`(2m + 4)` part of `\mathscr{H}_m`. -/
theorem bnfGenerator_succ (d : ℕ) (N : ℝ) (m : ℕ) : bnfGenerator d N (m + 1) =
    nonResPhaseFilter N (homogPart (2 * m + 4) (bnfIteratedHamiltonian d N m)) := by
  simp [bnfGenerator, bnfStepPair, bnfIteratedHamiltonian]
/-- Step equation `\mathscr{H}_{m+1} = \mathscr{H}_m ∘ F_{m+1}` of the Birkhoff normal form. -/
theorem bnfIteratedHamiltonian_succ (d : ℕ) (N : ℝ) (m : ℕ) : bnfIteratedHamiltonian d N (m + 1) =
    formalFlowComp (bnfIteratedHamiltonian d N m) (bnfGenerator d N (m + 1)) := by
  simp [bnfIteratedHamiltonian, bnfGenerator, bnfStepPair]
/-- Definitional equation for `bnfHamiltonian`. -/
theorem bnfHamiltonian_def (d : ℕ) (N : ℝ) (m ℓ : ℕ) :
    bnfHamiltonian d N m ℓ = truncDeg ℓ (bnfIteratedHamiltonian d N m) := by rfl
/-- Chain representation of `\mathscr{H}_m` along `[F_1, …, F_m]`. -/
theorem bnfIteratedHamiltonian_eq_chain (d : ℕ) (N : ℝ) (m : ℕ) :
    bnfIteratedHamiltonian d N m = formalFlowCompChain (nlsHamiltonian d)
      ((List.range m).map fun j ↦ bnfGenerator d N (j + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, formalFlowCompChain_append, List.map_cons, List.map_nil,
      formalFlowCompChain_cons, formalFlowCompChain_nil, ← ih, bnfIteratedHamiltonian_succ]
/-- For `i ≥ 1`, the generator `F_i` is homogeneous of polynomial degree `2i + 2`. -/
theorem isHomogeneousOfDeg_bnfGenerator (d : ℕ) (N : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    IsHomogeneousOfDeg (2 * i + 2) (bnfGenerator d N i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [bnfGenerator_succ, show 2 * (m + 1) + 2 = 2 * m + 4 by omega]
  exact isHomogeneousOfDeg_nonResPhaseFilter N (isHomogeneousOfDeg_homogPart _ _)
/-- For `i ≥ 1`, the generator `F_i` is supported in polynomial degrees `≥ 4`. -/
theorem isSupportedFromDeg_bnfGenerator (d : ℕ) (N : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    IsSupportedFromDeg 4 (bnfGenerator d N i) :=
  isSupportedFromDeg_of_isHomogeneousOfDeg (by omega) (isHomogeneousOfDeg_bnfGenerator d N hi)
/-- Every iterated Birkhoff Hamiltonian `\mathscr{H}_m` conserves spatial momentum. -/
theorem isMomentumConserving_bnfIteratedHamiltonian (d : ℕ) (N : ℝ) (m : ℕ) :
    IsMomentumConserving (bnfIteratedHamiltonian d N m) := by
  induction m with
  | zero => exact isMomentumConserving_nlsHamiltonian d
  | succ m ih => rw [bnfIteratedHamiltonian_succ, bnfGenerator_succ]
                 exact isMomentumConserving_formalFlowComp ih
                   (isMomentumConserving_nonResPhaseFilter N (isMomentumConserving_homogPart _ ih))
/-- Every Birkhoff generator `F_i` conserves spatial momentum. -/
theorem isMomentumConserving_bnfGenerator (d : ℕ) (N : ℝ) (i : ℕ) :
    IsMomentumConserving (bnfGenerator d N i) := by
  rcases i with _ | m
  · rw [bnfGenerator_zero]; exact isMomentumConserving_zero
  · rw [bnfGenerator_succ]; exact isMomentumConserving_nonResPhaseFilter N
      (isMomentumConserving_homogPart _ (isMomentumConserving_bnfIteratedHamiltonian d N m))
/-- Every iterated Birkhoff Hamiltonian `\mathscr{H}_m` is supported in degrees `≥ 2`. -/
theorem isSupportedFromDeg_bnfIteratedHamiltonian (d : ℕ) (N : ℝ) (m : ℕ) :
    IsSupportedFromDeg 2 (bnfIteratedHamiltonian d N m) := by
  induction m with
  | zero => exact isSupportedFromDeg_nlsHamiltonian d
  | succ _ ih =>
    rw [bnfIteratedHamiltonian_succ]
    exact isSupportedFromDeg_formalFlowComp ih (isSupportedFromDeg_bnfGenerator d N (by omega))
/-- Truncated step recursion `\mathscr{H}_{m+1}^\ell = (\mathscr{H}_m^\ell ∘ F_{m+1})^\ell`. -/
theorem bnfHamiltonian_succ_eq_truncatedFlowComp (d : ℕ) (N : ℝ) (m ℓ : ℕ) :
    bnfHamiltonian d N (m + 1) ℓ =
      truncatedFlowComp ℓ (bnfHamiltonian d N m ℓ) (bnfGenerator d N (m + 1)) := by
  have hsupp := isSupportedFromDeg_bnfGenerator d N (by omega : 1 ≤ m + 1)
  rw [bnfHamiltonian_def, bnfIteratedHamiltonian_succ,
    truncDeg_formalFlowComp_of_truncDeg ℓ _ hsupp, ← bnfHamiltonian_def,
    truncDeg_formalFlowComp ℓ _ hsupp]
/-- Homological cancellation `{H_0, F_{m+1}} = -(homogPart (2m + 4) \mathscr{H}_m)^{non-res}`. -/
theorem fourierPoissonBracket_nlsH0_bnfGenerator (d : ℕ) {N : ℝ} (hN : 0 ≤ N) (m : ℕ) :
    fourierPoissonBracket (nlsH0 d) (bnfGenerator d N (m + 1)) =
      -nonResPart N (homogPart (2 * m + 4) (bnfIteratedHamiltonian d N m)) := by
  rw [bnfGenerator_succ, fourierPoissonBracket_nlsH0_nonResPhaseFilter hN]
private lemma homogPart_truncDeg_of_le {d : ℕ} {D ℓ : ℕ} (hD : D ≤ 2 * ℓ) (f : FourierSeries d) :
    homogPart D (truncDeg ℓ f) = homogPart D f := by
  ext μ; simp only [coeff_homogPart, coeff_truncDeg]; split_ifs <;> first | rfl | omega
private lemma homogPart_formalFlowCompChain_of_isHomogeneous {d : ℕ} {F : ℕ → FourierSeries d}
    {n r : ℕ} (hr : 2 ≤ r) {G : FourierSeries d} (hG : IsHomogeneousOfDeg r G)
    (hF : ∀ i, 1 ≤ i → i ≤ n → IsHomogeneousOfDeg (2 * i + 2) (F i) ∧ IsMomentumConserving (F i))
    (D : ℕ) : homogPart D (formalFlowCompChain G ((List.range n).map fun j ↦ F (j + 1))) =
      if r ≤ D ∧ Even (D - r) then truncationTerm F n ((D - r) / 2) G else 0 := by
  have hhd (m : ℕ) := isHomogeneousOfDeg_truncationTerm (m := m) hr hG fun i h1 hn ↦ (hF i h1 hn).1
  have htr := congrArg (homogPart D) (truncDeg_formalFlowCompChain_eq hF G D)
  rw [homogPart_truncDeg_of_le (by omega) _, homogPart_add,
    homogPart_truncDeg_of_le (by omega) G, homogPart_sum] at htr
  rw [htr]; split_ifs with hcond
  · obtain ⟨hrD, k, hk⟩ := hcond; have hDk : D = r + 2 * k := by omega
    rw [show (D - r) / 2 = k by omega]; rcases eq_zero_or_pos k with rfl | hkpos
    · rw [Nat.mul_zero, add_zero] at hDk; subst hDk
      rw [homogPart_eq_self hG, truncationTerm_zero_right, Finset.sum_eq_zero, add_zero]
      intro m hm; have hm1 := (Finset.mem_Icc.mp hm).1
      rw [homogPart_truncDeg_of_le (by omega), homogPart_eq_zero_of_ne (by omega) (hhd m)]
    · rw [homogPart_eq_zero_of_ne (by omega) hG, zero_add, Finset.sum_eq_single k]
      · rw [homogPart_truncDeg_of_le (by omega), hDk, homogPart_eq_self (hhd k)]
      · intro m _ hne
        rw [homogPart_truncDeg_of_le (by omega), homogPart_eq_zero_of_ne (by omega) (hhd m)]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
  · rw [homogPart_eq_zero_of_ne (fun heq ↦ hcond (by subst heq; exact ⟨le_refl r, 0, by simp⟩)) hG,
      zero_add]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [homogPart_truncDeg_of_le (by omega)]
    exact homogPart_eq_zero_of_ne (fun heq ↦ hcond ⟨by omega, m, by omega⟩) (hhd m)
private lemma homogPart_bnfIteratedHamiltonian_eq_ite (d : ℕ) (N : ℝ) (n r : ℕ) :
    homogPart r (bnfIteratedHamiltonian d N n) =
      (if 2 ≤ r ∧ Even (r - 2) then truncationTerm (bnfGenerator d N) n ((r - 2) / 2) (nlsH0 d)
        else 0) +
      (if 4 ≤ r ∧ Even (r - 4) then truncationTerm (bnfGenerator d N) n ((r - 4) / 2) (nlsH1 d)
        else 0) := by
  have hF (i : ℕ) (h1 : 1 ≤ i) (_ : i ≤ n) :=
    And.intro (isHomogeneousOfDeg_bnfGenerator d N h1) (isMomentumConserving_bnfGenerator d N i)
  have hFs : ∀ F ∈ (List.range n).map (fun j ↦ bnfGenerator d N (j + 1)),
      IsSupportedFromDeg 4 F ∧ IsMomentumConserving F := fun _ hmem ↦ by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem
    exact ⟨isSupportedFromDeg_bnfGenerator d N (by omega),
      isMomentumConserving_bnfGenerator d N (j + 1)⟩
  rw [bnfIteratedHamiltonian_eq_chain, nlsHamiltonian_def, formalFlowCompChain_add_left _ _ _ hFs,
    homogPart_add,
    homogPart_formalFlowCompChain_of_isHomogeneous (le_refl 2) (isHomogeneousOfDeg_nlsH0 d) hF,
    homogPart_formalFlowCompChain_of_isHomogeneous (by decide) (isHomogeneousOfDeg_nlsH1 d) hF]
/-- The quadratic kinetic part `homogPart 2 \mathscr{H}_m = H_0` is preserved at every step `m`. -/
theorem homogPart_two_bnfIteratedHamiltonian (d : ℕ) (N : ℝ) (m : ℕ) :
    homogPart 2 (bnfIteratedHamiltonian d N m) = nlsH0 d := by
  rw [homogPart_bnfIteratedHamiltonian_eq_ite]; simp
/-- Degree-`2k` component (`k ≥ 2`) of `\mathscr{H}_n` equals `R_n^{k-1}(H_0) + R_n^{k-2}(H_1)`. -/
theorem homogPart_even_bnfIteratedHamiltonian_eq_truncationTerm (d : ℕ) (N : ℝ) (n : ℕ) {k : ℕ}
    (hk : 2 ≤ k) : homogPart (2 * k) (bnfIteratedHamiltonian d N n) =
      truncationTerm (bnfGenerator d N) n (k - 1) (nlsH0 d) +
        truncationTerm (bnfGenerator d N) n (k - 2) (nlsH1 d) := by
  rw [homogPart_bnfIteratedHamiltonian_eq_ite]
  have hc0 : 2 ≤ 2 * k ∧ Even (2 * k - 2) := ⟨by omega, ⟨k - 1, by omega⟩⟩
  have hc1 : 4 ≤ 2 * k ∧ Even (2 * k - 4) := ⟨by omega, ⟨k - 2, by omega⟩⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hc0 h, ite_eq_left_iff.mpr fun h ↦ absurd hc1 h,
    show (2 * k - 2) / 2 = k - 1 by omega, show (2 * k - 4) / 2 = k - 2 by omega]
/-- For `0 ≤ N` and `2 ≤ k ≤ m + 1`, `homogPart (2k) \mathscr{H}_m` is resonant from `k - 2`. -/
theorem homogPart_even_bnfIteratedHamiltonian_of_le {d : ℕ} {N : ℝ} (hN : 0 ≤ N) {m k : ℕ}
    (hk2 : 2 ≤ k) (hkm : k ≤ m + 1) : homogPart (2 * k) (bnfIteratedHamiltonian d N m) =
      resPart N (homogPart (2 * k) (bnfIteratedHamiltonian d N (k - 2))) := by
  set r := k - 2; have hk_eq : k = r + 2 := by omega
  have hr_eq := homogPart_even_bnfIteratedHamiltonian_eq_truncationTerm d N r (k := r + 2)
    (by omega)
  have hsub := eq_sub_of_add_eq
    (resPart_add_nonResPart N (homogPart (2 * (r + 2)) (bnfIteratedHamiltonian d N r)))
  rw [hk_eq, homogPart_even_bnfIteratedHamiltonian_eq_truncationTerm d N m (by omega),
    show r + 2 - 1 = r + 1 from rfl, show r + 2 - 2 = r from rfl,
    truncationTerm_eq_of_le _ (by omega) (le_refl (r + 1)),
    truncationTerm_eq_of_le _ (by omega) (le_refl r),
    truncationTerm_succ_self r (isMomentumConserving_bnfGenerator d N (r + 1)) (nlsH0 d),
    fourierPoissonBracket_nlsH0_bnfGenerator d hN r, show 2 * r + 4 = 2 * (r + 2) by ring, hsub]
  rw [show r + 2 - 1 = r + 1 from rfl, show r + 2 - 2 = r from rfl] at hr_eq; rw [hr_eq]; abel
/-- Resonant normal-form elimination: non-resonant monomials of degree `2k ≤ 2m + 2` vanish. -/
theorem nonResPart_homogPart_bnfIteratedHamiltonian {d : ℕ} {N : ℝ} (hN : 0 ≤ N) {m k : ℕ}
    (hk2 : 2 ≤ k) (hkm : k ≤ m + 1) :
    nonResPart N (homogPart (2 * k) (bnfIteratedHamiltonian d N m)) = 0 := by
  rw [homogPart_even_bnfIteratedHamiltonian_of_le hN hk2 hkm, nonResPart_resPart]
private lemma truncDeg_bnfIteratedHamiltonian_eq_sum_Icc (d : ℕ) (N : ℝ) (n ℓ : ℕ) :
    truncDeg ℓ (bnfIteratedHamiltonian d N n) =
      ∑ k ∈ Finset.Icc 1 ℓ, homogPart (2 * k) (bnfIteratedHamiltonian d N n) := by
  induction ℓ with
  | zero => simpa using truncDeg_eq_zero_of_isSupportedFromDeg (by decide)
              (isSupportedFromDeg_bnfIteratedHamiltonian d N n)
  | succ ℓ ih =>
    have hodd : homogPart (2 * ℓ + 1) (bnfIteratedHamiltonian d N n) = 0 := by
      rw [homogPart_bnfIteratedHamiltonian_eq_ite, ite_eq_right_iff.mpr fun ⟨_, k, _⟩ ↦ by omega,
        ite_eq_right_iff.mpr fun ⟨_, k, _⟩ ↦ by omega, add_zero]
    have hstep : truncDeg (ℓ + 1) (bnfIteratedHamiltonian d N n) =
        truncDeg ℓ (bnfIteratedHamiltonian d N n) +
          homogPart (2 * (ℓ + 1)) (bnfIteratedHamiltonian d N n) := by
      ext μ; simp only [coeff_truncDeg, map_add, coeff_homogPart]
      rcases lt_trichotomy (monomialDeg μ) (2 * ℓ + 1) with hlt | heq | hgt
      · simp [show monomialDeg μ ≤ 2 * ℓ by omega, show monomialDeg μ ≤ 2 * (ℓ + 1) by omega,
          show monomialDeg μ ≠ 2 * (ℓ + 1) by omega]
      · have hc := congrArg (MvPowerSeries.coeff μ) hodd; simp [heq] at hc
        simp [heq, show 2 * ℓ + 1 ≤ 2 * (ℓ + 1) by omega, show ¬ 2 * ℓ + 1 ≤ 2 * ℓ by omega,
          show 2 * ℓ + 1 ≠ 2 * (ℓ + 1) by omega, hc]
      · by_cases h2 : monomialDeg μ = 2 * (ℓ + 1) <;> simp [h2,
          show ¬ monomialDeg μ ≤ 2 * ℓ by omega,
          show monomialDeg μ ≤ 2 * (ℓ + 1) ↔ monomialDeg μ = 2 * (ℓ + 1) by omega]
    rw [hstep, ih, Finset.sum_Icc_succ_top (Nat.succ_pos ℓ)]
/-- `\mathscr{H}_m^{\mathrm{res}}` has vanishing non-resonant projection for `0 ≤ N`. -/
theorem nonResPart_bnfResonantPart {d : ℕ} {N : ℝ} (hN : 0 ≤ N) (m : ℕ) :
    nonResPart N (bnfResonantPart d N m) = 0 := by
  have hnls0 : nonResPart N (nlsH0 d) = 0 := by
    ext μ; rw [coeff_nonResPart, MvPowerSeries.coeff_zero]; split_ifs with hgt
    · by_contra hnz
      have h0 := congrArg (MvPowerSeries.coeff μ) (fourierPoissonBracket_self (nlsH0 d))
      rw [coeff_fourierPoissonBracket_nlsH0, MvPowerSeries.coeff_zero] at h0
      have h1 := mul_eq_zero.mp (neg_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hnz))
      simp [Int.cast_eq_zero.mp (h1.resolve_left (by simp [Complex.I_ne_zero]))] at hgt; linarith
    · rfl
  rw [bnfResonantPart_def, truncDeg_bnfIteratedHamiltonian_eq_sum_Icc, nonResPart_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
  rcases eq_or_lt_of_le hk.1 with rfl | hgt
  · simp [homogPart_two_bnfIteratedHamiltonian, hnls0]
  · exact nonResPart_homogPart_bnfIteratedHamiltonian hN (by omega) hk.2
/-- Degree-aligned decomposition of `\mathscr{H}_n^\ell` for `n + 2 ≤ ℓ`. -/
theorem bnfHamiltonian_eq_bnfResonantPart_add_sum {d : ℕ} (N : ℝ) {n ℓ : ℕ} (hℓ : n + 2 ≤ ℓ) :
    bnfHamiltonian d N n ℓ = bnfResonantPart d N n + ∑ k ∈ Finset.Icc (n + 2) ℓ,
      (truncationTerm (bnfGenerator d N) n (k - 1) (nlsH0 d) +
        truncationTerm (bnfGenerator d N) n (k - 2) (nlsH1 d)) := by
  rw [bnfHamiltonian_def, bnfResonantPart_def, truncDeg_bnfIteratedHamiltonian_eq_sum_Icc,
    truncDeg_bnfIteratedHamiltonian_eq_sum_Icc,
    show Finset.Icc 1 ℓ = Finset.Icc 1 (n + 1) ∪ Finset.Icc (n + 2) ℓ by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega)]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦ homogPart_even_bnfIteratedHamiltonian_eq_truncationTerm
    d N n (by have := (Finset.mem_Icc.mp hk).1; omega)
/-- Recursive expression for `F_n` (`n ≥ 2`) via `R_{n-1}^n(H_0) + R_{n-1}^{n-1}(H_1)`. -/
theorem bnfGenerator_eq_nonResPhaseFilter_truncationTerm {d : ℕ} (N : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    bnfGenerator d N n = nonResPhaseFilter N
      (truncationTerm (bnfGenerator d N) (n - 1) n (nlsH0 d) +
        truncationTerm (bnfGenerator d N) (n - 1) (n - 1) (nlsH1 d)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [bnfGenerator_succ, show 2 * m + 4 = 2 * (m + 2) by omega,
    homogPart_even_bnfIteratedHamiltonian_eq_truncationTerm d N m (by omega)]; simp

/-! ### Part 4: Closed-Form Low-Order Birkhoff Generators and Hamiltonians -/

private lemma homogPart_four_bnfZero (d : ℕ) (N : ℝ) :
    homogPart 4 (bnfIteratedHamiltonian d N 0) = nlsH1 d := by
  rw [bnfIteratedHamiltonian_zero, nlsHamiltonian_def, homogPart_add,
    homogPart_eq_zero_of_ne (by decide) (isHomogeneousOfDeg_nlsH0 d),
    homogPart_eq_self (isHomogeneousOfDeg_nlsH1 d), zero_add]
/-- The first Birkhoff generator `bnfGenerator d N 1` equals `H_{1,\Phi}^{\mathrm{non-res}}`. -/
theorem bnfGenerator_one_eq_nonResPhaseFilter (d : ℕ) (N : ℝ) :
    bnfGenerator d N 1 = nonResPhaseFilter N (nlsH1 d) := by
  rw [bnfGenerator_succ, Nat.mul_zero, zero_add, homogPart_four_bnfZero]
/-- Agreement of `bnfGenerator d N 1` with `nlsFirstGenerator d N`. -/
theorem bnfGenerator_one (d : ℕ) (N : ℝ) : bnfGenerator d N 1 = nlsFirstGenerator d N := by
  rw [bnfGenerator_one_eq_nonResPhaseFilter, nlsFirstGenerator_eq_nonResPhaseFilter]
private lemma truncationTerm_one_one {d : ℕ} (F : ℕ → FourierSeries d) (G : FourierSeries d) :
    truncationTerm F 1 1 G = fourierPoissonBracket G (F 1) := by
  simp [truncationTerm_def, show truncSeqSet 1 1 = {[1]} by decide, seqMultFactorial]
private lemma truncationTerm_one_two {d : ℕ} (F : ℕ → FourierSeries d) (G : FourierSeries d) :
    truncationTerm F 1 2 G =
      (2 : ℂ)⁻¹ • fourierPoissonBracket (fourierPoissonBracket G (F 1)) (F 1) := by
  simp [truncationTerm_def, show truncSeqSet 1 2 = {[1, 1]} by decide,
    show seqMultFactorial [1, 1] = 2 by decide]
private lemma truncationTerm_two_two {d : ℕ} (F : ℕ → FourierSeries d) (G : FourierSeries d) :
    truncationTerm F 2 2 G = (2 : ℂ)⁻¹ •
      fourierPoissonBracket (fourierPoissonBracket G (F 1)) (F 1) + fourierPoissonBracket G (F 2) :=
  by rw [truncationTerm_def, show truncSeqSet 2 2 = {[1, 1], [2]} by decide,
       Finset.sum_pair (by decide)]
     simp [show seqMultFactorial [1, 1] = 2 by decide, show seqMultFactorial [2] = 1 by decide]
private lemma truncationTerm_two_three {d : ℕ} (F : ℕ → FourierSeries d) (G : FourierSeries d) :
    truncationTerm F 2 3 G = (6 : ℂ)⁻¹ • fourierPoissonBracket
        (fourierPoissonBracket (fourierPoissonBracket G (F 1)) (F 1)) (F 1) +
      fourierPoissonBracket (fourierPoissonBracket G (F 1)) (F 2) := by
  rw [truncationTerm_def, show truncSeqSet 2 3 = {[1, 1, 1], [1, 2]} by decide,
    Finset.sum_pair (by decide)]
  simp [show seqMultFactorial [1, 1, 1] = 6 by decide, show seqMultFactorial [1, 2] = 1 by decide]
private lemma bracket_nlsH1_add_nlsH0_bnfGen_one (d : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    fourierPoissonBracket (nlsH1 d) (bnfGenerator d N 2) +
      fourierPoissonBracket (fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 1))
        (bnfGenerator d N 2) = fourierPoissonBracket (resPart N (nlsH1 d)) (bnfGenerator d N 2) :=
  by have hadd := fourierPoissonBracket_add_left_of_right (resPart N (nlsH1 d))
       (nonResPart N (nlsH1 d)) (isMomentumConserving_bnfGenerator d N 2)
     rw [resPart_add_nonResPart N (nlsH1 d)] at hadd
     rw [bnfGenerator_one, fourierPoissonBracket_nlsH0_nlsFirstGenerator d hN,
       fourierPoissonBracket_neg_left, hadd]; abel
/-- Closed-form expression for the degree-`6` first Birkhoff normal form `\mathscr{H}_1^3`. -/
theorem bnfHamiltonian_one_three (d : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    bnfHamiltonian d N 1 3 = nlsH0 d + resPart N (nlsH1 d) +
      fourierPoissonBracket (nlsH1 d) (bnfGenerator d N 1) + (2 : ℂ)⁻¹ • fourierPoissonBracket
        (fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 1)) (bnfGenerator d N 1) := by
  rw [bnfHamiltonian_eq_bnfResonantPart_add_sum N (by decide : 1 + 2 ≤ 3),
    show Finset.Icc (1 + 2) 3 = {3} by decide, Finset.sum_singleton, bnfResonantPart_def,
    truncDeg_bnfIteratedHamiltonian_eq_sum_Icc, show Finset.Icc 1 (1 + 1) = {1, 2} by decide,
    Finset.sum_pair (by decide), Nat.mul_one, homogPart_two_bnfIteratedHamiltonian,
    homogPart_even_bnfIteratedHamiltonian_of_le hN (le_refl 2) (le_refl 2), Nat.sub_self,
    show 2 * 2 = 4 from rfl, homogPart_four_bnfZero, show 3 - 1 = 2 from rfl,
    show 3 - 2 = 1 from rfl, truncationTerm_one_two, truncationTerm_one_one]; abel
/-- Closed-form expression for the second Birkhoff generator `F_2`. -/
theorem bnfGenerator_two (d : ℕ) (N : ℝ) :
    bnfGenerator d N 2 = nonResPhiBracket N (nlsH1 d) (bnfGenerator d N 1) + (2 : ℂ)⁻¹ •
      nonResPhiBracket N (fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 1))
        (bnfGenerator d N 1) := by
  rw [bnfGenerator_eq_nonResPhaseFilter_truncationTerm N (by decide : 2 ≤ 2),
    show 2 - 1 = 1 from rfl, truncationTerm_one_two, truncationTerm_one_one,
    nonResPhaseFilter_add, nonResPhaseFilter_smul, nonResPhiBracket_def, nonResPhiBracket_def,
    add_comm]
/-- Closed-form expression for the third Birkhoff generator `F_3` when `0 ≤ N`. -/
theorem bnfGenerator_three (d : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    bnfGenerator d N 3 = (2 : ℂ)⁻¹ • nonResPhiBracket N
        (fourierPoissonBracket (nlsH1 d) (bnfGenerator d N 1)) (bnfGenerator d N 1) +
      nonResPhiBracket N (resPart N (nlsH1 d)) (bnfGenerator d N 2) + (6 : ℂ)⁻¹ • nonResPhiBracket N
        (fourierPoissonBracket (fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 1))
          (bnfGenerator d N 1)) (bnfGenerator d N 1) := by
  have hphi : nonResPhaseFilter N (fourierPoissonBracket (nlsH1 d) (bnfGenerator d N 2)) +
      nonResPhaseFilter N (fourierPoissonBracket
        (fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 1)) (bnfGenerator d N 2)) =
      nonResPhaseFilter N (fourierPoissonBracket (resPart N (nlsH1 d)) (bnfGenerator d N 2)) := by
    rw [← nonResPhaseFilter_add, bracket_nlsH1_add_nlsH0_bnfGen_one d hN]
  rw [bnfGenerator_eq_nonResPhaseFilter_truncationTerm N (by decide : 2 ≤ 3),
    show 3 - 1 = 2 from rfl, truncationTerm_two_three, truncationTerm_two_two]
  simp only [nonResPhaseFilter_add, nonResPhaseFilter_smul, nonResPhiBracket_def]
  rw [← hphi]; abel
/-- Substituted recursive expansion of `F_3` in terms of `H_0, H_1, H_1^{\mathrm{res}}, F_1`. -/
theorem bnfGenerator_three_substituted (d : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    let F₁ := nonResPhaseFilter N (nlsH1 d)
    bnfGenerator d N 3 = (2 : ℂ)⁻¹ • nonResPhiBracket N (fourierPoissonBracket (nlsH1 d) F₁) F₁ +
      nonResPhiBracket N (resPart N (nlsH1 d)) (nonResPhiBracket N (nlsH1 d) F₁) +
      (2 : ℂ)⁻¹ • nonResPhiBracket N (resPart N (nlsH1 d))
        (nonResPhiBracket N (fourierPoissonBracket (nlsH0 d) F₁) F₁) +
      (6 : ℂ)⁻¹ • nonResPhiBracket N
        (fourierPoissonBracket (fourierPoissonBracket (nlsH0 d) F₁) F₁) F₁ := by
  dsimp only; have hhr := isMomentumConserving_resPart N (isMomentumConserving_nlsH1 d)
  rw [bnfGenerator_three d hN, bnfGenerator_two, bnfGenerator_one_eq_nonResPhaseFilter]
  simp only [nonResPhiBracket_def, fourierPoissonBracket_add_right hhr,
    fourierPoissonBracket_smul_right, nonResPhaseFilter_add, nonResPhaseFilter_smul]; abel
/-- Closed-form expression for the degree-`8` second Birkhoff normal form `\mathscr{H}_2^4`. -/
theorem bnfHamiltonian_two_four (d : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    bnfHamiltonian d N 2 4 = nlsH0 d + resPart N (nlsH1 d) +
      resBracket N (nlsH1 d) (bnfGenerator d N 1) + (2 : ℂ)⁻¹ • resBracket N
        (fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 1)) (bnfGenerator d N 1) +
      (2 : ℂ)⁻¹ • fourierPoissonBracket
        (fourierPoissonBracket (nlsH1 d) (bnfGenerator d N 1)) (bnfGenerator d N 1) +
      fourierPoissonBracket (resPart N (nlsH1 d)) (bnfGenerator d N 2) + (6 : ℂ)⁻¹ •
      fourierPoissonBracket (fourierPoissonBracket
        (fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 1)) (bnfGenerator d N 1))
        (bnfGenerator d N 1) := by
  have h6 : resPart N (homogPart 6 (bnfIteratedHamiltonian d N 1)) =
      resBracket N (nlsH1 d) (bnfGenerator d N 1) + (2 : ℂ)⁻¹ • resBracket N
        (fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 1)) (bnfGenerator d N 1) := by
    rw [show (6 : ℕ) = 2 * 3 from rfl,
      homogPart_even_bnfIteratedHamiltonian_eq_truncationTerm d N 1 (by decide : 2 ≤ 3),
      show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl, truncationTerm_one_two,
      truncationTerm_one_one, resPart_add, resPart_smul, resBracket_def, resBracket_def, add_comm]
  rw [bnfHamiltonian_eq_bnfResonantPart_add_sum N (by decide : 2 + 2 ≤ 4),
    show Finset.Icc (2 + 2) 4 = {4} by decide, Finset.sum_singleton, bnfResonantPart_def,
    truncDeg_bnfIteratedHamiltonian_eq_sum_Icc, show Finset.Icc 1 (2 + 1) = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), Nat.mul_one,
    homogPart_two_bnfIteratedHamiltonian,
    homogPart_even_bnfIteratedHamiltonian_of_le hN (le_refl 2) (by decide : 2 ≤ 2 + 1),
    homogPart_even_bnfIteratedHamiltonian_of_le hN (by decide : 2 ≤ 3) (le_refl 3), Nat.sub_self,
    show 2 * 2 = 4 from rfl, homogPart_four_bnfZero, show 3 - 2 = 1 from rfl,
    show 2 * 3 = 6 from rfl, h6, show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
    truncationTerm_two_three, truncationTerm_two_two, ← bracket_nlsH1_add_nlsH0_bnfGen_one d hN]
  abel

end Papers.arxiv_2505_04547

end
