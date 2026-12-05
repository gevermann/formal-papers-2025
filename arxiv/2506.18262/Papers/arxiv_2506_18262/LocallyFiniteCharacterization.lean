module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Cunguang Cheng, Shiyuan Liu,
   Rencai Lü, Kaiming Zhao, Yueqiang Zhao, "Simple smooth modules over the Lie algebras of
   polynomial vector fields", arXiv:2506.18262, https://arxiv.org/abs/2506.18262, DOI:
   https://doi.org/10.1112/jlms.70543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18262.LocallyFiniteBasic

import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Local-Finiteness Characterization of Simple Smooth `W_n`-Modules

This module formalizes Lemma 6.2, Proposition 6.3, the `W_σ(R)`
Lie submodule of smooth vectors, the local nilpotency / local finiteness of `𝔤_{≥ ℓ}` on induced
modules `Ind_{𝔤_{≥ 0}}^{𝔤} E`, and the equivalence `(1) ⟺ (2)` of Theorem 6.4
from Section 6 of `arXiv:2506.18262`
(`smooth-module-over-Witt-algebra-1-23.tex`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2506_18262.exists_tail_monomial_eq_zero` (Lemma 6.2)
* `Papers.arxiv_2506_18262.exists_wittGe_lie_eq_zero_of_locallyFinite`
  (Proposition 6.3)
* `Papers.arxiv_2506_18262.smoothVectorsSubmodule`,
  `Papers.arxiv_2506_18262.smoothVectorsSubmodule_eq_top_iff`
* `Papers.arxiv_2506_18262.isLocallyFiniteElem_induced_of_wittGe_annihilate`
  (local finiteness consequence of Lemma 4.1 `\label{NOT-submodule}`)
* `Papers.arxiv_2506_18262.isSmoothWittModule_of_exists_locallyFinite`,
  `Papers.arxiv_2506_18262.exists_locallyFinite_of_isSmoothWittModule`,
  `Papers.arxiv_2506_18262.isSmoothWittModule_iff_exists_locallyFinite`
  (Theorem 6.4 `(1) ⟺ (2)`)

## Source correspondence

In `smooth-module-over-Witt-algebra-1-23.tex` (`arXiv:2506.18262`):
* Section 6, Lemma `\label{CL-1}` (L857–929): `exists_tail_monomial_eq_zero`.
* Section 6, Proposition `\label{key11}` (L931–1002):
  `exists_wittGe_lie_eq_zero_of_locallyFinite`.
* Section 6, Theorem `\label{thmmain}` `(1) ⟹ (2)` and `(2) ⟹ (1)` (L1004–1022):
  `smoothVectorsSubmodule`, `isSmoothWittModule_of_exists_locallyFinite`,
  `exists_locallyFinite_of_isSmoothWittModule`, `isSmoothWittModule_iff_exists_locallyFinite`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_18262

open MvPolynomial

/-! ## Section 6.2: Shifted monomial tail vanishing (Lemma 6.2) -/

section MonomialTail

/-- **Lemma 6.2**: given `v`, `μ`, `N` with `t_i^{k_i + 1} ∂_i · v = μ_i • v` and
`t_i^{r + 1} ∂_i · v = 0` for all `r ≥ N` under locally finite actions of `t_i^{k_i + 1} ∂_i`
(`0 < k_i`), every shifted monomial derivation `t^α t_p^{m + 1} ∂_q` annihilates `v` for all
sufficiently large `m`. -/
theorem exists_tail_monomial_eq_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (hlf : ∀ i, IsLocallyFiniteElem K
      (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V
      (derivationMonomial K (Finsupp.single i (k i + 1)) i))
    {v : V} {μ : Fin n → K} {N : ℕ}
    (heig : ∀ i : Fin n, ⁅derivationMonomial K (Finsupp.single i (k i + 1)) i, v⁆ = μ i • v)
    (htail : ∀ i : Fin n, ∀ r ≥ N, ⁅derivationMonomial K (Finsupp.single i (r + 1)) i, v⁆ = 0)
    (p q : Fin n) (α : Fin n →₀ ℕ) :
    ∃ M : ℕ, ∀ m > M,
      ⁅derivationMonomial K (α + Finsupp.single p (m + 1)) q, v⁆ = 0 :=
  exists_tail_monomial_eq_zero_of_multiples (hk p) (hlf p) (heig p)
    (fun s hs ↦ htail p (s * k p) (le_of_lt hs)) q α

end MonomialTail

/-! ## Section 6.3: Annihilation by high filtration subalgebras `𝔤_{≥ M}` (Proposition 6.3) -/

section FiltrationAnnihilation

private lemma lie_eq_zero_of_mem_wittGe_of_monomials {K : Type*} [CommRing K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    {M : ℕ} {v : V}
    (hmon : ∀ (γ : Fin n →₀ ℕ) (i : Fin n), M < γ.degree → ⁅derivationMonomial K γ i, v⁆ = 0)
    {D : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)}
    (hD : D ∈ wittGe K (Fin n) (M : ℤ)) : ⁅D, v⁆ = 0 := by
  classical
  have hrep : D = ∑ p ∈ ((derivationBasis K (Fin n)).repr D).support,
      (D (X p.2)).coeff p.1 • derivationMonomial K p.1 p.2 := by
    conv_lhs => rw [← (derivationBasis K (Fin n)).linearCombination_repr D]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [derivationBasis_repr_apply, derivationBasis_apply]
  rw [hrep, sum_lie]; refine Finset.sum_eq_zero fun ⟨α, i⟩ hp ↦ ?_
  have hcoeff : (D (X i)).coeff α ≠ 0 := by
    simpa only [Finsupp.mem_support_iff, derivationBasis_repr_apply] using hp
  have hdeg : M < α.degree := by
    by_contra hle; exact hcoeff ((mem_wittGe_iff K (Fin n)).mp hD i α (by omega))
  rw [smul_lie (R := K), hmon α i hdeg, smul_zero]

private def wittSuccAboveHom (K : Type*) [CommRing K] {m : ℕ} (a : Fin (m + 1)) :
    Derivation K (MvPolynomial (Fin m) K) (MvPolynomial (Fin m) K) →ₗ⁅K⁆
    Derivation K (MvPolynomial (Fin (m + 1)) K) (MvPolynomial (Fin (m + 1)) K) :=
  let toF (D : Derivation K (MvPolynomial (Fin m) K) (MvPolynomial (Fin m) K)) :
      Derivation K (MvPolynomial (Fin (m + 1)) K) (MvPolynomial (Fin (m + 1)) K) :=
    mkDerivation K fun j ↦
      a.insertNth (α := fun _ ↦ MvPolynomial (Fin (m + 1)) K) 0
        (fun b ↦ rename a.succAbove (D (X b))) j
  have hren : ∀ (D : Derivation K (MvPolynomial (Fin m) K) (MvPolynomial (Fin m) K))
      (p : MvPolynomial (Fin m) K),
      toF D (rename a.succAbove p) = rename a.succAbove (D p) := fun D p ↦ by
    induction p using MvPolynomial.induction_on with
    | C c => simp [toF]
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X p₁ b ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, ih, smul_eq_mul, map_add]
      have hX : toF D (X (a.succAbove b)) = rename a.succAbove (D (X b)) := by
        simp only [toF, mkDerivation_X, Fin.insertNth_apply_succAbove]
      rw [hX]
  { toFun := toF
    map_add' := fun D₁ D₂ ↦ by
      apply derivation_ext; intro j; refine a.succAboveCases ?_ (fun b ↦ ?_) j <;> simp [toF]
    map_smul' := fun c D ↦ by
      apply derivation_ext; intro j; refine a.succAboveCases ?_ (fun b ↦ ?_) j <;> simp [toF]
    map_lie' := fun {D₁ D₂} ↦ by
      apply derivation_ext; intro j; refine a.succAboveCases ?_ (fun b ↦ ?_) j
      · simp [toF, Derivation.commutator_apply]
      · simp only [toF, Derivation.commutator_apply, mkDerivation_X, Fin.insertNth_apply_succAbove,
          map_sub]
        exact (congr_arg₂ (· - ·) (hren D₁ (D₂ (X b))) (hren D₂ (D₁ (X b)))).symm }

private lemma wittSuccAboveHom_derivationMonomial (K : Type*) [CommRing K] {m : ℕ}
    (a : Fin (m + 1)) (α : Fin m →₀ ℕ) (b : Fin m) :
    wittSuccAboveHom K a (derivationMonomial K α b) =
      derivationMonomial K (α.mapDomain a.succAbove) (a.succAbove b) := by
  classical
  apply derivation_ext; intro j; refine a.succAboveCases ?_ (fun c ↦ ?_) j
  · simp [wittSuccAboveHom, derivationMonomial_X, Fin.succAbove_ne]
  · by_cases hbc : b = c
    · subst hbc; simp [wittSuccAboveHom, derivationMonomial_X, rename_monomial]
    · simp [wittSuccAboveHom, derivationMonomial_X, hbc]

private lemma exists_le_of_degree_eq {σ : Type*} {δ : σ →₀ ℕ} {t : ℕ} (ht : t ≤ δ.degree) :
    ∃ α : σ →₀ ℕ, α ≤ δ ∧ α.degree = t := by
  classical
  induction t with
  | zero => exact ⟨0, bot_le, by simp⟩
  | succ t ih =>
    obtain ⟨α, hle, hdeg⟩ := ih (Nat.le_of_succ_le ht)
    have hex : ∃ k : σ, α k < δ k := by
      by_contra hall; push Not at hall; rw [le_antisymm hle hall] at hdeg; omega
    obtain ⟨k, hk⟩ := hex
    refine ⟨α + Finsupp.single k 1, fun j ↦ ?_, by simp [hdeg]⟩
    rcases eq_or_ne j k with rfl | hjk
    · simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
    · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hjk, add_zero]; exact hle j

private lemma lie_bracket_eq_zero_of_annihilate {L V : Type*} [LieRing L] [AddCommGroup V]
    [LieRingModule L V] {x y : L} {v : V} (hx : ⁅x, v⁆ = 0) (hy : ⁅y, v⁆ = 0) :
    ⁅⁅x, y⁆, v⁆ = 0 := by
  rw [lie_lie, hx, hy, lie_zero, lie_zero, sub_self]

private lemma witt_monomial_case_two {K : Type*} [Field K] [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) V]
    {k : Fin 2 → ℕ} (hk : ∀ i, 0 < k i)
    (hlf : ∀ i, IsLocallyFiniteElem K
      (Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) V
      (derivationMonomial K (Finsupp.single i (k i + 1)) i))
    {v : V} {μ : Fin 2 → K} {N : ℕ}
    (heig : ∀ i : Fin 2, ⁅derivationMonomial K (Finsupp.single i (k i + 1)) i, v⁆ = μ i • v)
    (htail : ∀ i : Fin 2, ∀ r ≥ N, ⁅derivationMonomial K (Finsupp.single i (r + 1)) i, v⁆ = 0) :
    ∃ M : ℕ, 0 < M ∧ ∀ (γ : Fin 2 →₀ ℕ) (i : Fin 2), M < γ.degree →
      ⁅derivationMonomial K γ i, v⁆ = 0 := by
  obtain ⟨M₀₀, hM₀₀⟩ := exists_tail_monomial_eq_zero hk hlf heig htail 0 0 0
  obtain ⟨M₁₁, hM₁₁⟩ := exists_tail_monomial_eq_zero hk hlf heig htail 1 1 0
  obtain ⟨M₀₁, hM₀₁⟩ := exists_tail_monomial_eq_zero hk hlf heig htail 1 1 (Finsupp.single 0 1)
  obtain ⟨M₁₀, hM₁₀⟩ := exists_tail_monomial_eq_zero hk hlf heig htail 0 0 (Finsupp.single 1 1)
  let N₁ : ℕ := max (max M₀₀ M₁₁) (max M₀₁ M₁₀) + 1
  have h1_00 : ∀ m > N₁, ⁅derivationMonomial K (Finsupp.single (0 : Fin 2) m) 0, v⁆ = 0 :=
    fun m hm ↦ by
      simpa only [zero_add, show m - 1 + 1 = m by omega] using hM₀₀ (m - 1) (by omega)
  have h1_11 : ∀ m > N₁, ⁅derivationMonomial K (Finsupp.single (1 : Fin 2) m) 1, v⁆ = 0 :=
    fun m hm ↦ by
      simpa only [zero_add, show m - 1 + 1 = m by omega] using hM₁₁ (m - 1) (by omega)
  have h1_01 : ∀ m > N₁,
      ⁅derivationMonomial K (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 m) 1, v⁆ = 0 :=
    fun m hm ↦ by simpa only [show m - 1 + 1 = m by omega] using hM₀₁ (m - 1) (by omega)
  have h1_10 : ∀ m > N₁,
      ⁅derivationMonomial K (Finsupp.single (1 : Fin 2) 1 + Finsupp.single 0 m) 0, v⁆ = 0 :=
    fun m hm ↦ by simpa only [show m - 1 + 1 = m by omega] using hM₁₀ (m - 1) (by omega)
  choose Ma hMa using fun (i : Fin 2) (r : Fin (N₁ + 1)) ↦
    exists_tail_monomial_eq_zero hk hlf heig htail 0 i (Finsupp.single 1 r.1)
  choose Mb hMb using fun (i : Fin 2) (r : Fin (N₁ + 1)) ↦
    exists_tail_monomial_eq_zero hk hlf heig htail 1 i (Finsupp.single 0 r.1)
  let N₂ : ℕ := max N₁
    (Finset.univ.sup fun p : Fin 2 × Fin (N₁ + 1) ↦ max (Ma p.1 p.2) (Mb p.1 p.2)) + 1
  have hN₁N₂ : N₁ < N₂ := by dsimp only [N₂]; omega
  refine ⟨2 * N₂, by omega, fun γ i hγ ↦ ?_⟩
  have hγ_eq : γ = Finsupp.single 0 (γ 0) + Finsupp.single 1 (γ 1) := by
    ext j; fin_cases j <;> simp
  have hγ_deg : γ.degree = γ 0 + γ 1 := by
    conv_lhs => rw [hγ_eq]
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  by_cases h1 : γ 1 ≤ N₁
  · have hle := Finset.le_sup
      (f := fun p : Fin 2 × Fin (N₁ + 1) ↦ max (Ma p.1 p.2) (Mb p.1 p.2))
      (Finset.mem_univ (i, ⟨γ 1, by omega⟩))
    have hlt : Ma i ⟨γ 1, by omega⟩ < N₂ := lt_of_le_of_lt ((le_max_left _ _).trans hle)
      (by dsimp only [N₂]; omega)
    have h := hMa i ⟨γ 1, by omega⟩ (γ 0 - 1) (by omega)
    rwa [show γ 0 - 1 + 1 = γ 0 by omega, add_comm, ← hγ_eq] at h
  · by_cases h0 : γ 0 ≤ N₁
    · have hle := Finset.le_sup
        (f := fun p : Fin 2 × Fin (N₁ + 1) ↦ max (Ma p.1 p.2) (Mb p.1 p.2))
        (Finset.mem_univ (i, ⟨γ 0, by omega⟩))
      have hlt : Mb i ⟨γ 0, by omega⟩ < N₂ := lt_of_le_of_lt ((le_max_right _ _).trans hle)
        (by dsimp only [N₂]; omega)
      have h := hMb i ⟨γ 0, by omega⟩ (γ 1 - 1) (by omega)
      rwa [show γ 1 - 1 + 1 = γ 1 by omega, ← hγ_eq] at h
    · push Not at h0 h1
      fin_cases i
      · change ⁅derivationMonomial K γ 0, v⁆ = 0
        have hbr : ⁅derivationMonomial K (Finsupp.single (1 : Fin 2) (γ 1)) 1,
            derivationMonomial K (Finsupp.single (1 : Fin 2) 1 + Finsupp.single 0 (γ 0)) 0⁆ =
            derivationMonomial K γ 0 := by
          suffices Finsupp.single 1 (γ 1) +
              (Finsupp.single 1 1 + Finsupp.single 0 (γ 0) - Finsupp.single 1 1) = γ by
            rw [derivationMonomial_lie, this]; simp
          ext j; fin_cases j <;> simp
        rw [← hbr]; exact lie_bracket_eq_zero_of_annihilate (h1_11 (γ 1) h1) (h1_10 (γ 0) h0)
      · change ⁅derivationMonomial K γ 1, v⁆ = 0
        have hbr : ⁅derivationMonomial K (Finsupp.single (0 : Fin 2) (γ 0)) 0,
            derivationMonomial K (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 (γ 1)) 1⁆ =
            derivationMonomial K γ 1 := by
          suffices Finsupp.single 0 (γ 0) +
              (Finsupp.single 0 1 + Finsupp.single 1 (γ 1) - Finsupp.single 0 1) = γ by
            rw [derivationMonomial_lie, this]; simp
          ext j; fin_cases j <;> simp
        rw [← hbr]; exact lie_bracket_eq_zero_of_annihilate (h1_00 (γ 0) h0) (h1_01 (γ 1) h1)

private lemma witt_monomial_of_large_coord {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    {M' : ℕ} (hM' : 0 < M') {v : V}
    (hvan : ∀ (α : Fin n →₀ ℕ) (i a : Fin n), M' < α.degree → a ≠ i → α a = 0 →
      ⁅derivationMonomial K α i, v⁆ = 0)
    {γ : Fin n →₀ ℕ} {i j₁ j₂ : Fin n}
    (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i) (hj₁₂ : j₂ ≠ j₁) (hgt : 2 * M' < γ j₁) :
    ⁅derivationMonomial K γ i, v⁆ = 0 := by
  classical
  let u : Fin n →₀ ℕ := (γ.erase i).erase j₁ + Finsupp.single j₁ (M' + 1)
  let w : Fin n →₀ ℕ := Finsupp.single i (γ i) + Finsupp.single j₁ (γ j₁ - M')
  have hu_i : u i = 0 := by simp [u, Finsupp.erase_ne hj₁.symm, Finsupp.single_eq_of_ne hj₁.symm]
  have hu_ann : ⁅derivationMonomial K u j₁, v⁆ = 0 :=
    hvan u j₁ i (by simp only [u, map_add, Finsupp.degree_single]; omega) hj₁.symm hu_i
  have hw_ann : ⁅derivationMonomial K w i, v⁆ = 0 :=
    hvan w i j₂ (by simp only [w, map_add, Finsupp.degree_single]; omega) hj₂
      (by simp [w, Finsupp.single_eq_of_ne hj₂, Finsupp.single_eq_of_ne hj₁₂])
  have hbr : ⁅derivationMonomial K u j₁, derivationMonomial K w i⁆ =
      ((γ j₁ - M' : ℕ) : K) • derivationMonomial K γ i := by
    rw [derivationMonomial_lie, hu_i, Nat.cast_zero, zero_smul, sub_zero,
      show w j₁ = γ j₁ - M' by simp [w, Finsupp.single_eq_of_ne hj₁]]
    congr 2; ext t
    rcases eq_or_ne t i with rfl | hti
    · simp [u, w, Finsupp.erase_ne hj₁.symm, Finsupp.single_eq_of_ne hj₁.symm]
    · rcases eq_or_ne t j₁ with rfl | htj
      · simp [u, w, Finsupp.single_eq_of_ne hj₁]; omega
      · simp [u, w, Finsupp.erase_ne htj, Finsupp.erase_ne hti, Finsupp.single_eq_of_ne hti,
          Finsupp.single_eq_of_ne htj]
  have h0 := lie_bracket_eq_zero_of_annihilate hu_ann hw_ann
  rw [hbr, smul_lie (R := K)] at h0
  exact (smul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (by omega))

private lemma witt_monomial_step_three_plus {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : 2 ≤ m) {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin (m + 1)) K) (MvPolynomial (Fin (m + 1)) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin (m + 1)) K) (MvPolynomial (Fin (m + 1)) K)) V]
    {M' : ℕ} (hM' : 0 < M') {v : V}
    (hvan : ∀ (α : Fin (m + 1) →₀ ℕ) (i a : Fin (m + 1)), M' < α.degree → a ≠ i → α a = 0 →
      ⁅derivationMonomial K α i, v⁆ = 0)
    (γ : Fin (m + 1) →₀ ℕ) (i : Fin (m + 1)) (hγ : 7 * M' < γ.degree) :
    ⁅derivationMonomial K γ i, v⁆ = 0 := by
  classical
  obtain ⟨j₁, hj₁⟩ := Fintype.exists_ne_of_one_lt_card
    (by simp; omega : 1 < Fintype.card (Fin (m + 1))) i
  have hne_pair : (Finset.univ \ {i, j₁} : Finset (Fin (m + 1))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hle : (Finset.univ : Finset (Fin (m + 1))).card ≤
        ({i, j₁} : Finset (Fin (m + 1))).card :=
      Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have h2 : ({i, j₁} : Finset (Fin (m + 1))).card ≤ 2 := Finset.card_le_two
    simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
  obtain ⟨j₂, hj₂_mem⟩ := hne_pair
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
    not_or] at hj₂_mem
  have hj₂ : j₂ ≠ i := hj₂_mem.1; have hj₁₂ : j₂ ≠ j₁ := hj₂_mem.2
  by_cases hgt1 : 2 * M' < γ j₁
  · exact witt_monomial_of_large_coord hM' hvan hj₁ hj₂ hj₁₂ hgt1
  by_cases hgt2 : 2 * M' < γ j₂
  · exact witt_monomial_of_large_coord hM' hvan hj₂ hj₁ hj₁₂.symm hgt2
  push Not at hgt1 hgt2
  let γ' : Fin (m + 1) →₀ ℕ := (γ.erase j₁).erase j₂
  have hγ_decomp : γ = γ' + Finsupp.single j₁ (γ j₁) + Finsupp.single j₂ (γ j₂) := by
    ext t; rcases eq_or_ne t j₁ with rfl | ht1
    · simp [γ', Finsupp.erase_ne hj₁₂.symm, Finsupp.single_eq_of_ne hj₁₂.symm]
    · rcases eq_or_ne t j₂ with rfl | ht2
      · simp [γ', Finsupp.single_eq_of_ne ht1]
      · simp [γ', Finsupp.erase_ne ht2, Finsupp.erase_ne ht1, Finsupp.single_eq_of_ne ht1,
          Finsupp.single_eq_of_ne ht2]
  have hγ'_deg : 3 * M' < γ'.degree := by
    have : γ.degree = γ'.degree + γ j₁ + γ j₂ := by
      conv_lhs => rw [hγ_decomp]; simp only [map_add, Finsupp.degree_single]
    omega
  let δ : Fin (m + 1) →₀ ℕ := γ' + Finsupp.single i 1
  let A : ℕ := δ i; let B : ℕ := (δ.erase i).degree
  have hA_pos : 1 ≤ A := by simp [A, δ]
  have hAB : A + B = δ.degree := by
    have hδ_eq : δ = δ.erase i + Finsupp.single i A := by
      ext t; rcases eq_or_ne t i with rfl | hti
      · simp [A]
      · simp [Finsupp.erase_ne hti, Finsupp.single_eq_of_ne hti]
    conv_rhs => rw [hδ_eq]; simp only [B, map_add, Finsupp.degree_single, add_comm]
  have hδ_deg : 3 * M' + 2 ≤ A + B := by
    have : δ.degree = γ'.degree + 1 := by simp only [δ, map_add, Finsupp.degree_single]
    omega
  have hex_ab : ∃ a b : ℕ, a ≤ A ∧ b ≤ B ∧ M' < a + b ∧ M' < (A - a) + (B - b) ∧ 2 * a ≠ A := by
    by_cases hA : A ≤ M' + 1
    · exact ⟨A, M' + 1 - A, le_rfl, by omega, by omega, by omega, by omega⟩
    · by_cases h2 : 2 * (M' + 1) ≠ A
      · exact ⟨M' + 1, 0, by omega, Nat.zero_le B, by omega, by omega, h2⟩
      · exact ⟨M' + 2, 0, by omega, Nat.zero_le B, by omega, by omega, by omega⟩
  obtain ⟨a, b, haA, hbB, hab_gt, hrem_gt, h2a⟩ := hex_ab
  obtain ⟨α₀, hα₀_le, hα₀_deg⟩ := exists_le_of_degree_eq hbB
  let α : Fin (m + 1) →₀ ℕ := α₀ + Finsupp.single i a
  let β : Fin (m + 1) →₀ ℕ := δ - α
  have hα₀_i : α₀ i = 0 := Nat.eq_zero_of_le_zero (by simpa using hα₀_le i)
  have hα_le : α ≤ δ := fun t ↦ by
    rcases eq_or_ne t i with rfl | hti
    · simp only [α, Finsupp.add_apply, hα₀_i, Finsupp.single_eq_same, zero_add]; exact haA
    · simp only [α, Finsupp.add_apply, Finsupp.single_eq_of_ne hti, add_zero]
      exact (hα₀_le t).trans (by simp [Finsupp.erase_ne hti])
  have hαβ : α + β = δ := add_tsub_cancel_of_le hα_le
  have hδ_j₁ : δ j₁ = 0 := by
    simp [δ, γ', Finsupp.erase_ne hj₁₂.symm, Finsupp.single_eq_of_ne hj₁]
  have hδ_j₂ : δ j₂ = 0 := by simp [δ, γ', Finsupp.single_eq_of_ne hj₂]
  have hα_deg : M' < α.degree := by
    simp only [α, map_add, hα₀_deg, Finsupp.degree_single]; omega
  have hβ_deg : M' < β.degree := by
    have hd : α.degree + β.degree = δ.degree := by rw [← map_add, hαβ]
    simp only [α, map_add, hα₀_deg, Finsupp.degree_single] at hd; omega
  let u : Fin (m + 1) →₀ ℕ := α + Finsupp.single j₁ (γ j₁)
  let w : Fin (m + 1) →₀ ℕ := β + Finsupp.single j₂ (γ j₂)
  have hu_ann : ⁅derivationMonomial K u i, v⁆ = 0 :=
    hvan u i j₂ (by simp only [u, map_add, Finsupp.degree_single]; omega) hj₂
      (by simp [u, Nat.eq_zero_of_le_zero (hδ_j₂ ▸ hα_le j₂), Finsupp.single_eq_of_ne hj₁₂])
  have hw_ann : ⁅derivationMonomial K w i, v⁆ = 0 :=
    hvan w i j₁ (by simp only [w, map_add, Finsupp.degree_single]; omega) hj₁
      (by simp [w, β, hδ_j₁, Finsupp.single_eq_of_ne hj₁₂.symm])
  have huw : u + w = γ + Finsupp.single i 1 := by
    calc u + w = (α + β) + Finsupp.single j₁ (γ j₁) + Finsupp.single j₂ (γ j₂) := by
            simp only [u, w]; abel
      _ = γ' + Finsupp.single j₁ (γ j₁) + Finsupp.single j₂ (γ j₂) + Finsupp.single i 1 := by
            rw [hαβ]; simp only [δ]; abel
      _ = γ + Finsupp.single i 1 := by rw [← hγ_decomp]
  have hbr : ⁅derivationMonomial K u i, derivationMonomial K w i⁆ =
      ((β i : K) - (α i : K)) • derivationMonomial K γ i := by
    have hwi : w i = β i := by simp [w, Finsupp.single_eq_of_ne hj₂.symm]
    have hui : u i = α i := by simp [u, Finsupp.single_eq_of_ne hj₁.symm]
    rw [derivationMonomial_lie, hwi, hui, sub_smul]
    have hterm : ∀ {x y : Fin (m + 1) →₀ ℕ}, x + y = γ + Finsupp.single i 1 →
        (y i : K) • derivationMonomial K (x + (y - Finsupp.single i 1)) i =
          (y i : K) • derivationMonomial K γ i := fun {x y} hxy ↦ by
      by_cases hy : y i = 0
      · simp [hy]
      · congr 2; ext t; have ht := DFunLike.congr_fun hxy t
        rcases eq_or_ne t i with rfl | hti
        · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same] at ht ⊢; omega
        · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hti,
            tsub_zero, add_zero] at ht ⊢; exact ht
    rw [← hwi, hterm huw, ← hui, hterm (add_comm u w ▸ huw), hwi, hui]
  have h0 := lie_bracket_eq_zero_of_annihilate hu_ann hw_ann
  rw [hbr, smul_lie (R := K)] at h0
  have hne : (β i : K) - (α i : K) ≠ 0 := by
    have hαi : α i = a := by simp [α, hα₀_i]
    rw [sub_ne_zero, show β i = A - a by simp [β, A, hαi], hαi]
    exact fun h ↦ h2a (by have := Nat.cast_injective h; omega)
  exact (smul_eq_zero.mp h0).resolve_left hne

private lemma exists_monomial_degree_gt_lie_eq_zero {K : Type*} [Field K] [CharZero K] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module K V]
      [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
      [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
      {k : Fin n → ℕ}, (∀ i, 0 < k i) →
      (∀ i, IsLocallyFiniteElem K
        (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V
        (derivationMonomial K (Finsupp.single i (k i + 1)) i)) →
      ∀ {v : V} {μ : Fin n → K} {N : ℕ},
      (∀ i : Fin n, ⁅derivationMonomial K (Finsupp.single i (k i + 1)) i, v⁆ = μ i • v) →
      (∀ i : Fin n, ∀ r ≥ N, ⁅derivationMonomial K (Finsupp.single i (r + 1)) i, v⁆ = 0) →
      ∃ M : ℕ, 0 < M ∧ ∀ (γ : Fin n →₀ ℕ) (i : Fin n), M < γ.degree →
        ⁅derivationMonomial K γ i, v⁆ = 0 := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨1, Nat.one_pos, fun _ i _ ↦ i.elim0⟩
  | succ n ih =>
    rcases n with _ | _ | m
    · intro _ _ _ _ _ _ _ _ v _ N _ htail
      refine ⟨N + 1, Nat.succ_pos N, fun γ i hγ ↦ ?_⟩
      fin_cases i
      change ⁅derivationMonomial K γ 0, v⁆ = 0
      have hγ_eq : γ = Finsupp.single 0 (γ 0) := by ext j; fin_cases j; simp
      have hγ_deg : γ.degree = γ 0 := by conv_lhs => rw [hγ_eq]; rw [Finsupp.degree_single]
      have h := htail 0 (γ 0 - 1) (by omega)
      rwa [show γ 0 - 1 + 1 = γ 0 by omega, ← hγ_eq] at h
    · intro _ _ _ _ _ _ hk hlf _ _ _ heig htail
      exact witt_monomial_case_two hk hlf heig htail
    · intro V _ _ _ _ k hk hlf v _ _ heig htail
      classical
      have hsub : ∀ a : Fin (m + 3),
          ∃ Ma : ℕ, 0 < Ma ∧ ∀ (α₀ : Fin (m + 2) →₀ ℕ) (b : Fin (m + 2)), Ma < α₀.degree →
            ⁅derivationMonomial K (α₀.mapDomain a.succAbove) (a.succAbove b), v⁆ = 0 := fun a ↦ by
        let Φ := wittSuccAboveHom K a
        let _ : LieRingModule
            (Derivation K (MvPolynomial (Fin (m + 2)) K) (MvPolynomial (Fin (m + 2)) K)) V :=
          LieRingModule.compLieHom V Φ
        let _ : LieModule K
            (Derivation K (MvPolynomial (Fin (m + 2)) K) (MvPolynomial (Fin (m + 2)) K)) V :=
          LieModule.compLieHom V Φ
        have hsingle : ∀ (b : Fin (m + 2)) (r : ℕ),
            Φ (derivationMonomial K (Finsupp.single b r) b) =
              derivationMonomial K (Finsupp.single (a.succAbove b) r) (a.succAbove b) :=
          fun b r ↦ by rw [wittSuccAboveHom_derivationMonomial, Finsupp.mapDomain_single]
        have hlf' : ∀ b : Fin (m + 2), IsLocallyFiniteElem K
            (Derivation K (MvPolynomial (Fin (m + 2)) K) (MvPolynomial (Fin (m + 2)) K)) V
            (derivationMonomial K (Finsupp.single b (k (a.succAbove b) + 1)) b) := fun b ↦ by
          rw [isLocallyFiniteElem_iff_exists_invariant]; intro u
          obtain ⟨W, hWfin, hWinv, huW⟩ :=
            (isLocallyFiniteElem_iff_exists_invariant K _ V _).mp (hlf (a.succAbove b)) u
          refine ⟨W, hWfin, fun w hw ↦ ?_, huW⟩
          change ⁅Φ (derivationMonomial K (Finsupp.single b (k (a.succAbove b) + 1)) b), w⁆ ∈ W
          rw [hsingle]; exact hWinv w hw
        obtain ⟨Ma, hMa_pos, hMa⟩ := ih
          (fun b ↦ hk (a.succAbove b)) hlf'
          (fun b ↦ by
            change ⁅Φ (derivationMonomial K (Finsupp.single b (k (a.succAbove b) + 1)) b), v⁆ = _
            rw [hsingle]; exact heig (a.succAbove b))
          (fun b r hr ↦ by
            change ⁅Φ (derivationMonomial K (Finsupp.single b (r + 1)) b), v⁆ = 0
            rw [hsingle]; exact htail (a.succAbove b) r hr)
        refine ⟨Ma, hMa_pos, fun α₀ b hdeg ↦ ?_⟩
        have h := hMa α₀ b hdeg
        change ⁅Φ (derivationMonomial K α₀ b), v⁆ = 0 at h
        rwa [wittSuccAboveHom_derivationMonomial] at h
      choose M_of _ hM_of using hsub
      let M' : ℕ := Finset.univ.sup M_of + 1
      have hvan : ∀ (α : Fin (m + 3) →₀ ℕ) (i a : Fin (m + 3)),
          M' < α.degree → a ≠ i → α a = 0 → ⁅derivationMonomial K α i, v⁆ = 0 :=
        fun α i a hdeg hai hαa ↦ by
          obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hai.symm
          let α₀ : Fin (m + 2) →₀ ℕ :=
            α.comapDomain a.succAbove Fin.succAbove_right_injective.injOn
          have hmap : α₀.mapDomain a.succAbove = α :=
            Finsupp.mapDomain_comapDomain a.succAbove Fin.succAbove_right_injective α
              fun t ht ↦ Fin.exists_succAbove_eq fun hta ↦
                (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp ht)) (hta ▸ hαa)
          have hdeg₀ : M_of a < α₀.degree := by
            have := Finset.le_sup (f := M_of) (Finset.mem_univ a)
            have : α₀.degree = α.degree := by rw [← hmap, Finsupp.degree_mapDomain]
            omega
          rw [← hmap]; exact hM_of a α₀ b hdeg₀
      exact ⟨7 * M', by omega, fun γ i hγ ↦
        witt_monomial_step_three_plus (m := m + 2) (by omega) (Nat.succ_pos _) hvan γ i hγ⟩

/-- **Proposition 6.3**: over a field `K` of characteristic zero, given a vector
`v` in a module `V` over `W_n(K)` that is a common eigenvector of locally finite derivations
`t_i^{k_i + 1} ∂_i` (`0 < k_i`) and is annihilated by `t_i^{r + 1} ∂_i` for all `r ≥ N`, there
exists a positive integer `M` such that `𝔤_{≥ M}` annihilates `v`. -/
theorem exists_wittGe_lie_eq_zero_of_locallyFinite {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (hlf : ∀ i, IsLocallyFiniteElem K
      (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V
      (derivationMonomial K (Finsupp.single i (k i + 1)) i))
    {v : V} {μ : Fin n → K} {N : ℕ}
    (heig : ∀ i : Fin n, ⁅derivationMonomial K (Finsupp.single i (k i + 1)) i, v⁆ = μ i • v)
    (htail : ∀ i : Fin n, ∀ r ≥ N, ⁅derivationMonomial K (Finsupp.single i (r + 1)) i, v⁆ = 0) :
    ∃ M : ℕ, 0 < M ∧ ∀ x ∈ wittGe K (Fin n) (M : ℤ), ⁅x, v⁆ = 0 := by
  obtain ⟨M, hM, hmon⟩ := exists_monomial_degree_gt_lie_eq_zero n hk hlf heig htail
  exact ⟨M, hM, fun _ hx ↦ lie_eq_zero_of_mem_wittGe_of_monomials hmon hx⟩

end FiltrationAnnihilation

/-! ## Section 6.4: Smooth vectors submodule and Theorem 6.4 `(1) ⟺ (2)` -/

section SmoothVectorsSubmodule

variable (R : Type*) (σ : Type*) (V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
  [LieRingModule (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]
  [LieModule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V]

/-- The `W_σ(R)`-Lie submodule of vectors annihilated by some filtration subalgebra
`wittGe R σ (T : ℤ)`. -/
def smoothVectorsSubmodule :
    LieSubmodule R (Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) V where
  carrier := { u : V | ∃ T : ℕ, ∀ x ∈ wittGe R σ (T : ℤ), ⁅x, u⁆ = 0 }
  add_mem' {u₁ u₂} := fun ⟨T₁, h₁⟩ ⟨T₂, h₂⟩ ↦
    ⟨max T₁ T₂, fun x hx ↦ by
      rw [lie_add,
        h₁ x (wittGe_antitone R σ (Int.ofNat_le.mpr (le_max_left T₁ T₂)) hx),
        h₂ x (wittGe_antitone R σ (Int.ofNat_le.mpr (le_max_right T₁ T₂)) hx),
        add_zero]⟩
  zero_mem' := ⟨0, fun x _ ↦ lie_zero x⟩
  smul_mem' c {u} := fun ⟨T, hT⟩ ↦
    ⟨T, fun x hx ↦ by rw [lie_smul, hT x hx, smul_zero]⟩
  lie_mem {y u} := fun ⟨T, hT⟩ ↦
    ⟨T + 1, fun x hx ↦ by
      have hy : y ∈ wittGe R σ (-1) := by rw [wittGe_neg_one_eq_top]; trivial
      have hxy : ⁅x, y⁆ ∈ wittGe R σ (T : ℤ) := by
        simpa only [Nat.cast_add, Nat.cast_one, add_neg_cancel_right] using
          lie_mem_wittGe R σ hx hy
      have hxT : x ∈ wittGe R σ (T : ℤ) :=
        wittGe_antitone R σ (by omega : (T : ℤ) ≤ ((T + 1 : ℕ) : ℤ)) hx
      rw [leibniz_lie, hT ⁅x, y⁆ hxy, hT x hxT, lie_zero, add_zero]⟩

/-- Defining formula for `smoothVectorsSubmodule`. -/
theorem smoothVectorsSubmodule_def :
    (smoothVectorsSubmodule R σ V : Set V) =
      { u : V | ∃ T : ℕ, ∀ x ∈ wittGe R σ (T : ℤ), ⁅x, u⁆ = 0 } := by
  rfl

@[simp, grind =]
theorem mem_smoothVectorsSubmodule_iff {u : V} :
    u ∈ smoothVectorsSubmodule R σ V ↔ ∃ T : ℕ, ∀ x ∈ wittGe R σ (T : ℤ), ⁅x, u⁆ = 0 := by
  rfl

/-- For finite `σ`, `smoothVectorsSubmodule R σ V = ⊤` if and only if `V` is a smooth
`W_σ(R)`-module. -/
theorem smoothVectorsSubmodule_eq_top_iff [Finite σ] :
    smoothVectorsSubmodule R σ V = ⊤ ↔ IsSmoothWittModule R σ V := by
  rw [SetLike.ext_iff, isSmoothWittModule_iff_wittGe]
  simp

end SmoothVectorsSubmodule

section InducedLocalFiniteness

private lemma isLocallyFiniteElem_of_isTrivial {K L V : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [LieModule.IsTrivial L V] (x : L) :
    IsLocallyFiniteElem K L V x := by
  rw [isLocallyFiniteElem_iff_exists_invariant]
  intro v
  refine ⟨Submodule.span K ({v} : Set V), Module.Finite.span_of_finite K (Set.finite_singleton v),
    fun w _ ↦ ?_, Submodule.subset_span (Set.mem_singleton v)⟩
  rw [trivial_lie_zero L V x w]
  exact zero_mem _

private lemma isLocallyFiniteElem_of_forall_exists_pow_eq_zero {K L W : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup W] [Module K W] [LieRingModule L W]
    [LieModule K L W] {x : L}
    (hnilp : ∀ w : W, ∃ m : ℕ, ((LieModule.toEnd K L W x) ^ (m + 1)) w = 0) :
    IsLocallyFiniteElem K L W x := by
  classical
  rw [isLocallyFiniteElem_iff]
  intro w
  obtain ⟨m, hm⟩ := hnilp w
  let f := LieModule.toEnd K L W x
  let S : Finset W := insert 0 ((Finset.range (m + 1)).image fun t ↦ (f ^ t) w)
  have hle : Submodule.span K (Set.range fun t : ℕ ↦ (f ^ t) w) ≤ Submodule.span K (S : Set W) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t, rfl⟩
    apply Submodule.subset_span
    rcases lt_or_ge t (m + 1) with hlt | hge
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr hlt, rfl⟩))
    · have hzero : (f ^ t) w = 0 := by
        rw [show t = (t - (m + 1)) + (m + 1) by omega, pow_add, mul_apply_eq_comp, hm, map_zero]
      dsimp only
      rw [hzero]
      exact Finset.mem_coe.mpr (Finset.mem_insert_self 0 _)
  have _ : FiniteDimensional K (Submodule.span K (S : Set W)) :=
    Module.Finite.span_of_finite K S.finite_toSet
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)

section AbelianFiltrationStep

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ]
variable {E : Type*} [AddCommGroup E] [Module K E]
  [LieRingModule (wittGe K σ 0) E] [LieModule K (wittGe K σ 0) E]

local notation "L" => Derivation K (MvPolynomial σ K) (MvPolynomial σ K)
local notation "A" => wittNegOne K σ
local notation "B" => wittGe K σ 0

private noncomputable def indFilt (m : ℤ) : Submodule K (LieModule.Induced K B E) :=
  LieModule.Induced.abelianFiltration (E := E) A (isCompl_wittNegOne_wittGe_zero K σ)
    (wittNegOneBasis K σ) m

private lemma lie_mem_indFilt_add_one_of_mem_wittNegOne {a : L} (ha : a ∈ A) (m : ℤ)
    {w : LieModule.Induced K B E} (hw : w ∈ indFilt (E := E) m) :
    ⁅a, w⁆ ∈ indFilt (E := E) (m + 1) := by
  have hsum : a = ∑ i : σ,
      ((wittNegOneBasis K σ).repr ⟨a, ha⟩ i) • (wittNegOneBasis K σ i : L) := by
    have h := congrArg (Submodule.subtype (A : Submodule K L))
      ((wittNegOneBasis K σ).sum_repr ⟨a, ha⟩).symm
    simpa only [map_sum, LinearMap.map_smul, Submodule.coe_subtype] using h
  rw [hsum, sum_lie]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [smul_lie]
  exact Submodule.smul_mem _ _
    (LieModule.Induced.lie_basis_mem_abelianFiltration_add_one A
      (isCompl_wittNegOne_wittGe_zero K σ) (wittNegOneBasis K σ) i m hw)

private lemma lie_mem_indFilt_of_mem_wittGe_zero :
    ∀ (r : ℕ) {b : L}, b ∈ B → ∀ {w : LieModule.Induced K B E},
      w ∈ indFilt (E := E) (r : ℤ) → ⁅b, w⁆ ∈ indFilt (E := E) (r : ℤ)
  | 0, b, hb, w, hw => by
    change w ∈ LieModule.Induced.abelianFiltration A _ _ 0 at hw
    rw [LieModule.Induced.abelianFiltration_zero_eq_range_of] at hw
    obtain ⟨e, rfl⟩ := hw
    change ⁅((⟨b, hb⟩ : B) : L), LieModule.Induced.of K B E e⁆ ∈
      LieModule.Induced.abelianFiltration A _ _ 0
    rw [LieModule.Induced.lie_of, LieModule.Induced.abelianFiltration_zero_eq_range_of]
    exact ⟨⁅(⟨b, hb⟩ : B), e⁆, rfl⟩
  | r + 1, b, hb, w, hw => by
    classical
    let eEq := LieModule.Induced.finsuppEquiv (E := E) A
      (isCompl_wittNegOne_wittGe_zero K σ) (wittNegOneBasis K σ)
    suffices hle : LieModule.Induced.abelianFiltration (E := E) A
        (isCompl_wittNegOne_wittGe_zero K σ) (wittNegOneBasis K σ) ((r + 1 : ℕ) : ℤ) ≤
        (indFilt (E := E) ((r + 1 : ℕ) : ℤ)).comap
          (LieModule.toEnd K L (LieModule.Induced K B E) b) from hle hw
    rw [LieModule.Induced.abelianFiltration_eq_span, Submodule.span_le]
    rintro _ ⟨α, e, hdeg, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LieModule.toEnd_apply_apply]
    rcases lt_or_eq_of_le (by omega : α.degree ≤ r + 1) with hlt | heq
    · have hu_r : eEq (Finsupp.single α e) ∈ indFilt (E := E) (r : ℤ) := by
        rw [indFilt, LieModule.Induced.abelianFiltration_eq_span]
        exact Submodule.subset_span ⟨α, e, by omega, rfl⟩
      exact LieModule.Induced.abelianFiltration_mono A (isCompl_wittNegOne_wittGe_zero K σ)
        (wittNegOneBasis K σ) (by omega) (lie_mem_indFilt_of_mem_wittGe_zero r hb hu_r)
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr
        (show α ≠ 0 from fun h0 ↦ by simp [h0] at heq)
      let γ : σ →₀ ℕ := α - Finsupp.single i 1
      have hγα : γ + Finsupp.single i 1 = α :=
        Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)
      have hγ_deg : γ.degree = r := by
        have hsum : (γ + Finsupp.single i 1).degree = γ.degree + 1 := by simp
        rw [hγα, heq] at hsum; omega
      let u := eEq (Finsupp.single γ e)
      have hu_r : u ∈ indFilt (E := E) (r : ℤ) := by
        rw [indFilt, LieModule.Induced.abelianFiltration_eq_span]
        exact Submodule.subset_span ⟨γ, e, by omega, rfl⟩
      have hshift : eEq (Finsupp.single α e) = ⁅(wittNegOneBasis K σ i : L), u⁆ := by
        rw [← hγα, ← LieModule.Induced.lie_finsuppEquiv_single]
      rw [hshift, leibniz_lie]
      refine add_mem ?_ ?_
      · have hsplit :
            ⁅b, (wittNegOneBasis K σ i : L)⁆ ∈ (A : Submodule K L) ⊔ (B : Submodule K L) := by
          rw [(isCompl_wittNegOne_wittGe_zero K σ).codisjoint.eq_top]; trivial
        obtain ⟨a', ha', b', hb', hdecomp⟩ := Submodule.mem_sup.mp hsplit
        rw [← hdecomp, add_lie]
        refine add_mem ?_ ?_
        · simpa only [Nat.cast_add, Nat.cast_one] using
            lie_mem_indFilt_add_one_of_mem_wittNegOne ha' (r : ℤ) hu_r
        · exact LieModule.Induced.abelianFiltration_mono A (isCompl_wittNegOne_wittGe_zero K σ)
            (wittNegOneBasis K σ) (by omega) (lie_mem_indFilt_of_mem_wittGe_zero r hb' hu_r)
      · simpa only [indFilt, Nat.cast_add, Nat.cast_one] using
          LieModule.Induced.lie_basis_mem_abelianFiltration_add_one A
            (isCompl_wittNegOne_wittGe_zero K σ) (wittNegOneBasis K σ) i (r : ℤ)
            (lie_mem_indFilt_of_mem_wittGe_zero r hb hu_r)

private lemma lie_mem_indFilt_sub_one_of_annihilate {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hann : ∀ (y : B), y ∈ wittGeIdeal K σ ℓ → ∀ e : E, ⁅y, e⁆ = 0) :
    ∀ (r : ℕ) {x : L}, x ∈ wittGe K σ (ℓ : ℤ) → ∀ {w : LieModule.Induced K B E},
      w ∈ indFilt (E := E) (r : ℤ) → ⁅x, w⁆ ∈ indFilt (E := E) ((r : ℤ) - 1)
  | 0, x, hx, w, hw => by
    change w ∈ LieModule.Induced.abelianFiltration A _ _ 0 at hw
    rw [LieModule.Induced.abelianFiltration_zero_eq_range_of] at hw
    obtain ⟨e, rfl⟩ := hw
    let xB : B := ⟨x, wittGe_antitone K σ (by omega : (0 : ℤ) ≤ (ℓ : ℤ)) hx⟩
    change ⁅(xB : L), LieModule.Induced.of K B E e⁆ ∈ indFilt (E := E) ((0 : ℕ) - 1)
    rw [LieModule.Induced.lie_of, hann xB hx e, map_zero]
    exact zero_mem _
  | r + 1, x, hx, w, hw => by
    classical
    let eEq := LieModule.Induced.finsuppEquiv (E := E) A
      (isCompl_wittNegOne_wittGe_zero K σ) (wittNegOneBasis K σ)
    have hr_eq : (((r + 1 : ℕ) : ℤ) - 1) = (r : ℤ) := by omega
    rw [hr_eq]
    suffices hle : LieModule.Induced.abelianFiltration (E := E) A
        (isCompl_wittNegOne_wittGe_zero K σ) (wittNegOneBasis K σ) ((r + 1 : ℕ) : ℤ) ≤
        (indFilt (E := E) (r : ℤ)).comap
          (LieModule.toEnd K L (LieModule.Induced K B E) x) from hle hw
    rw [LieModule.Induced.abelianFiltration_eq_span, Submodule.span_le]
    rintro _ ⟨α, e, hdeg, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LieModule.toEnd_apply_apply]
    rcases lt_or_eq_of_le (by omega : α.degree ≤ r + 1) with hlt | heq
    · have hu_r : eEq (Finsupp.single α e) ∈ indFilt (E := E) (r : ℤ) := by
        rw [indFilt, LieModule.Induced.abelianFiltration_eq_span]
        exact Submodule.subset_span ⟨α, e, by omega, rfl⟩
      exact LieModule.Induced.abelianFiltration_mono A (isCompl_wittNegOne_wittGe_zero K σ)
        (wittNegOneBasis K σ) (by omega)
        (lie_mem_indFilt_sub_one_of_annihilate hℓ hann r hx hu_r)
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr
        (show α ≠ 0 from fun h0 ↦ by simp [h0] at heq)
      let γ : σ →₀ ℕ := α - Finsupp.single i 1
      have hγα : γ + Finsupp.single i 1 = α :=
        Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)
      have hγ_deg : γ.degree = r := by
        have hsum : (γ + Finsupp.single i 1).degree = γ.degree + 1 := by simp
        rw [hγα, heq] at hsum; omega
      let u := eEq (Finsupp.single γ e)
      have hu_r : u ∈ indFilt (E := E) (r : ℤ) := by
        rw [indFilt, LieModule.Induced.abelianFiltration_eq_span]
        exact Submodule.subset_span ⟨γ, e, by omega, rfl⟩
      have hshift : eEq (Finsupp.single α e) = ⁅(wittNegOneBasis K σ i : L), u⁆ := by
        rw [← hγα, ← LieModule.Induced.lie_finsuppEquiv_single]
      rw [hshift, leibniz_lie]
      refine add_mem ?_ ?_
      · have hx1 : x ∈ wittGe K σ 1 := wittGe_antitone K σ (by omega : (1 : ℤ) ≤ (ℓ : ℤ)) hx
        have hb0 : ⁅x, (wittNegOneBasis K σ i : L)⁆ ∈ B := by
          have hmem : (wittNegOneBasis K σ i : L) ∈ wittGe K σ (-1) := by
            rw [wittGe_neg_one_eq_top]; trivial
          simpa using lie_mem_wittGe K σ hx1 hmem
        exact lie_mem_indFilt_of_mem_wittGe_zero r hb0 hu_r
      · have hprev := lie_mem_indFilt_sub_one_of_annihilate hℓ hann r hx hu_r
        have hstep := LieModule.Induced.lie_basis_mem_abelianFiltration_add_one A
          (isCompl_wittNegOne_wittGe_zero K σ) (wittNegOneBasis K σ) i ((r : ℤ) - 1) hprev
        simpa only [indFilt, sub_add_cancel] using hstep

private lemma pow_toEnd_eq_zero_of_mem_indFilt {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hann : ∀ (y : B), y ∈ wittGeIdeal K σ ℓ → ∀ e : E, ⁅y, e⁆ = 0)
    {x : L} (hx : x ∈ wittGe K σ (ℓ : ℤ)) :
    ∀ (r : ℕ) {w : LieModule.Induced K B E}, w ∈ indFilt (E := E) (r : ℤ) →
      ((LieModule.toEnd K L (LieModule.Induced K B E) x) ^ (r + 1)) w = 0
  | 0, w, hw => by
    have h := lie_mem_indFilt_sub_one_of_annihilate hℓ hann 0 hx hw
    rw [indFilt, LieModule.Induced.abelianFiltration_of_neg A
      (isCompl_wittNegOne_wittGe_zero K σ) (wittNegOneBasis K σ) (by omega),
      Submodule.mem_bot] at h
    simpa using h
  | r + 1, w, hw => by
    have hxw : ⁅x, w⁆ ∈ indFilt (E := E) (r : ℤ) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
        lie_mem_indFilt_sub_one_of_annihilate hℓ hann (r + 1) hx hw
    rw [pow_succ, mul_apply_eq_comp, LieModule.toEnd_apply_apply]
    exact pow_toEnd_eq_zero_of_mem_indFilt hℓ hann hx r hxw

end AbelianFiltrationStep

/-- Every element `x ∈ wittGe K σ (ℓ : ℤ)` (`1 ≤ ℓ`) acts locally finitely (in fact locally
nilpotently) on the induced module `LieModule.Induced K (wittGe K σ 0) E` whenever
`wittGeIdeal K σ ℓ` annihilates `E` (consequence of Lemma 4.1 `\label{NOT-submodule}`). -/
theorem isLocallyFiniteElem_induced_of_wittGe_annihilate {K : Type*} [Field K]
    {σ : Type*} [Finite σ] {E : Type*} [AddCommGroup E] [Module K E]
    [LieRingModule (wittGe K σ 0) E] [LieModule K (wittGe K σ 0) E] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hann : ∀ (y : wittGe K σ 0), y ∈ wittGeIdeal K σ ℓ → ∀ e : E, ⁅y, e⁆ = 0)
    {x : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} (hx : x ∈ wittGe K σ (ℓ : ℤ)) :
    IsLocallyFiniteElem K (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
      (LieModule.Induced K (wittGe K σ 0) E) x := by
  classical
  cases nonempty_fintype σ
  refine isLocallyFiniteElem_of_forall_exists_pow_eq_zero fun w ↦ ?_
  let eEq := LieModule.Induced.finsuppEquiv (E := E) (wittNegOne K σ)
    (isCompl_wittNegOne_wittGe_zero K σ) (wittNegOneBasis K σ)
  let r : ℕ := (eEq.symm w).support.sup Finsupp.degree
  have hw : w ∈ indFilt (E := E) (r : ℤ) := by
    rw [indFilt, LieModule.Induced.mem_abelianFiltration_iff]
    intro α hα
    by_contra hne
    have hle : α.degree ≤ r :=
      Finset.le_sup (f := Finsupp.degree) (Finsupp.mem_support_iff.mpr hne)
    omega
  exact ⟨r, pow_toEnd_eq_zero_of_mem_indFilt hℓ hann hx r hw⟩

end InducedLocalFiniteness

section MainCharacterization

private lemma nontrivial_of_isIrreducible (K L V : Type*) [CommRing K] [LieRing L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule.IsIrreducible K L V] :
    Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact bot_ne_top (Subsingleton.elim (⊥ : LieSubmodule K L V) ⊤)

/-- **Theorem 6.4 `(1) ⟹ (2)`**: over an algebraically closed field `K` of
characteristic zero, if `V` is an irreducible `W_n(K)`-module on which `t_i^{k_i + 1} ∂_i`
(`0 < k_i`) acts locally finitely for every `i : Fin n`, then `V` is a smooth `W_n(K)`-module. -/
theorem isSmoothWittModule_of_exists_locallyFinite
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule.IsIrreducible K
      (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    (h : ∃ k : Fin n → ℕ, (∀ i, 0 < k i) ∧
      ∀ i : Fin n, IsLocallyFiniteElem K
        (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V
        (derivationMonomial K (Finsupp.single i (k i + 1)) i)) :
    IsSmoothWittModule K (Fin n) V := by
  have _ : Nontrivial V := nontrivial_of_isIrreducible K
    (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V
  obtain ⟨k, hk, hlf⟩ := h
  obtain ⟨v, μ, N, hv0, _, heig, htail⟩ := exists_common_eigenvector_tail_zero hk hlf
  obtain ⟨M, _, hM⟩ := exists_wittGe_lie_eq_zero_of_locallyFinite hk hlf heig htail
  have hv_mem : v ∈ smoothVectorsSubmodule K (Fin n) V := ⟨M, hM⟩
  have hne_bot : smoothVectorsSubmodule K (Fin n) V ≠ ⊥ := fun hbot ↦
    hv0 (((LieSubmodule.eq_bot_iff _).mp hbot) v hv_mem)
  have htop : smoothVectorsSubmodule K (Fin n) V = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hne_bot
  exact (smoothVectorsSubmodule_eq_top_iff K (Fin n) V).mp htop

/-- **Theorem 6.4 `(2) ⟹ (1)`**: over a field `K` of characteristic zero, for
every irreducible smooth `W_n(K)`-module `V`, there exist positive integers `k_1, …, k_n` such that
each `t_i^{k_i + 1} ∂_i` acts locally finitely on `V`. -/
theorem exists_locallyFinite_of_isSmoothWittModule
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule.IsIrreducible K
      (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [IsSmoothWittModule K (Fin n) V] :
    ∃ k : Fin n → ℕ, (∀ i, 0 < k i) ∧
      ∀ i : Fin n, IsLocallyFiniteElem K
        (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V
        (derivationMonomial K (Finsupp.single i (k i + 1)) i) := by
  let L := Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)
  by_cases htriv : LieModule.IsTrivial L V
  · have _ : LieModule.IsTrivial L V := htriv
    exact ⟨fun _ ↦ 1, fun _ ↦ Nat.one_pos, fun i ↦ isLocallyFiniteElem_of_isTrivial _⟩
  · have _ : Nontrivial V := nontrivial_of_isIrreducible K L V
    let ℓ : ℕ := wittHeight K (Fin n) V
    have hℓ : 1 ≤ ℓ := one_le_wittHeight_of_isIrreducible_not_isTrivial htriv
    let E := wittAnnSubmodule K (Fin n) V ℓ
    have _ : Nontrivial E := instNontrivialWittAnnSubmoduleWittHeight K (Fin n) V
    obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
    have hincl_ne : E.incl ≠ 0 := fun h0 ↦
      he₀ (Subtype.ext (by simpa using congrArg (fun g ↦ (g e₀ : V)) h0))
    have hsurj : Function.Surjective (LieModule.Induced.lift E.incl) :=
      LieModule.Induced.surjective_lift_of_isIrreducible E.incl hincl_ne
    have hann : ∀ (y : wittGe K (Fin n) 0), y ∈ wittGeIdeal K (Fin n) ℓ → ∀ e : E, ⁅y, e⁆ = 0 :=
      fun y hy e ↦ Subtype.ext
        ((mem_wittAnnSubmodule_iff K (Fin n) V).mp e.2 y.1 ((mem_wittGeIdeal_iff K (Fin n)).mp hy))
    refine ⟨fun _ ↦ ℓ, fun _ ↦ hℓ, fun i ↦ ?_⟩
    have hx_mem : derivationMonomial K (Finsupp.single i (ℓ + 1)) i ∈
        wittGe K (Fin n) (ℓ : ℤ) :=
      derivationMonomial_mem_wittGe K (Fin n) (by simp) i
    exact IsLocallyFiniteElem.of_surjective hsurj
      (isLocallyFiniteElem_induced_of_wittGe_annihilate hℓ hann hx_mem)

/-- **Theorem 6.4 `(1) ⟺ (2)`**: over an algebraically closed field `K` of
characteristic zero, an irreducible module `V` over the polynomial Witt Lie algebra `W_n(K)` is
smooth if and only if there exist positive integers `k_1, …, k_n` such that each
`t_i^{k_i + 1} ∂_i` acts locally finitely on `V`. -/
theorem isSmoothWittModule_iff_exists_locallyFinite
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V]
    [LieModule.IsIrreducible K
      (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V] :
    IsSmoothWittModule K (Fin n) V ↔
      ∃ k : Fin n → ℕ, (∀ i, 0 < k i) ∧
        ∀ i : Fin n, IsLocallyFiniteElem K
          (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) V
          (derivationMonomial K (Finsupp.single i (k i + 1)) i) :=
  ⟨fun h ↦ @exists_locallyFinite_of_isSmoothWittModule K _ _ n V _ _ _ _ _ h,
    isSmoothWittModule_of_exists_locallyFinite⟩

end MainCharacterization

end Papers.arxiv_2506_18262
