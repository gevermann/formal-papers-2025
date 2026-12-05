module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruslan Nauryzbaev, Ivan Shestakov, Ualbai
   Umirbaev, "Chein Automorphisms of Free Metabelian Anticommutative Algebras",
   arXiv:2512.11688, https://arxiv.org/abs/2512.11688v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.FreeAnticommutative.UniversalDerivation
public import Papers.arxiv_2512_11688.CheinRankTwo
public import Mathlib.Algebra.Algebra.NonUnitalHom

/-!
# Power-Series Filtration, Tangent Derivations, and Lemma 7

Formalization of Section 6 and the filtration setup of Section 7 of Ruslan Nauryzbaev, Ivan
Shestakov, and Ualbai Umirbaev, *"Chein Automorphisms of Free Metabelian Anticommutative Algebras"*
(`arXiv:2512.11688v1`).

## Main declarations

- **Filtration monoids $\mathrm{IE}(B, k)$ and tangent derivation $T(\phi)$ (Section 6)**:
  `FreeAnticommRank`, `freeGen`, `ieSubmonoid` ($\mathrm{IE}(B, k)$), `tangentDeriv` ($T_i(\phi)$),
  and `tangentDeriv_ne_zero_of_not_mem_ieSubmonoid_succ`.
- **Endomorphism $\sigma$ (`eq. (f15)`) and Lemma 7**:
  `sigmaEnd` ($\sigma = (\xi_1 + (\xi_3 \xi_2)\xi_1, \xi_2, \dots, \xi_n)$ for $n \ge 3$),
  `sigmaEnd_mem_ieSubmonoid_two`, `sigmaEnd_notMem_ieSubmonoid_three`,
  `tangentDeriv_two_sigmaEnd`, and `lemma7_divergence_tangent_sigma_ne_zero`
  ($\mathrm{div}(T(\sigma)) \ne 0$).
- **Filtration subgroups $\mathrm{IA}(A, k)$, approximate tameness, absolute wildness, and the
  Chein automorphism $\tau$ (`eq. (f16)`) (Section 7)**:
  `iaFiltrationSubgroup` ($\mathrm{IA}(A, k)$), `IsApproximatelyTame`, `IsAbsolutelyWild`,
  `tauAut` ($\tau = (x_1 + (x_3 x_2)x_1, x_2, \dots, x_n)$), and `isCheinAut_tauAut`.

## Axioms

All results are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open PaperLib
open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2512_11688

/-! ### 1. Filtration Monoids $\mathrm{IE}(B, k)$ and Tangent Derivation $T(\phi)$ (Section 6) -/

section FreeFiltration

/-- The free anticommutative algebra $B = K_{\mathrm{AC}}\langle \xi_1, \dots, \xi_n \rangle$ on
`n` generators over a field `K`. -/
abbrev FreeAnticommRank (K : Type*) (n : ℕ) [Field K] : Type _ :=
  FreeAnticommAlgebra K (Fin n)

/-- The `i`-th canonical generator $\xi_i$ of `FreeAnticommRank K n`. -/
@[expose] noncomputable def freeGen (K : Type*) {n : ℕ} [Field K] (i : Fin n) :
    FreeAnticommRank K n :=
  FreeAnticommAlgebra.of K i

/-- Definitional unfolding of `freeGen`. -/
theorem freeGen_def (K : Type*) {n : ℕ} [Field K] (i : Fin n) :
    freeGen K i = FreeAnticommAlgebra.of K i := rfl

/-- Image of `freeGen K j` under the canonical projection $B \to A$. -/
theorem mkFromFreeAnticomm_freeGen {K : Type*} {n : ℕ} [Field K] (j : Fin n) :
    FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K (freeGen K j) = gen K j := rfl

private lemma freeEnd_sub_mem_powIdeal_of_gens {K : Type*} {n k : ℕ} [Field K]
    (φ : FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n)
    (hφ : ∀ i : Fin n,
      φ (freeGen K i) - freeGen K i ∈ NonAssocAlg.powIdeal K (FreeAnticommRank K n) (k + 1))
    (b : FreeAnticommRank K n) :
    φ b - b ∈ NonAssocAlg.powIdeal K (FreeAnticommRank K n) (k + 1) := by
  let I := NonAssocAlg.powIdeal K (FreeAnticommRank K n) (k + 1)
  have hmem : b ∈ Submodule.span K
      (Set.range (FreeAnticommAlgebra.word K : FreeMagma (Fin n) → FreeAnticommRank K n)) := by
    rw [FreeAnticommAlgebra.span_word_eq_top K (Fin n)]; exact Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ ↦ φ x - x ∈ I)
    ?_ (by simp)
    (fun x y _ _ hx hy ↦ by
      rw [map_add, show (φ x + φ y) - (x + y) = (φ x - x) + (φ y - y) by abel]
      exact add_mem hx hy)
    (fun r x _ hx ↦ by rw [map_smul, ← smul_sub]; exact SMulMemClass.smul_mem r hx) hmem
  rintro _ ⟨w, rfl⟩
  induction w with
  | ih1 i => exact hφ i
  | ih2 u v ihu ihv =>
    rw [FreeAnticommAlgebra.word_mul, map_mul]
    have hsplit : φ (FreeAnticommAlgebra.word K u) * φ (FreeAnticommAlgebra.word K v) -
        FreeAnticommAlgebra.word K u * FreeAnticommAlgebra.word K v =
        (φ (FreeAnticommAlgebra.word K u) - FreeAnticommAlgebra.word K u) *
          φ (FreeAnticommAlgebra.word K v) +
        FreeAnticommAlgebra.word K u *
          (φ (FreeAnticommAlgebra.word K v) - FreeAnticommAlgebra.word K v) := by
      rw [sub_mul, mul_sub]; abel
    rw [hsplit]; exact add_mem (I.mul_mem_right _ ihu) (I.mul_mem_left _ ihv)

/-- Composition monoid structure on endomorphisms of `FreeAnticommRank K n`. -/
noncomputable scoped instance instMonoidFreeAnticommRankEnd
    {K : Type*} {n : ℕ} [Field K] :
    Monoid (FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n) where
  mul φ ψ := φ.comp ψ
  mul_assoc _ _ _ := NonUnitalAlgHom.ext fun _ ↦ rfl
  one := NonUnitalAlgHom.id K (FreeAnticommRank K n)
  one_mul _ := NonUnitalAlgHom.ext fun _ ↦ rfl
  mul_one _ := NonUnitalAlgHom.ext fun _ ↦ rfl

/-- The filtration submonoid $\mathrm{IE}(B, k)$ of endomorphisms of `FreeAnticommRank K n`
inducing the identity on $B / B^{k+1}$ (Section 6, p. 8). -/
@[expose] noncomputable def ieSubmonoid (K : Type*) (n : ℕ) [Field K] (k : ℕ) :
    Submonoid (FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n) where
  carrier := {φ | ∀ i : Fin n,
    φ (freeGen K i) - freeGen K i ∈ NonAssocAlg.powIdeal K (FreeAnticommRank K n) (k + 1)}
  mul_mem' {φ ψ} hφ hψ i := by
    have h1 := φ.map_mem_powIdeal (hψ i)
    have heq : (φ * ψ) (freeGen K i) - freeGen K i =
        φ (ψ (freeGen K i) - freeGen K i) + (φ (freeGen K i) - freeGen K i) := by
      change φ (ψ (freeGen K i)) - freeGen K i = _; rw [map_sub]; abel
    rw [heq]; exact add_mem h1 (hφ i)
  one_mem' i := by
    change freeGen K i - freeGen K i ∈ NonAssocAlg.powIdeal K (FreeAnticommRank K n) (k + 1)
    rw [sub_self]; exact zero_mem _

/-- Membership characterization for `ieSubmonoid K n k`. -/
@[simp, grind =]
theorem mem_ieSubmonoid_iff {K : Type*} {n k : ℕ} [Field K]
    (φ : FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n) :
    φ ∈ ieSubmonoid K n k ↔
      ∀ i : Fin n,
        φ (freeGen K i) - freeGen K i ∈ NonAssocAlg.powIdeal K (FreeAnticommRank K n) (k + 1) :=
  Iff.rfl

/-- An endomorphism `φ` lies in `ieSubmonoid K n k` if and only if its induced endomorphism on
$B / B^{k+1}$ is the identity. -/
theorem mem_ieSubmonoid_iff_modPowEnd_eq_id {K : Type*} {n k : ℕ} [Field K]
    (φ : FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n) :
    φ ∈ ieSubmonoid K n k ↔
      NonAssocAlg.modPowEnd (k + 1) φ = NonUnitalAlgHom.id K _ := by
  refine ⟨fun hφ ↦ ?_, fun hid i ↦ ?_⟩
  · refine NonAssocIdeal.Quotient.nonUnitalAlgHom_ext fun b ↦ ?_
    change NonAssocIdeal.Quotient.mk _ (φ b) = NonAssocIdeal.Quotient.mk _ b
    rw [NonAssocIdeal.Quotient.mk_eq_mk_iff]
    exact freeEnd_sub_mem_powIdeal_of_gens φ ((mem_ieSubmonoid_iff φ).mp hφ) b
  · have hq := DFunLike.congr_fun hid
      (NonAssocIdeal.Quotient.mk (NonAssocAlg.powIdeal K (FreeAnticommRank K n) (k + 1))
        (freeGen K i))
    change NonAssocIdeal.Quotient.mk _ (φ (freeGen K i)) =
      NonAssocIdeal.Quotient.mk _ (freeGen K i) at hq
    rw [NonAssocIdeal.Quotient.mk_eq_mk_iff] at hq
    exact hq

/-- The filtration `ieSubmonoid K n` is descending: `k₁ ≤ k₂ → IE(B, k₂) ≤ IE(B, k₁)`. -/
theorem ieSubmonoid_antitone (K : Type*) (n : ℕ) [Field K] :
    Antitone (ieSubmonoid K n) := by
  intro k₁ k₂ hk φ hφ i
  exact NonAssocAlg.powIdeal_antitone K (FreeAnticommRank K n)
    (Nat.add_le_add_right hk 1) ((mem_ieSubmonoid_iff φ).mp hφ i)

/-- At level `0`, $\mathrm{IE}(B, 0)$ is the entire endomorphism monoid $\mathrm{End}(B)$. -/
theorem ieSubmonoid_zero_eq_top (K : Type*) (n : ℕ) [Field K] :
    ieSubmonoid K n 0 = ⊤ := by
  ext φ
  simp [mem_ieSubmonoid_iff, NonAssocAlg.powIdeal_one]

/-- The **degree-`i` tangent derivation** $T_i(\phi) = \sum_{j=1}^n f_j \partial_j$ of an
endomorphism $\phi$ of `FreeAnticommRank K n`, where $f_j$ is the degree-`(i + 1)` homogeneous
component of $\phi(\xi_j) - \xi_j$ (Section 6, p. 8). -/
@[expose] noncomputable def tangentDeriv (K : Type*) {n : ℕ} [Field K] (i : ℕ)
    (φ : FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n) :
    FreeAnticommAlgebra.AnticommDerivation K (Fin n) :=
  FreeAnticommAlgebra.AnticommDerivation.ofGenMap fun j ↦
    FreeAnticommAlgebra.homogeneousProj K (Fin n) (i + 1) (φ (freeGen K j) - freeGen K j)

/-- Definitional unfolding of `tangentDeriv`. -/
theorem tangentDeriv_def (K : Type*) {n : ℕ} [Field K] (i : ℕ)
    (φ : FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n) :
    tangentDeriv K i φ =
      FreeAnticommAlgebra.AnticommDerivation.ofGenMap fun j ↦
        FreeAnticommAlgebra.homogeneousProj K (Fin n) (i + 1) (φ (freeGen K j) - freeGen K j) :=
  rfl

/-- Evaluation of `tangentDeriv K i φ` on a generator `freeGen K j`. -/
@[simp, grind =]
theorem tangentDeriv_freeGen {K : Type*} {n : ℕ} [Field K] (i : ℕ)
    (φ : FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n) (j : Fin n) :
    tangentDeriv K i φ (freeGen K j) =
      FreeAnticommAlgebra.homogeneousProj K (Fin n) (i + 1) (φ (freeGen K j) - freeGen K j) :=
  FreeAnticommAlgebra.AnticommDerivation.ofGenMap_of _ j

/-- For $\phi \in \mathrm{IE}(B, i)$, each generator image decomposes as
$\phi(\xi_j) = \xi_j + f_j + F_j$ where $f_j = T_i(\phi)(\xi_j)$ is homogeneous of degree
$i + 1$ and $F_j \in B^{i + 2}$. -/
theorem ieSubmonoid_decomp {K : Type*} {n i : ℕ} [Field K]
    {φ : FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n}
    (hφ : φ ∈ ieSubmonoid K n i) (j : Fin n) :
    ∃ F ∈ NonAssocAlg.powIdeal K (FreeAnticommRank K n) (i + 2),
      φ (freeGen K j) = freeGen K j + tangentDeriv K i φ (freeGen K j) + F ∧
      tangentDeriv K i φ (freeGen K j) ∈
        FreeAnticommAlgebra.homogeneousSubmodule K (Fin n) (i + 1) := by
  let x := φ (freeGen K j) - freeGen K j
  refine ⟨x - tangentDeriv K i φ (freeGen K j), ?_, by dsimp [x]; abel, ?_⟩
  · rw [FreeAnticommAlgebra.mem_powIdeal_iff_homogeneousProj_eq_zero (by omega)]
    intro d hd
    rw [tangentDeriv_freeGen, map_sub]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hd) with hlt | rfl
    · have h1 := (FreeAnticommAlgebra.mem_powIdeal_iff_homogeneousProj_eq_zero (by omega) x).mp
        (hφ j) d hlt
      have h2 := FreeAnticommAlgebra.homogeneousProj_orthog (by omega : d ≠ i + 1) x
      rw [h1, h2, sub_self]
    · rw [FreeAnticommAlgebra.homogeneousProj_idem, sub_self]
  · rw [tangentDeriv_freeGen]
    exact FreeAnticommAlgebra.homogeneousProj_mem_homogeneousSubmodule (i + 1) x

/-- If $\phi \in \mathrm{IE}(B, i) \setminus \mathrm{IE}(B, i + 1)$, then its tangent derivation
$T_i(\phi)$ is nonzero. -/
theorem tangentDeriv_ne_zero_of_not_mem_ieSubmonoid_succ {K : Type*} {n i : ℕ} [Field K]
    {φ : FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n}
    (h1 : φ ∈ ieSubmonoid K n i) (h2 : φ ∉ ieSubmonoid K n (i + 1)) :
    tangentDeriv K i φ ≠ 0 := by
  intro hzero; apply h2; intro j
  rw [FreeAnticommAlgebra.mem_powIdeal_iff_homogeneousProj_eq_zero (by omega)]
  intro d hd
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hd) with hlt | rfl
  · exact (FreeAnticommAlgebra.mem_powIdeal_iff_homogeneousProj_eq_zero (by omega)
      (φ (freeGen K j) - freeGen K j)).mp (h1 j) d hlt
  · have hj := congrArg (fun D ↦ D (freeGen K j)) hzero
    simpa [tangentDeriv_freeGen] using hj

end FreeFiltration

/-! ### 2. Endomorphism $\sigma$ (`eq. (f15)`) and Lemma 7 -/

section SigmaAndLemma7

/-- Regularity of the magma word $\xi_3 \xi_2$ in rank $n \ge 3$. -/
theorem isRegular_fin_two_mul_one {n : ℕ} (hn : 3 ≤ n) :
    FreeMagma.IsRegular
      (FreeMagma.of (⟨2, by omega⟩ : Fin n) * FreeMagma.of (⟨1, by omega⟩ : Fin n)) := by
  rw [FreeMagma.isRegular_mul_iff]
  refine ⟨FreeMagma.isRegular_of _, FreeMagma.isRegular_of _, ?_⟩
  rw [FreeMagma.degLex_of_lt_of_iff]
  exact Fin.mk_lt_mk.mpr (by omega)

private lemma isRegular_fin_two_mul_one_mul_zero {n : ℕ} (hn : 3 ≤ n) :
    FreeMagma.IsRegular
      ((FreeMagma.of (⟨2, by omega⟩ : Fin n) * FreeMagma.of (⟨1, by omega⟩ : Fin n)) *
        FreeMagma.of (⟨0, by omega⟩ : Fin n)) := by
  rw [FreeMagma.isRegular_mul_iff]
  exact ⟨isRegular_fin_two_mul_one hn, FreeMagma.isRegular_of _,
    FreeMagma.degLex_lt_of_length_lt (by simp [FreeMagma.length])⟩

/-- The endomorphism $\sigma = (\xi_1 + (\xi_3 \xi_2)\xi_1, \xi_2, \dots, \xi_n)$ (`eq. (f15)`)
of `FreeAnticommRank K n` for $n \ge 3$. -/
@[expose] noncomputable def sigmaEnd (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    FreeAnticommRank K n →ₙₐ[K] FreeAnticommRank K n :=
  FreeAnticommAlgebra.lift K (FreeAnticommAlgebra.isAnticommutativeMul K (Fin n))
    (fun j ↦
      if j = ⟨0, by omega⟩ then
        freeGen K ⟨0, by omega⟩ +
          (freeGen K ⟨2, by omega⟩ * freeGen K ⟨1, by omega⟩) * freeGen K ⟨0, by omega⟩
      else freeGen K j)

/-- Definitional unfolding of `sigmaEnd`. -/
theorem sigmaEnd_def (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    sigmaEnd K n hn =
      FreeAnticommAlgebra.lift K (FreeAnticommAlgebra.isAnticommutativeMul K (Fin n))
        (fun j ↦
          if j = ⟨0, by omega⟩ then
            freeGen K ⟨0, by omega⟩ +
              (freeGen K ⟨2, by omega⟩ * freeGen K ⟨1, by omega⟩) * freeGen K ⟨0, by omega⟩
          else freeGen K j) := rfl

/-- Evaluation of `sigmaEnd` on the first generator $\xi_1$ (`0` in `Fin n`). -/
@[simp, grind =]
theorem sigmaEnd_freeGen_zero (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    sigmaEnd K n hn (freeGen K ⟨0, by omega⟩) =
      freeGen K ⟨0, by omega⟩ +
        (freeGen K ⟨2, by omega⟩ * freeGen K ⟨1, by omega⟩) * freeGen K ⟨0, by omega⟩ := by
  simp [sigmaEnd_def, freeGen_def]

/-- Evaluation of `sigmaEnd` on generators $\xi_j$ with $j \ne 0$. -/
theorem sigmaEnd_freeGen_of_ne_zero (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n)
    {j : Fin n} (hj : j ≠ ⟨0, by omega⟩) :
    sigmaEnd K n hn (freeGen K j) = freeGen K j := by
  simp [sigmaEnd_def, freeGen_def, hj]

/-- $\sigma \in \mathrm{IE}(B, 2)$ (Section 7, p. 9). -/
theorem sigmaEnd_mem_ieSubmonoid_two (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    sigmaEnd K n hn ∈ ieSubmonoid K n 2 := by
  intro j
  by_cases hj : j = ⟨0, by omega⟩
  · subst hj
    rw [sigmaEnd_freeGen_zero, add_sub_cancel_left]
    let w : FreeMagma (Fin n) :=
      (FreeMagma.of (⟨2, by omega⟩ : Fin n) * FreeMagma.of ⟨1, by omega⟩) *
        FreeMagma.of ⟨0, by omega⟩
    have hword :
        (freeGen K ⟨2, by omega⟩ * freeGen K ⟨1, by omega⟩) * freeGen K ⟨0, by omega⟩ =
          FreeAnticommAlgebra.word K w := by simp [w, freeGen_def]
    have hdeg : w.degree = 2 + 1 := rfl
    rw [hword, ← hdeg]
    exact FreeAnticommAlgebra.word_mem_powIdeal (R := K) w
  · rw [sigmaEnd_freeGen_of_ne_zero K n hn hj, sub_self]; exact zero_mem _

/-- Explicit generator formula $T_2(\sigma) = ((\xi_3 \xi_2)\xi_1)\partial_1$ for the tangent
derivation of $\sigma$ (Section 6, p. 8). -/
theorem tangentDeriv_two_sigmaEnd (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    tangentDeriv K 2 (sigmaEnd K n hn) =
      FreeAnticommAlgebra.AnticommDerivation.ofGenMap
        (fun j ↦
          if j = ⟨0, by omega⟩ then
            (freeGen K ⟨2, by omega⟩ * freeGen K ⟨1, by omega⟩) * freeGen K ⟨0, by omega⟩
          else 0) := by
  refine FreeAnticommAlgebra.AnticommDerivation.ext_of fun j ↦ ?_
  have hlhs : tangentDeriv K 2 (sigmaEnd K n hn) (FreeAnticommAlgebra.of K j) =
      FreeAnticommAlgebra.homogeneousProj K (Fin n) 3
        (sigmaEnd K n hn (freeGen K j) - freeGen K j) :=
    tangentDeriv_freeGen 2 (sigmaEnd K n hn) j
  have hrhs :
      FreeAnticommAlgebra.AnticommDerivation.ofGenMap
        (fun k : Fin n ↦
          if k = ⟨0, by omega⟩ then
            (freeGen K ⟨2, by omega⟩ * freeGen K ⟨1, by omega⟩) * freeGen K ⟨0, by omega⟩
          else 0)
        (FreeAnticommAlgebra.of K j) =
      if j = ⟨0, by omega⟩ then
        (freeGen K ⟨2, by omega⟩ * freeGen K ⟨1, by omega⟩) * freeGen K ⟨0, by omega⟩
      else 0 :=
    FreeAnticommAlgebra.AnticommDerivation.ofGenMap_of _ j
  rw [hlhs, hrhs]
  by_cases hj : j = ⟨0, by omega⟩
  · subst hj
    rw [sigmaEnd_freeGen_zero, add_sub_cancel_left, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    let w : FreeMagma (Fin n) :=
      (FreeMagma.of (⟨2, by omega⟩ : Fin n) * FreeMagma.of ⟨1, by omega⟩) *
        FreeMagma.of ⟨0, by omega⟩
    have hword :
        (freeGen K ⟨2, by omega⟩ * freeGen K ⟨1, by omega⟩) * freeGen K ⟨0, by omega⟩ =
          FreeAnticommAlgebra.word K w := by simp [w, freeGen_def]
    have hdeg : w.degree = 3 := rfl
    rw [hword, ← hdeg]
    exact FreeAnticommAlgebra.homogeneousProj_word_self w
  · rw [sigmaEnd_freeGen_of_ne_zero K n hn hj, sub_self, map_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h hj]

/-- $\sigma \notin \mathrm{IE}(B, 3)$ (Section 7, p. 9). -/
theorem sigmaEnd_notMem_ieSubmonoid_three (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    sigmaEnd K n hn ∉ ieSubmonoid K n 3 := by
  intro hmem
  have h0 := hmem ⟨0, by omega⟩
  rw [sigmaEnd_freeGen_zero, add_sub_cancel_left,
    FreeAnticommAlgebra.mem_powIdeal_iff_homogeneousProj_eq_zero (by omega)] at h0
  have hp3 := h0 3 (by omega)
  let w : FreeMagma (Fin n) :=
    (FreeMagma.of (⟨2, by omega⟩ : Fin n) * FreeMagma.of ⟨1, by omega⟩) * FreeMagma.of ⟨0, by omega⟩
  have hword :
      (freeGen K ⟨2, by omega⟩ * freeGen K ⟨1, by omega⟩) * freeGen K ⟨0, by omega⟩ =
        FreeAnticommAlgebra.word K w := by simp [w, freeGen_def]
  have hdeg : w.degree = 3 := rfl
  rw [hword, ← hdeg, FreeAnticommAlgebra.homogeneousProj_word_self] at hp3
  exact FreeAnticommAlgebra.word_regular_ne_zero K
    ⟨w, isRegular_fin_two_mul_one_mul_zero hn⟩ hp3

/-- Evaluation of $\frac{\partial ((\xi_3 \xi_2)\xi_1)}{\partial \xi_1} = -R_{\xi_3 \xi_2}$ in
`UniversalEnv K (Fin n)`. -/
theorem foxDeriv_sigma_term (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    FreeAnticommAlgebra.foxDeriv K (Fin n)
      ((freeGen K ⟨2, by omega⟩ * freeGen K ⟨1, by omega⟩) * freeGen K ⟨0, by omega⟩)
      ⟨0, by omega⟩ =
      -FreeAlgebra.ι K
        ⟨FreeMagma.of (⟨2, by omega⟩ : Fin n) * FreeMagma.of (⟨1, by omega⟩ : Fin n),
          isRegular_fin_two_mul_one hn⟩ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  change FreeAnticommAlgebra.foxDeriv K (Fin n)
    ((FreeAnticommAlgebra.of K i₂ * FreeAnticommAlgebra.of K i₁) * FreeAnticommAlgebra.of K i₀)
    i₀ = -FreeAlgebra.ι K ⟨FreeMagma.of i₂ * FreeMagma.of i₁, isRegular_fin_two_mul_one hn⟩
  rw [FreeAnticommAlgebra.foxDeriv_mul, FreeAnticommAlgebra.foxDeriv_mul,
    FreeAnticommAlgebra.foxDeriv_of_self,
    FreeAnticommAlgebra.foxDeriv_of_ne (Fin.ne_of_val_ne (by simp [i₀, i₂])),
    FreeAnticommAlgebra.foxDeriv_of_ne (Fin.ne_of_val_ne (by simp [i₀, i₁]))]
  simp only [zero_mul, sub_self, zero_sub, one_mul]
  rw [← FreeAnticommAlgebra.word_of K i₂, ← FreeAnticommAlgebra.word_of K i₁,
    ← FreeAnticommAlgebra.word_mul,
    FreeAnticommAlgebra.rightMulOp_word_regular
      ⟨FreeMagma.of i₂ * FreeMagma.of i₁, isRegular_fin_two_mul_one hn⟩]

/-- **Lemma 7**: the cyclic divergence $\mathrm{div}(T(\sigma))$ of the tangent
derivation $T(\sigma) = T_2(\sigma)$ is nonzero over any field $K$. -/
theorem lemma7_divergence_tangent_sigma_ne_zero (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    (tangentDeriv K 2 (sigmaEnd K n hn)).divergence ≠ 0 := by
  rw [tangentDeriv_two_sigmaEnd, FreeAnticommAlgebra.AnticommDerivation.divergence_ofGenMap]
  have hsum :
      (∑ i : Fin n,
        FreeAnticommAlgebra.foxDeriv K (Fin n)
          (if i = ⟨0, by omega⟩ then
            (freeGen K ⟨2, by omega⟩ * freeGen K ⟨1, by omega⟩) * freeGen K ⟨0, by omega⟩
          else 0) i) =
        -FreeAlgebra.ι K
          ⟨FreeMagma.of (⟨2, by omega⟩ : Fin n) * FreeMagma.of (⟨1, by omega⟩ : Fin n),
            isRegular_fin_two_mul_one hn⟩ := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [foxDeriv_sigma_term K n hn]
    · intro i _ hi; simp [hi]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsum, FreeAlgebra.commutatorQuotientMk_def, Submodule.mkQ_apply, ne_eq,
    Submodule.Quotient.mk_eq_zero]
  exact FreeAlgebra.neg_ι_notMem_commutatorSubmodule _

end SigmaAndLemma7

/-! ### 3. Filtration $\mathrm{IA}(A, k)$, Approximate Tameness, and $\tau$ -/

section MetabelianFiltration

/-- The filtration subgroup $\mathrm{IA}(A, k) \le \mathrm{Aut}(A)$ of automorphisms inducing the
identity on $A / A^{k+1}$ (Section 7, p. 9). -/
@[expose] noncomputable def iaFiltrationSubgroup (K : Type*) (n : ℕ) [Field K] (k : ℕ) :
    Subgroup (MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n) where
  carrier := {φ | ∀ j : Fin n,
    φ (gen K j) - gen K j ∈ NonAssocAlg.powIdeal K (MetabelianAnticommAlg K n) (k + 1)}
  mul_mem' {φ ψ} hφ hψ j := by
    have h1 := φ.toNonUnitalAlgHom.map_mem_powIdeal (hψ j)
    have heq : (φ * ψ) (gen K j) - gen K j =
        φ.toNonUnitalAlgHom (ψ (gen K j) - gen K j) + (φ (gen K j) - gen K j) := by
      change φ (ψ (gen K j)) - gen K j = φ (ψ (gen K j) - gen K j) + (φ (gen K j) - gen K j)
      rw [map_sub]; abel
    rw [heq]; exact add_mem h1 (hφ j)
  one_mem' j := by
    change gen K j - gen K j ∈ NonAssocAlg.powIdeal K (MetabelianAnticommAlg K n) (k + 1)
    rw [sub_self]; exact zero_mem _
  inv_mem' {φ} hφ j := by
    have h1 := φ⁻¹.toNonUnitalAlgHom.map_mem_powIdeal (hφ j)
    have heq : φ⁻¹ (gen K j) - gen K j = -(φ⁻¹.toNonUnitalAlgHom (φ (gen K j) - gen K j)) := by
      change φ.symm (gen K j) - gen K j = -(φ.symm (φ (gen K j) - gen K j))
      rw [map_sub, φ.symm_apply_apply]; abel
    rw [heq]; exact neg_mem h1

/-- Membership characterization for `iaFiltrationSubgroup K n k`. -/
@[simp, grind =]
theorem mem_iaFiltrationSubgroup_iff {K : Type*} {n k : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n) :
    φ ∈ iaFiltrationSubgroup K n k ↔
      ∀ j : Fin n,
        φ (gen K j) - gen K j ∈ NonAssocAlg.powIdeal K (MetabelianAnticommAlg K n) (k + 1) :=
  Iff.rfl

/-- Any automorphism `φ ∈ iaFiltrationSubgroup K n k` satisfies `φ a - a ∈ A^{k+1}` for all
`a : MetabelianAnticommAlg K n`. -/
theorem metabelianAut_sub_mem_powIdeal_of_gens {K : Type*} {n k : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n)
    (hφ : φ ∈ iaFiltrationSubgroup K n k) (a : MetabelianAnticommAlg K n) :
    φ a - a ∈ NonAssocAlg.powIdeal K (MetabelianAnticommAlg K n) (k + 1) := by
  let I := NonAssocAlg.powIdeal K (MetabelianAnticommAlg K n) (k + 1)
  obtain ⟨b, rfl⟩ := FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm_surjective K a
  have hmem : b ∈ Submodule.span K
      (Set.range (FreeAnticommAlgebra.word K : FreeMagma (Fin n) → FreeAnticommRank K n)) := by
    rw [FreeAnticommAlgebra.span_word_eq_top K (Fin n)]; exact Submodule.mem_top
  refine Submodule.span_induction
    (p := fun x _ ↦
      φ (FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K x) -
        FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K x ∈ I)
    ?_ (by simp)
    (fun x y _ _ hx hy ↦ by
      rw [map_add, map_add,
        show (φ (FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K x) +
              φ (FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K y)) -
            (FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K x +
              FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K y) =
          (φ (FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K x) -
              FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K x) +
            (φ (FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K y) -
              FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K y) by abel]
      exact add_mem hx hy)
    (fun r x _ hx ↦ by rw [map_smul, map_smul, ← smul_sub]; exact SMulMemClass.smul_mem r hx) hmem
  rintro _ ⟨w, rfl⟩
  induction w with
  | ih1 j => exact hφ j
  | ih2 u v ihu ihv =>
    rw [FreeAnticommAlgebra.word_mul, map_mul, map_mul]
    set x := FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K (FreeAnticommAlgebra.word K u)
    set y := FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K (FreeAnticommAlgebra.word K v)
    have hsplit : φ x * φ y - x * y = (φ x - x) * φ y + x * (φ y - y) := by
      rw [sub_mul, mul_sub]; abel
    rw [hsplit]; exact add_mem (I.mul_mem_right _ ihu) (I.mul_mem_left _ ihv)

/-- An automorphism `φ` lies in `iaFiltrationSubgroup K n k` if and only if its induced
automorphism on $A / A^{k+1}$ is the identity. -/
theorem mem_iaFiltrationSubgroup_iff_modPowAut_eq_refl {K : Type*} {n k : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n) :
    φ ∈ iaFiltrationSubgroup K n k ↔
      NonAssocAlg.modPowAut (k + 1) φ = NonUnitalAlgEquiv.refl K _ := by
  refine ⟨fun hφ ↦ ?_, fun hid j ↦ ?_⟩
  · refine NonUnitalAlgEquiv.ext fun q ↦ ?_
    obtain ⟨a, rfl⟩ := NonAssocIdeal.Quotient.mk_surjective _ q
    rw [NonAssocAlg.modPowAut_mk, NonUnitalAlgEquiv.refl_apply,
      NonAssocIdeal.Quotient.mk_eq_mk_iff]
    exact metabelianAut_sub_mem_powIdeal_of_gens φ hφ a
  · have hq := DFunLike.congr_fun hid
      (NonAssocIdeal.Quotient.mk (NonAssocAlg.powIdeal K (MetabelianAnticommAlg K n) (k + 1))
        (gen K j))
    rw [NonAssocAlg.modPowAut_mk, NonUnitalAlgEquiv.refl_apply,
      NonAssocIdeal.Quotient.mk_eq_mk_iff] at hq
    exact hq

/-- At level `0`, $\mathrm{IA}(A, 0)$ is the entire automorphism group $\mathrm{Aut}(A)$. -/
theorem iaFiltrationSubgroup_zero_eq_top (K : Type*) (n : ℕ) [Field K] :
    iaFiltrationSubgroup K n 0 = ⊤ := by
  ext φ
  simp [mem_iaFiltrationSubgroup_iff, NonAssocAlg.powIdeal_one]

/-- $\mathrm{IA}(A, 1) = \mathrm{IAut}(A)$ (Section 7, eq. `(f16)`–central series). -/
theorem iaFiltrationSubgroup_one_eq_iaSubgroup (K : Type*) (n : ℕ) [Field K] :
    iaFiltrationSubgroup K n 1 = iaSubgroup K n := by
  ext φ; rw [mem_iaFiltrationSubgroup_iff, mem_iaSubgroup_iff, commutatorIdeal_def]

/-- The filtration `iaFiltrationSubgroup K n` is descending: `k₁ ≤ k₂ → IA(A, k₂) ≤ IA(A, k₁)`. -/
theorem iaFiltrationSubgroup_antitone (K : Type*) (n : ℕ) [Field K] :
    Antitone (iaFiltrationSubgroup K n) := by
  intro k₁ k₂ hk φ hφ j
  exact NonAssocAlg.powIdeal_antitone K (MetabelianAnticommAlg K n)
    (Nat.add_le_add_right hk 1) ((mem_iaFiltrationSubgroup_iff φ).mp hφ j)

/-- An automorphism $\phi \in \mathrm{Aut}(A)$ is **approximately tame** if for every
$k \in \mathbb{N}$ there exists a tame automorphism $\psi \in \mathrm{TAut}(A)$ with
$\phi \psi^{-1} \in \mathrm{IA}(A, k)$ (Section 7, p. 9). -/
@[expose] def IsApproximatelyTame {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n) : Prop :=
  ∀ k : ℕ, ∃ ψ ∈ tameSubgroup K n, φ * ψ.symm ∈ iaFiltrationSubgroup K n k

/-- Definitional unfolding of `IsApproximatelyTame`. -/
theorem isApproximatelyTame_def {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n) :
    IsApproximatelyTame φ =
      ∀ k : ℕ, ∃ ψ ∈ tameSubgroup K n, φ * ψ.symm ∈ iaFiltrationSubgroup K n k := rfl

/-- Characterization of `IsApproximatelyTame`. -/
@[simp, grind =]
theorem isApproximatelyTame_iff {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n) :
    IsApproximatelyTame φ ↔
      ∀ k : ℕ, ∃ ψ ∈ tameSubgroup K n, φ * ψ.symm ∈ iaFiltrationSubgroup K n k := Iff.rfl

/-- Sequence characterization of approximate tameness: $\phi$ is approximately tame if and only if
there exists a sequence $(\psi_k)_{k \in \mathbb{N}}$ of tame automorphisms such that
$\phi \psi_k^{-1} \in \mathrm{IA}(A, k)$ for every $k \in \mathbb{N}$. -/
theorem isApproximatelyTame_iff_exists_seq {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n) :
    IsApproximatelyTame φ ↔
      ∃ ψ : ℕ → (MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n),
        (∀ k : ℕ, ψ k ∈ tameSubgroup K n) ∧
        ∀ k : ℕ, φ * (ψ k).symm ∈ iaFiltrationSubgroup K n k := by
  refine ⟨fun h ↦ ?_, fun ⟨ψ, hψ, hia⟩ k ↦ ⟨ψ k, hψ k, hia k⟩⟩
  exact ⟨fun k ↦ Classical.choose (h k), fun k ↦ (Classical.choose_spec (h k)).1,
    fun k ↦ (Classical.choose_spec (h k)).2⟩

/-- Every tame automorphism is approximately tame. -/
theorem isApproximatelyTame_of_mem_tameSubgroup {K : Type*} {n : ℕ} [Field K]
    {φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n}
    (hφ : φ ∈ tameSubgroup K n) :
    IsApproximatelyTame φ :=
  fun k ↦ ⟨φ, hφ, fun j ↦ by
    change φ (φ.symm (gen K j)) - gen K j ∈ _
    rw [NonUnitalAlgEquiv.apply_symm_apply, sub_self]
    exact zero_mem _⟩

/-- An automorphism $\phi \in \mathrm{Aut}(A)$ is **absolutely wild** if it is not approximately
tame (Section 7, p. 9). -/
@[expose] def IsAbsolutelyWild {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n) : Prop :=
  ¬ IsApproximatelyTame φ

/-- Definitional unfolding of `IsAbsolutelyWild`. -/
theorem isAbsolutelyWild_def {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n) :
    IsAbsolutelyWild φ = ¬ IsApproximatelyTame φ := rfl

/-- Characterization of `IsAbsolutelyWild`. -/
@[simp, grind =]
theorem isAbsolutelyWild_iff {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n) :
    IsAbsolutelyWild φ ↔ ¬ IsApproximatelyTame φ := Iff.rfl

/-- The inverse endomorphism $\tau^{-1} = (x_1 - (x_3 x_2)x_1, x_2, \dots, x_n)$ of `tauAut`. -/
@[expose] noncomputable def tauInvHom (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n :=
  endOfTuple fun j ↦
    if j = ⟨0, by omega⟩ then
      gen K (⟨0, by omega⟩ : Fin n) -
        (gen K (⟨2, by omega⟩ : Fin n) * gen K (⟨1, by omega⟩ : Fin n)) *
          gen K (⟨0, by omega⟩ : Fin n)
    else gen K j

/-- Evaluation of `tauInvHom` on generators. -/
theorem tauInvHom_gen (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) (j : Fin n) :
    tauInvHom K n hn (gen K j) =
      if j = ⟨0, by omega⟩ then
        gen K (⟨0, by omega⟩ : Fin n) -
          (gen K (⟨2, by omega⟩ : Fin n) * gen K (⟨1, by omega⟩ : Fin n)) *
            gen K (⟨0, by omega⟩ : Fin n)
      else gen K j :=
  endOfTuple_gen _ j

private lemma metabelian_double_bracket_zero {K : Type*} {n : ℕ} [Field K] (hn : 3 ≤ n) :
    (gen K (⟨2, by omega⟩ : Fin n) * gen K (⟨1, by omega⟩ : Fin n)) *
      ((gen K (⟨2, by omega⟩ : Fin n) * gen K (⟨1, by omega⟩ : Fin n)) *
        gen K (⟨0, by omega⟩ : Fin n)) = 0 :=
  mul_eq_zero_of_mem_commutatorIdeal
    (mul_mem_commutatorIdeal (gen K (⟨2, by omega⟩ : Fin n)) (gen K (⟨1, by omega⟩ : Fin n)))
    (mul_mem_commutatorIdeal (gen K (⟨2, by omega⟩ : Fin n) * gen K (⟨1, by omega⟩ : Fin n))
      (gen K (⟨0, by omega⟩ : Fin n)))

/-- The Chein automorphism $\tau = (x_1 + (x_3 x_2)x_1, x_2, \dots, x_n)$ (`eq. (f16)`) of
`MetabelianAnticommAlg K n` for $n \ge 3$, induced by $\sigma$ (`sigmaEnd K n hn`). -/
@[expose] noncomputable def tauAut (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n :=
  { FreeAnticommAlgebra.descendMetabelianEnd (sigmaEnd K n hn) with
    invFun := tauInvHom K n hn
    left_inv := fun x ↦ by
      have hcomp :
          (tauInvHom K n hn).comp (FreeAnticommAlgebra.descendMetabelianEnd (sigmaEnd K n hn)) =
            NonUnitalAlgHom.id K (MetabelianAnticommAlg K n) := by
        refine FreeMetabelianAnticommAlgebra.hom_ext fun j ↦ ?_
        change tauInvHom K n hn
          (FreeAnticommAlgebra.descendMetabelianEnd (sigmaEnd K n hn) (gen K j)) = gen K j
        conv_lhs => rw [gen_def, FreeAnticommAlgebra.descendMetabelianEnd_of, ← freeGen_def]
        by_cases hj : j = ⟨0, by omega⟩
        · subst hj
          have h20 : (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by simp)
          have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by simp)
          rw [sigmaEnd_freeGen_zero, map_add, map_mul, map_mul, mkFromFreeAnticomm_freeGen,
            mkFromFreeAnticomm_freeGen, mkFromFreeAnticomm_freeGen, map_add, map_mul, map_mul,
            tauInvHom_gen, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            tauInvHom_gen, ite_eq_right_iff.mpr fun h ↦ absurd h h20,
            tauInvHom_gen, ite_eq_right_iff.mpr fun h ↦ absurd h h10,
            mul_sub, metabelian_double_bracket_zero hn, sub_zero, sub_add_cancel]
        · rw [sigmaEnd_freeGen_of_ne_zero K n hn hj, mkFromFreeAnticomm_freeGen,
            tauInvHom_gen, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      exact DFunLike.congr_fun hcomp x
    right_inv := fun x ↦ by
      have hcomp :
          (FreeAnticommAlgebra.descendMetabelianEnd (sigmaEnd K n hn)).comp (tauInvHom K n hn) =
            NonUnitalAlgHom.id K (MetabelianAnticommAlg K n) := by
        refine FreeMetabelianAnticommAlgebra.hom_ext fun j ↦ ?_
        change FreeAnticommAlgebra.descendMetabelianEnd (sigmaEnd K n hn)
          (tauInvHom K n hn (gen K j)) = gen K j
        rw [tauInvHom_gen]
        by_cases hj : j = ⟨0, by omega⟩
        · subst hj
          have h20 : (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by simp)
          have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by simp)
          have hdesc (k : Fin n) :
              FreeAnticommAlgebra.descendMetabelianEnd (sigmaEnd K n hn) (gen K k) =
                FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K
                  (sigmaEnd K n hn (freeGen K k)) :=
            FreeAnticommAlgebra.descendMetabelianEnd_of _ k
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, map_sub, map_mul, map_mul,
            hdesc, hdesc, hdesc, sigmaEnd_freeGen_zero,
            sigmaEnd_freeGen_of_ne_zero K n hn h20,
            sigmaEnd_freeGen_of_ne_zero K n hn h10,
            map_add, map_mul, map_mul,
            mkFromFreeAnticomm_freeGen, mkFromFreeAnticomm_freeGen, mkFromFreeAnticomm_freeGen,
            mul_add, metabelian_double_bracket_zero hn, add_zero, add_sub_cancel_right]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
          conv_lhs =>
            rw [gen_def, FreeAnticommAlgebra.descendMetabelianEnd_of, ← freeGen_def,
              sigmaEnd_freeGen_of_ne_zero K n hn hj, mkFromFreeAnticomm_freeGen]
      exact DFunLike.congr_fun hcomp x }

/-- Underlying endomorphism of `tauAut K n hn`. -/
theorem tauAut_toNonUnitalAlgHom (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    (tauAut K n hn).toNonUnitalAlgHom =
      FreeAnticommAlgebra.descendMetabelianEnd (sigmaEnd K n hn) := rfl

/-- Evaluation of `tauAut` on the first generator $x_1$ (`0` in `Fin n`). -/
@[simp, grind =]
theorem tauAut_gen_zero (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    tauAut K n hn (gen K ⟨0, by omega⟩) =
      gen K (⟨0, by omega⟩ : Fin n) +
        (gen K (⟨2, by omega⟩ : Fin n) * gen K (⟨1, by omega⟩ : Fin n)) *
          gen K (⟨0, by omega⟩ : Fin n) := by
  change FreeAnticommAlgebra.descendMetabelianEnd (sigmaEnd K n hn) (gen K ⟨0, by omega⟩) = _
  conv_lhs => rw [gen_def, FreeAnticommAlgebra.descendMetabelianEnd_of, ← freeGen_def]
  rw [sigmaEnd_freeGen_zero, map_add, map_mul, map_mul, mkFromFreeAnticomm_freeGen,
    mkFromFreeAnticomm_freeGen, mkFromFreeAnticomm_freeGen]

/-- Evaluation of `tauAut` on generators $x_j$ with $j \ne 0$. -/
theorem tauAut_gen_of_ne_zero (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n)
    {j : Fin n} (hj : j ≠ ⟨0, by omega⟩) :
    tauAut K n hn (gen K j) = gen K j := by
  change FreeAnticommAlgebra.descendMetabelianEnd (sigmaEnd K n hn) (gen K j) = gen K j
  conv_lhs => rw [gen_def, FreeAnticommAlgebra.descendMetabelianEnd_of, ← freeGen_def]
  rw [sigmaEnd_freeGen_of_ne_zero K n hn hj, mkFromFreeAnticomm_freeGen]

/-- $\tau$ is a Chein automorphism (`IsCheinAut (tauAut K n hn)`). -/
theorem isCheinAut_tauAut (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    IsCheinAut (tauAut K n hn) := by
  refine ⟨⟨0, by omega⟩, 1,
    (gen K (⟨2, by omega⟩ : Fin n) * gen K (⟨1, by omega⟩ : Fin n)) *
      gen K (⟨0, by omega⟩ : Fin n), fun j ↦ ?_⟩
  by_cases hj : j = ⟨0, by omega⟩
  · subst hj; simp
  · rw [tauAut_gen_of_ne_zero K n hn hj, ite_eq_right_iff.mpr fun h ↦ absurd h hj]

/-- $\tau \in \mathrm{ATAut}(A)$. -/
theorem tauAut_mem_almostTameSubgroup (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    tauAut K n hn ∈ almostTameSubgroup K n :=
  subset_almostTameSubgroup (isCheinAut_tauAut K n hn)

/-- $\tau \in \mathrm{IAut}(A)$. -/
theorem tauAut_mem_iaSubgroup (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    tauAut K n hn ∈ iaSubgroup K n := by
  rw [mem_iaSubgroup_iff]; intro j; by_cases hj : j = ⟨0, by omega⟩
  · subst hj; rw [tauAut_gen_zero, add_sub_cancel_left]; exact mul_mem_commutatorIdeal _ _
  · rw [tauAut_gen_of_ne_zero K n hn hj, sub_self]; exact zero_mem _

/-- $\tau \in \mathrm{IA}(A, 2)$. -/
theorem tauAut_mem_iaFiltrationSubgroup_two (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    tauAut K n hn ∈ iaFiltrationSubgroup K n 2 := by
  intro j; by_cases hj : j = ⟨0, by omega⟩
  · subst hj; rw [tauAut_gen_zero, add_sub_cancel_left]
    exact NonAssocAlg.mul_mem_powIdeal (by omega : 1 ≤ 2) (le_refl 1)
      (NonAssocAlg.mul_mem_powIdeal (le_refl 1) (le_refl 1) (by simp) (by simp)) (by simp)
  · rw [tauAut_gen_of_ne_zero K n hn hj, sub_self]; exact zero_mem _

end MetabelianFiltration

end Papers.arxiv_2512_11688

end
