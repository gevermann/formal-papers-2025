module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez, "A
   Frattini theory for evolution algebras", arXiv:2507.01935, https://arxiv.org/abs/2507.01935v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01935.Prelims

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Family `𝒯_K` of Solvable Non-Nilpotent Evolution Algebras

Formalization of Section 2.1 (family `𝒯_K` and `[CGOT_13]` Proposition 2.5 & Remark 2.6) of
Manuel Ladra and Andrés Pérez-Rodríguez, *A Frattini theory for evolution algebras*,
`arXiv:2507.01935v1`. See `Papers.arxiv_2507_01935.FamilyTProps` for parameter normalization,
splitting, and 1-dimensional abelian ideals (`prop:T_parameters`, `rem:split`, `prop:ab_ideals`).

## Main declarations

- **Structure matrices `tkMatrix` and `tk2Matrix`**: canonical `E_k(λ)` and `E_2(λ)` matrices.
- **`IsFamilyT`**: solvable non-nilpotent evolution algebras with 1-dimensional derived subalgebra.
- **`cgot_prop2_5_classification`**: internal proof of `[CGOT_13]` Proposition 2.5 & Remark 2.6
  over an arbitrary field `K`.

## Source correspondence

- `frattini_evolution.tex` (, `arXiv:2507.01935v1`):
  - Notation L225–227: `IsFamilyT`.
  - L229 (`[CGOT_13, Prop. 2.5 & Rem. 2.6]`): `tkMatrix`, `cgot_prop2_5_classification`.
  - , , : in `FamilyTProps`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2507_01935

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. Structure matrices `tkMatrix` (`E_k(λ)`) and family `𝒯_K` -/

section FamilyTDefs

/-- Structure matrix of the evolution algebra `E_k(λ_0, ..., λ_{n-1})`: row `i` is
`λ_i * (e_0 + ... + e_{k-1})` (0-indexed: `j.val < k`). -/
def tkMatrix {n : ℕ} (k : ℕ) {K : Type*} [Zero K] (lam : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ if j.val < k then lam i else 0

/-- Unfolding characterization of `tkMatrix`. -/
theorem tkMatrix_def {n : ℕ} (k : ℕ) {K : Type*} [Zero K] (lam : Fin n → K) :
    tkMatrix k lam = Matrix.of fun i j ↦ if j.val < k then lam i else 0 := by
  rfl

@[simp, grind =] theorem tkMatrix_apply {n : ℕ} (k : ℕ) {K : Type*} [Zero K] (lam : Fin n → K)
    (i j : Fin n) : tkMatrix k lam i j = if j.val < k then lam i else 0 := by
  simp [tkMatrix]

/-- Structure matrix of the 2-dimensional family member `E_2(1, -1)` (with `n = 2`). -/
def tk2Matrix (K : Type*) [Ring K] : Matrix (Fin 2) (Fin 2) K :=
  tkMatrix 2 (![1, -1] : Fin 2 → K)

/-- Unfolding characterization of `tk2Matrix`. -/
theorem tk2Matrix_def (K : Type*) [Ring K] :
    tk2Matrix K = tkMatrix 2 (![1, -1] : Fin 2 → K) := by
  simp [tk2Matrix]

@[simp, grind =] theorem tk2Matrix_apply (K : Type*) [Ring K] (i j : Fin 2) :
    tk2Matrix K i j = ![1, -1] i := by
  simp [tk2Matrix, j.isLt]

/-- `tk2Matrix K` coincides with `NonAssocAlgebra.alternatingPairMatrix K`. -/
theorem tk2Matrix_eq_alternatingPairMatrix (K : Type*) [Ring K] :
    tk2Matrix K = alternatingPairMatrix K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [alternatingPairMatrix_apply]

variable (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- Family `𝒯_K`: solvable, non-nilpotent evolution `K`-algebras whose derived subalgebra `A²` is
1-dimensional. -/
def IsFamilyT : Prop :=
  IsEvolutionAlgebra K A ∧ NonAssocAlgebra.IsSolvable K A ∧
    ¬ NonAssocAlgebra.IsNilpotent K A ∧ Module.finrank K (squareSubmodule K A) = 1

/-- Unfolding characterization of `IsFamilyT`. -/
theorem isFamilyT_def :
    IsFamilyT K A =
      (IsEvolutionAlgebra K A ∧ NonAssocAlgebra.IsSolvable K A ∧
        ¬ NonAssocAlgebra.IsNilpotent K A ∧ Module.finrank K (squareSubmodule K A) = 1) := by
  simp [IsFamilyT]

@[simp, grind =] theorem isFamilyT_iff :
    IsFamilyT K A ↔
      IsEvolutionAlgebra K A ∧ NonAssocAlgebra.IsSolvable K A ∧
        ¬ NonAssocAlgebra.IsNilpotent K A ∧ Module.finrank K (squareSubmodule K A) = 1 :=
  Iff.rfl

variable {K A}

/-- Every finite-dimensional algebra in `𝒯_K` has `dim(A²) = 1`, hence is supersolvable. -/
theorem IsFamilyT.isSupersolvable [FiniteDimensional K A] (h : IsFamilyT K A) :
    IsSupersolvable K A :=
  isSupersolvable_of_finrank_squareSubmodule_le_one (by rw [h.2.2.2])

/-- `IsFamilyT` is invariant under `NonUnitalAlgEquiv`. -/
theorem isFamilyT_congr {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) : IsFamilyT K A ↔ IsFamilyT K B := by
  let eL : A ≃ₗ[K] B := toLinearEquiv e
  have hsq : squareSubmodule K B = (squareSubmodule K A).map eL.toLinearMap :=
    (squareSubmodule_map e).symm
  have hdim : Module.finrank K (squareSubmodule K B) = Module.finrank K (squareSubmodule K A) := by
    rw [hsq]
    exact LinearEquiv.finrank_map_eq eL (squareSubmodule K A)
  rw [isFamilyT_iff, isFamilyT_iff, isEvolutionAlgebra_congr e, isSolvable_congr e,
    isNilpotent_congr e, hdim]

end FamilyTDefs

/-! ### 2. Properties of `OfMatrix (tkMatrix k lam)` -/

section TkMatrixProperties

variable {K : Type*} [Field K]

private lemma card_filter_lt_eq (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ j.val < k)).card = k := by
  have hImg : Finset.univ.image (Fin.castLE hk) =
      Finset.univ.filter (fun j : Fin n ↦ j.val < k) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩; exact i.isLt
    · intro hj; exact ⟨⟨j.val, hj⟩, by ext; rfl⟩
  rw [← hImg, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]

lemma stdBasis_mul_self_tkMatrix {n : ℕ} (k : ℕ) (lam : Fin n → K) (i : Fin n) :
    let b := stdBasis (ι := Fin n) (R := K) (tkMatrix k lam)
    b i * b i = lam i • ∑ j : Fin n, (if j.val < k then b j else 0) := by
  intro b
  funext j₀
  rw [stdBasis_mul_self, ofMatrix_smul_apply, ofMatrix_sum_apply, tkMatrix_apply]
  have hterm : ∀ j : Fin n, (if j.val < k then b j else 0) j₀ =
      if j.val < k then (if j₀ = j then 1 else 0) else 0 := fun j ↦ by
    by_cases hj : j.val < k
    · simp only [hj, ↓reduceIte, b, stdBasis_apply]
    · simp only [hj, ↓reduceIte, ofMatrix_zero_apply]
  simp_rw [hterm]
  by_cases h : j₀.val < k
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single j₀]
    · simp [h]
    · intro j _ hj; by_cases hj' : j.val < k <;> simp [hj', hj.symm]
    · intro hj; exact absurd (Finset.mem_univ j₀) hj
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_zero, mul_zero]
    intro j _
    by_cases hj : j.val < k
    · have hne : j₀ ≠ j := fun heq ↦ h (heq ▸ hj)
      simp [hj, hne]
    · simp [hj]

private lemma sum_tk_mul_self {n : ℕ} (k : ℕ) (hk : k ≤ n) (lam : Fin n → K)
    (hsum : ∑ j : Fin k, lam (Fin.castLE hk j) = 0) :
    let A := OfMatrix (tkMatrix k lam)
    let b := stdBasis (ι := Fin n) (R := K) (tkMatrix k lam)
    let u : A := ∑ j : Fin n, if j.val < k then b j else 0
    ∀ i : Fin n, (b i * b i = lam i • u) ∧
      (b i * u = if i.val < k then lam i • u else 0) ∧ (u * u = 0) := by
  intro A b u i
  have hb := isNaturalBasis_stdBasis (ι := Fin n) (R := K) (tkMatrix k lam)
  have hbi : b i * b i = lam i • u := stdBasis_mul_self_tkMatrix k lam i
  have hbu : ∀ r : Fin n, b r * u = if r.val < k then lam r • u else 0 := by
    intro r
    dsimp only [u]
    rw [Finset.mul_sum, Finset.sum_eq_single r]
    · split_ifs with hr
      · exact stdBasis_mul_self_tkMatrix k lam r
      · exact mul_zero _
    · intro j _ hjr
      split_ifs with hj
      · exact hb r j hjr.symm
      · exact mul_zero _
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have huu : u * u = 0 := by
    calc u * u = (∑ j : Fin n, if j.val < k then b j else 0) * u := rfl
      _ = ∑ j : Fin n, (if j.val < k then b j else 0) * u := Finset.sum_mul _ _ _
      _ = ∑ j : Fin n, if j.val < k then lam j • u else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hj
          · simpa [hj] using hbu j
          · exact zero_mul u
      _ = (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), lam j) • u := by
          rw [← Finset.sum_filter, Finset.sum_smul]
      _ = (∑ j : Fin k, lam (Fin.castLE hk j)) • u := by
          have hImg : Finset.univ.image (Fin.castLE hk) =
              Finset.univ.filter (fun j : Fin n ↦ j.val < k) := by
            ext j
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
            exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.isLt, fun hj ↦ ⟨⟨j.val, hj⟩, by ext; rfl⟩⟩
          rw [← hImg, Finset.sum_image (fun a _ b' _ hab ↦ Fin.castLE_injective hk hab)]
      _ = 0 := by rw [hsum, zero_smul]
  exact ⟨hbi, hbu i, huu⟩

private lemma ofMatrix_tkMatrix_squareSubmodule {n : ℕ} (k : ℕ) (_hk : k ≤ n) (lam : Fin n → K)
    (hnonzero : ∃ i : Fin n, lam i ≠ 0) :
    squareSubmodule K (OfMatrix (tkMatrix k lam)) =
      Submodule.span K {(∑ j : Fin n, if j.val < k then
        stdBasis (ι := Fin n) (R := K) (tkMatrix k lam) j else 0)} := by
  let b := stdBasis (ι := Fin n) (R := K) (tkMatrix k lam)
  let u := ∑ j : Fin n, if j.val < k then b j else 0
  rw [squareSubmodule_eq_span_mul_self (R := K) b (isNaturalBasis_stdBasis _)]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change b i * b i ∈ Submodule.span K ({u} : Set _)
    rw [stdBasis_mul_self_tkMatrix k lam i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    rcases hnonzero with ⟨i₀, hi₀⟩
    have hi₀_mem : b i₀ * b i₀ ∈ Submodule.span K (Set.range fun i ↦ b i * b i) :=
      Submodule.subset_span ⟨i₀, rfl⟩
    rw [stdBasis_mul_self_tkMatrix k lam i₀] at hi₀_mem
    have hinv := Submodule.smul_mem _ (lam i₀)⁻¹ hi₀_mem
    simpa [u, inv_smul_smul₀ hi₀] using hinv

private lemma ofMatrix_tkMatrix_derived_bot {n : ℕ} (k : ℕ) (hk : k ≤ n) (lam : Fin n → K)
    (hsum : ∑ j : Fin k, lam (Fin.castLE hk j) = 0) :
    derivedSeries K (OfMatrix (tkMatrix k lam)) 2 = ⊥ := by
  let b := stdBasis (ι := Fin n) (R := K) (tkMatrix k lam)
  let u := ∑ j : Fin n, if j.val < k then b j else 0
  have h1 : derivedSeries K (OfMatrix (tkMatrix k lam)) 1 = squareSubmodule K _ :=
    derivedSeries_one K _
  have hsq_le : squareSubmodule K (OfMatrix (tkMatrix k lam)) ≤ Submodule.span K ({u} : Set _) := by
    rw [squareSubmodule_eq_span_mul_self (R := K) b (isNaturalBasis_stdBasis _), Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change b i * b i ∈ Submodule.span K ({u} : Set _)
    rw [stdBasis_mul_self_tkMatrix k lam i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  rw [show (2 : ℕ) = 1 + 1 by rfl, derivedSeries_succ, h1, eq_bot_iff, mulSubmodule_le_iff]
  intro x hx y hy
  have hx' : x ∈ Submodule.span K ({u} : Set _) := hsq_le hx
  have hy' : y ∈ Submodule.span K ({u} : Set _) := hsq_le hy
  rcases Submodule.mem_span_singleton.mp hx' with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy' with ⟨c, rfl⟩
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, u, smul_zero, zero_mul,
      Submodule.zero_mem]
  · rw [smul_mul_smul_comm, (sum_tk_mul_self k hk lam hsum ⟨0, by omega⟩).2.2, smul_zero]
    exact Submodule.zero_mem _

private lemma tk_u_ne_zero {n : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) (lam : Fin n → K) :
    (∑ j : Fin n, if j.val < k then stdBasis (ι := Fin n) (R := K) (tkMatrix k lam) j else 0) ≠
      0 := by
  let b := stdBasis (ι := Fin n) (R := K) (tkMatrix k lam)
  intro hu
  have h0 : (∑ j : Fin n, if j.val < k then b j else 0) ⟨0, by omega⟩ = 0 := by rw [hu]; rfl
  rw [ofMatrix_sum_apply, Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)] at h0
  · have hk0 : (0 : ℕ) < k := by omega
    simp only [hk0, ↓reduceIte, b, stdBasis_apply] at h0
    exact one_ne_zero h0
  · intro r _ hr
    by_cases hrk : r.val < k
    · simp only [hrk, ↓reduceIte, b, stdBasis_apply, hr.symm]
    · simp only [hrk, ↓reduceIte, ofMatrix_zero_apply]
  · intro hr; exact absurd (Finset.mem_univ _) hr

/-- If `1 ≤ k ≤ n`, `∑_{j<k} λ_j = 0`, and `∃ j < k, λ_j ≠ 0`, then `OfMatrix (tkMatrix k lam)`
belongs to `𝒯_K`. -/
theorem isFamilyT_ofMatrix_tkMatrix {n : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) (lam : Fin n → K)
    (hsum : ∑ j : Fin k, lam (Fin.castLE hk j) = 0)
    (hpos_head : ∃ j : Fin k, lam (Fin.castLE hk j) ≠ 0) :
    IsFamilyT K (OfMatrix (tkMatrix k lam)) := by
  let A := OfMatrix (tkMatrix k lam)
  let b := stdBasis (ι := Fin n) (R := K) (tkMatrix k lam)
  let u : A := ∑ j : Fin n, if j.val < k then b j else 0
  rcases hpos_head with ⟨j₀, hj₀⟩
  have hnonzero : ∃ i : Fin n, lam i ≠ 0 := ⟨Fin.castLE hk j₀, hj₀⟩
  have hu0 : u ≠ 0 := tk_u_ne_zero k hk1 hk lam
  have hev : IsEvolutionAlgebra K A := isEvolutionAlgebra_ofMatrix _
  have hsolv : NonAssocAlgebra.IsSolvable K A :=
    ⟨2, ofMatrix_tkMatrix_derived_bot k hk lam hsum⟩
  have hnot_nilp : ¬ NonAssocAlgebra.IsNilpotent K A := by
    intro hnilp
    rcases hnilp.isRightNilpotent with ⟨m, hm1, hm⟩
    have hu_in_rp : ∀ r ≥ 1, u ∈ rightPower K A r := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
        rcases r with _ | r
        · rw [rightPower_one]
          exact Submodule.mem_top
        · rw [rightPower_succ K A (by omega)]
          have hmem_l : u ∈ rightPower K A (r + 1) := ih (by omega)
          have hmul : u * b (Fin.castLE hk j₀) = lam (Fin.castLE hk j₀) • u := by
            rw [(isNaturalBasis_stdBasis _).comm]
            have hres := (sum_tk_mul_self k hk lam hsum (Fin.castLE hk j₀)).2.1
            simpa [j₀.isLt] using hres
          have hmem : lam (Fin.castLE hk j₀) • u ∈
              mulSubmodule K (rightPower K A (r + 1)) ⊤ :=
            hmul ▸ mul_mem_mulSubmodule hmem_l Submodule.mem_top
          simpa [inv_smul_smul₀ hj₀] using Submodule.smul_mem _ (lam (Fin.castLE hk j₀))⁻¹ hmem
    have hbot := hu_in_rp m hm1
    rw [hm, Submodule.mem_bot] at hbot
    exact hu0 hbot
  have hdim1 : Module.finrank K (squareSubmodule K A) = 1 := by
    rw [ofMatrix_tkMatrix_squareSubmodule k hk lam hnonzero]
    exact finrank_span_singleton hu0
  exact ⟨hev, hsolv, hnot_nilp, hdim1⟩

/-- `E_2(1, -1)` (`tk2Matrix K`) belongs to `𝒯_K`. -/
theorem isFamilyT_ofMatrix_tk2Matrix : IsFamilyT K (OfMatrix (tk2Matrix K)) := by
  rw [tk2Matrix_def]
  refine isFamilyT_ofMatrix_tkMatrix 2 (by omega) le_rfl ![1, -1] ?_ ⟨0, one_ne_zero⟩
  simp [Fin.sum_univ_two]

end TkMatrixProperties

/-! ### 3. `[CGOT_13]` Proposition 2.5, `prop:T_parameters`, `rem:split`, `prop:ab_ideals` -/

section ClassificationAndSplit

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private lemma nonempty_mul_self_of_dim_one [FiniteDimensional K A]
    (h : IsFamilyT K A) {ι : Type*} (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    ∃ (u : A) (lam : ι → K), u ≠ 0 ∧ u * u = 0 ∧ (∀ i : ι, b i * b i = lam i • u) ∧
      (∃ i₀ ∈ support b u, lam i₀ ≠ 0) ∧
      (∑ i ∈ support b u, (b.repr u i * b.repr u i) * lam i = 0) := by
  have hsq1 : Module.finrank K (squareSubmodule K A) = 1 := h.2.2.2
  have hne : squareSubmodule K A ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hsq1; omega
  obtain ⟨u, hu_mem, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hsp : Submodule.span K ({u} : Set A) = squareSubmodule K A :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
      (by rw [hsq1, finrank_span_singleton hu0])
  have hbi_mem : ∀ i : ι, ∃ c : K, b i * b i = c • u := fun i ↦ by
    have hmem : b i * b i ∈ Submodule.span K ({u} : Set A) :=
      hsp ▸ mul_mem_squareSubmodule (b i) (b i)
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  choose lam hlam using hbi_mem
  have huu : u * u = 0 := by
    have h2 : derivedSeries K A 2 = ⊥ := by
      rcases h.2.1 with ⟨m, hm⟩
      by_contra h2ne
      have hm1 : 1 ≤ m := by
        by_cases hm0 : m = 0
        · subst hm0
          rw [derivedSeries_zero] at hm
          exact absurd ((Submodule.mem_bot K).mp (hm ▸ Submodule.mem_top)) hu0
        · omega
      have hds_ge1 : ∀ k ≥ 1, derivedSeries K A k = squareSubmodule K A := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          rcases k with _ | k
          · exact derivedSeries_one K A
          · have hk1 : 1 ≤ k + 1 := by omega
            have hih := ih hk1
            have hnotbot : derivedSeries K A (k + 2) ≠ ⊥ := by
              rw [show k + 2 = (k + 1) + 1 by rfl, derivedSeries_succ]
              intro hbot2
              have h2bot : derivedSeries K A 2 = ⊥ := by
                rw [show (2 : ℕ) = 1 + 1 by rfl, derivedSeries_succ, derivedSeries_one, ← hih]
                exact hbot2
              exact h2ne h2bot
            have hle_sq : derivedSeries K A (k + 2) ≤ squareSubmodule K A := by
              rw [show k + 2 = (k + 1) + 1 by rfl, derivedSeries_succ, hih, squareSubmodule_def]
              exact mulSubmodule_mono le_top le_top
            have hfin_pos : 1 ≤ Module.finrank K (derivedSeries K A (k + 2)) :=
              Submodule.one_le_finrank_iff.mpr hnotbot
            have hfin_le := Submodule.finrank_mono hle_sq
            rw [hsq1] at hfin_le
            have hfin_eq : Module.finrank K (derivedSeries K A (k + 2)) =
                Module.finrank K (squareSubmodule K A) := by
              rw [hsq1]; omega
            exact Submodule.eq_of_le_of_finrank_eq hle_sq hfin_eq
      have hbot := hds_ge1 m hm1
      rw [hm] at hbot
      exact hne hbot.symm
    have hmem : u * u ∈ derivedSeries K A 2 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, derivedSeries_succ, derivedSeries_one]
      exact mul_mem_mulSubmodule hu_mem hu_mem
    rw [h2, Submodule.mem_bot] at hmem
    exact hmem
  have hcoeff_sq : ∑ i ∈ support b u, (b.repr u i * b.repr u i) * lam i = 0 := by
    have hu_sq : u * u = (∑ i ∈ support b u, (b.repr u i * b.repr u i) * lam i) • u := by
      calc u * u
          = ∑ i ∈ support b u, (b.repr u i * b.repr u i) • (b i * b i) := by
              rw [hb.mul_eq_sum_support u u]
        _ = ∑ i ∈ support b u, (b.repr u i * b.repr u i) • (lam i • u) := by
              refine Finset.sum_congr rfl fun i _ ↦ by rw [hlam i]
        _ = (∑ i ∈ support b u, (b.repr u i * b.repr u i) * lam i) • u := by
              simp_rw [smul_smul, Finset.sum_smul]
    rw [huu] at hu_sq
    by_contra hne0
    exact hu0 (by simpa [inv_smul_smul₀ hne0] using congrArg (fun x : A ↦ (∑ i ∈ support b u,
      (b.repr u i * b.repr u i) * lam i)⁻¹ • x) hu_sq.symm)
  have hi₀_ex : ∃ i₀ ∈ support b u, lam i₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hu_ann : u ∈ annihilator K A :=
      (mem_annihilator_iff_support_subset K A b hb).mpr fun i hi ↦ by
        rw [hlam i, hnone i hi, zero_smul]
    have hlow3 : lowerPower K A 3 = ⊥ := by
      rw [lowerPower_eq_iSup K A (by omega), eq_bot_iff]
      refine iSup₂_le fun i hi ↦ ?_
      simp only [Finset.mem_Ico] at hi
      rcases hi with ⟨hi1, hi3⟩
      have hi_cases : i = 1 ∨ i = 2 := by omega
      rcases hi_cases with rfl | rfl
      · rw [show 3 - 1 = 2 by rfl, lowerPower_two, lowerPower_one, mulSubmodule_le_iff]
        intro y _ x hx
        have hx' : x ∈ Submodule.span K ({u} : Set A) := hsp ▸ hx
        rcases Submodule.mem_span_singleton.mp hx' with ⟨a, rfl⟩
        rw [mul_smul_comm, (mem_annihilator_iff.mp hu_ann y).2, smul_zero, Submodule.mem_bot]
      · rw [show 3 - 2 = 1 by rfl, lowerPower_two, lowerPower_one, mulSubmodule_le_iff]
        intro x hx y _
        have hx' : x ∈ Submodule.span K ({u} : Set A) := hsp ▸ hx
        rcases Submodule.mem_span_singleton.mp hx' with ⟨a, rfl⟩
        rw [smul_mul_assoc, (mem_annihilator_iff.mp hu_ann y).1, smul_zero, Submodule.mem_bot]
    exact h.2.2.1 ⟨3, by omega, hlow3⟩
  exact ⟨u, lam, hu0, huu, hlam, hi₀_ex, hcoeff_sq⟩

/-- **Internal proof of `[CGOT_13]` Proposition 2.5 & Remark 2.6** (valid over an arbitrary field
`K`): every finite-dimensional algebra `A ∈ 𝒯_K` is isomorphic to `E_k(λ_0, ..., λ_{n-1})` with
`2 ≤ k ≤ n`, `∑_{j<k} λ_j = 0`, and some `λ_j ≠ 0` (`j < k`). -/
theorem cgot_prop2_5_classification [FiniteDimensional K A] (h : IsFamilyT K A) :
    ∃ (n k : ℕ) (_hk2 : 2 ≤ k) (hk : k ≤ n) (lam : Fin n → K),
      (∑ j : Fin k, lam (Fin.castLE hk j) = 0) ∧
      (∃ j : Fin k, lam (Fin.castLE hk j) ≠ 0) ∧
      Nonempty (A ≃ₙₐ[K] OfMatrix (tkMatrix k lam)) := by
  classical
  obtain ⟨ι, b₀, hb₀⟩ := h.1
  let : Finite ι := Module.Finite.finite_basis b₀
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨u, lam₀, hu0, _, hlam₀, ⟨i₀, hi₀_supp, hi₀_lam⟩, hsum_sq⟩ :=
    nonempty_mul_self_of_dim_one h b₀ hb₀
  let n : ℕ := Fintype.card ι
  let k : ℕ := (support b₀ u).card
  have hk_le : k ≤ n := Finset.card_le_univ _
  have hcard_sdiff : (Finset.univ \ support b₀ u : Finset ι).card = n - k := by
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (support b₀ u))
    change (Finset.univ \ support b₀ u : Finset ι).card + k = n at hcard
    omega
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have hk_le1 : k ≤ 1 := by omega
    have hsub : (support b₀ u : Set ι).Subsingleton := Finset.card_le_one.mp hk_le1
    have heq_sing : support b₀ u = {i₀} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hi₀_supp, fun j hj ↦ hsub hj hi₀_supp⟩
    rw [heq_sing, Finset.sum_singleton] at hsum_sq
    have hmu0 : b₀.repr u i₀ ≠ 0 := mem_support_iff.mp hi₀_supp
    exact mul_ne_zero (mul_ne_zero hmu0 hmu0) hi₀_lam hsum_sq
  let eS : Fin k ≃ support b₀ u := (Finset.equivFin (support b₀ u)).symm
  let eSc : Fin (n - k) ≃ (Finset.univ \ support b₀ u : Finset ι) :=
    (Fin.castOrderIso hcard_sdiff).symm.toEquiv.trans
      (Finset.equivFin (Finset.univ \ support b₀ u)).symm
  let σ : Fin n ≃ ι :=
    { toFun := fun i ↦
        if hi : i.val < k then (eS ⟨i.val, hi⟩).1
        else (eSc ⟨i.val - k, by omega⟩).1
      invFun := fun x ↦
        if hx : x ∈ support b₀ u then
          Fin.castLE hk_le (eS.symm ⟨x, hx⟩)
        else
          ⟨k + (eSc.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).val, by omega⟩
      left_inv := fun i ↦ by
        by_cases hi : i.val < k
        · simp only [hi, ↓reduceDIte]
          have hmem : (eS ⟨i.val, hi⟩).1 ∈ support b₀ u := (eS ⟨i.val, hi⟩).2
          simp only [hmem, ↓reduceDIte]
          ext
          simp [eS.symm_apply_apply]
        · simp only [hi, ↓reduceDIte]
          have hnot : (eSc ⟨i.val - k, by omega⟩).1 ∉ support b₀ u :=
            (Finset.mem_sdiff.mp (eSc ⟨i.val - k, by omega⟩).2).2
          simp only [hnot, ↓reduceDIte]
          ext
          simp [eSc.symm_apply_apply]
          omega
      right_inv := fun x ↦ by
        by_cases hx : x ∈ support b₀ u
        · simp only [hx, ↓reduceDIte]
          have hlt : (Fin.castLE hk_le (eS.symm ⟨x, hx⟩)).val < k := (eS.symm ⟨x, hx⟩).isLt
          simp only [hlt, ↓reduceDIte]
          simp
        · simp only [hx, ↓reduceDIte]
          have hnot : ¬ (k + (eSc.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).val) <
              k := by omega
          simp only [hnot, ↓reduceDIte]
          have hsub : k + (eSc.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).val - k =
              (eSc.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).val := by omega
          simp only [hsub, Fin.eta]
          exact congrArg Subtype.val
            (eSc.apply_symm_apply ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩) }
  let scale : Fin n → K := fun i ↦
    if i.val < k then b₀.repr u (σ i) else 1
  have hscale : ∀ i : Fin n, scale i ≠ 0 := fun i ↦ by
    dsimp only [scale]
    split_ifs with hi
    · have hmem : σ i ∈ support b₀ u := by
        simp only [σ, Equiv.coe_fn_mk, hi, ↓reduceDIte]
        exact (eS ⟨i.val, hi⟩).2
      exact mem_support_iff.mp hmem
    · exact one_ne_zero
  let b : Module.Basis (Fin n) K A := (b₀.reindex σ.symm).unitsSMul fun i ↦
    Units.mk0 (scale i) (hscale i)
  have hb : IsNaturalBasis b := by
    intro i j hij
    simp only [b, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
      Units.smul_def, smul_mul_smul_comm]
    rw [hb₀ (σ i) (σ j) (fun heq ↦ hij (σ.injective heq)), smul_zero]
  have hu_sum : u = ∑ j : Fin n, if j.val < k then b j else 0 := by
    calc u = ∑ x ∈ support b₀ u, b₀.repr u x • b₀ x := (sum_support_smul_basis b₀ u).symm
      _ = ∑ j : Fin k, b₀.repr u (eS j).1 • b₀ (eS j).1 := by
          refine Finset.sum_nbij' (fun x ↦ if hx : x ∈ support b₀ u then eS.symm ⟨x, hx⟩ else
              ⟨0, by omega⟩) (fun j ↦ (eS j).1) (fun x hx ↦ Finset.mem_univ _)
              (fun j _ ↦ (eS j).2) (fun x hx ↦ by simp [hx]) (fun j _ ↦ by
                simp [(eS j).2]) (fun x hx ↦ by simp [hx])
      _ = ∑ j : Fin k, b (Fin.castLE hk_le j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : (Fin.castLE hk_le j).val < k := j.isLt
          have hσ : σ (Fin.castLE hk_le j) = (eS j).1 := by
            simp only [σ, Equiv.coe_fn_mk, hj, ↓reduceDIte]; rfl
          simp only [b, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
            Units.smul_def, Units.val_mk0, scale, hj, ↓reduceIte, hσ]
      _ = ∑ j : Fin n, if j.val < k then b j else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_nbij' (fun j : Fin k ↦ Fin.castLE hk_le j)
            (fun j : Fin n ↦ if hj : j.val < k then ⟨j.val, hj⟩ else ⟨0, by omega⟩)
            (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun j _ ↦ by ext; simp)
            (fun j hj ↦ by
              have hlt : j.val < k := (Finset.mem_filter.mp hj).2
              ext; simp [hlt])
            (fun _ _ ↦ rfl)
  let lam : Fin n → K := fun i ↦ scale i * scale i * lam₀ (σ i)
  have hM : structureMatrix b = tkMatrix k lam := by
    ext i j
    rw [structureMatrix_apply]
    have hbi_sq : b i * b i = lam i • u := by
      simp only [b, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
        Units.smul_def, Units.val_mk0, smul_mul_smul_comm, hlam₀, smul_smul, lam]
    rw [hbi_sq, hu_sum, map_smul, map_sum, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply']
    have hj_eval : ∀ r : Fin n, b.repr (if r.val < k then b r else 0) j =
        if r.val < k then if r = j then 1 else 0 else 0 := fun r ↦ by
      split_ifs with hr heq
      · simp [heq]
      · simp [Module.Basis.repr_self, heq]
      · simp
    simp_rw [hj_eval]
    rw [Finset.sum_eq_single j]
    · by_cases hj : j.val < k <;> simp [hj, tkMatrix_apply]
    · intro r _ hrj
      by_cases hr : r.val < k <;> simp [hr, hrj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hsum : ∑ j : Fin k, lam (Fin.castLE hk_le j) = 0 := by
    have hstep : ∑ j : Fin k, lam (Fin.castLE hk_le j) =
        ∑ i ∈ support b₀ u, (b₀.repr u i * b₀.repr u i) * lam₀ i := by
      refine Finset.sum_nbij' (fun j : Fin k ↦ (eS j).1)
        (fun x ↦ if hx : x ∈ support b₀ u then eS.symm ⟨x, hx⟩ else ⟨0, by omega⟩)
        (fun j _ ↦ (eS j).2) (fun x _ ↦ Finset.mem_univ _)
        (fun j _ ↦ by simp [(eS j).2]) (fun x hx ↦ by simp [hx]) fun j _ ↦ ?_
      have hj : (Fin.castLE hk_le j).val < k := j.isLt
      have hσ : σ (Fin.castLE hk_le j) = (eS j).1 := by
        simp only [σ, Equiv.coe_fn_mk, hj, ↓reduceDIte]; rfl
      simp only [lam, scale, hj, ↓reduceIte, hσ]
    rw [hstep, hsum_sq]
  have hpos : ∃ j : Fin k, lam (Fin.castLE hk_le j) ≠ 0 := by
    let j₀ := eS.symm ⟨i₀, hi₀_supp⟩
    refine ⟨j₀, ?_⟩
    have hj₀ : (Fin.castLE hk_le j₀).val < k := j₀.isLt
    have hσ : σ (Fin.castLE hk_le j₀) = i₀ := by
      simp only [σ, Equiv.coe_fn_mk, hj₀, ↓reduceDIte]
      exact congrArg Subtype.val (eS.apply_symm_apply ⟨i₀, hi₀_supp⟩)
    have hsc : scale (Fin.castLE hk_le j₀) ≠ 0 := hscale _
    simp only [lam]
    rw [hσ]
    exact mul_ne_zero (mul_ne_zero hsc hsc) hi₀_lam
  refine ⟨n, k, hk2, hk_le, lam, hsum, hpos, ⟨?_⟩⟩
  exact (equivOfMatrix b hb).trans
    ({ toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl,
       right_inv := fun _ ↦ rfl,
       map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl,
       map_mul' := fun x y ↦ by
         funext r
         change ∑ i, structureMatrix b i r * (x i * y i) = ∑ i, tkMatrix k lam i r * (x i * y i)
         rw [hM] } : OfMatrix (structureMatrix b) ≃ₙₐ[K] OfMatrix (tkMatrix k lam))

end ClassificationAndSplit

end Papers.arxiv_2507_01935

