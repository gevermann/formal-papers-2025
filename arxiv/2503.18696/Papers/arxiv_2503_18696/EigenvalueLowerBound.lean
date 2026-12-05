module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Quantum Advantage in
   Testing (Local) Convexity and Monotonicity of Function", arXiv:2503.18696,
   https://arxiv.org/abs/2503.18696. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.AmbainisAdversary
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2503_18696.BlockEncoding
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query Lower Bound Disproving Lemma 2 (`lemma: largestsmallest`, `main.tex:166-169`)

Lemma 2 (`lemma: largestsmallest`, `main.tex:166-169`) claims that given a block encoding of an
`n × n` positive-semidefinite Hermitian matrix `A` with an `O(1)` gap between its two largest
eigenvalues, the largest eigenvalue can be estimated up to additive accuracy `ε` in complexity
`O(T_A · ε⁻¹ · (log n + log ε⁻¹))`.

This module proves unconditionally under standard Lean axioms that Lemma 2 is **false** in the
black-box block-encoding model:

For every `N ≥ 1` (`n = N + 1 ≥ 2`), consider the family of `(N + 1) × (N + 1)` diagonal matrices
`A_x = diag(1/2, x_0, ..., x_{N-1})` for `x ∈ {0, 1}^N` of Hamming weight `0` or `1`:
* Every `A_x` is Hermitian, positive-semidefinite, and has `‖A_x‖ ≤ 1`.
* For `x = 0` (`fun _ ↦ false`): `λ_max(A_0) = 1/2`, second largest eigenvalue `0`,
  spectral gap `λ_0 - λ_1 = 1/2`.
* For `x = marked z`: `λ_max(A_x) = 1`, second largest eigenvalue `1/2`,
  spectral gap `λ_0 - λ_1 = 1/2`.
* Every `A_x` admits an exact Hermitian involutive 1-ancilla unitary block encoding `U_x`
  realizable by a **single** query to `Cslib.Quantum.phaseOracle x` sandwiched between
  `x`-independent unitaries.

Applying Ambainis's quantum adversary theorem
(`Cslib.Quantum.one_sub_two_mul_sqrt_mul_sqrt_le_two_mul_of_neighbors`) yields an unconditional
`Ω(√N)` query lower bound for any quantum algorithm estimating `λ_max(A_x)` to additive accuracy
`ε < 1/4` with error probability `δ < 1/2`, refuting the claimed `O(ε⁻¹ (log n + log ε⁻¹))`
complexity bound (`refute_lemma_largestsmallest`).

## Main definitions

* `Papers.«arxiv-2503.18696».searchDiagMatrix`: the hard PSD Hermitian family `A_x`.
* `Papers.«arxiv-2503.18696».searchBlockEncoding`: exact 1-ancilla Hermitian involutive block
  encoding `U_x` of `A_x`.
* `Papers.«arxiv-2503.18696».runBlockEncoding`: `T`-query quantum algorithm making oracle calls
  to a 1-ancilla block encoding `U` on `(N + 1)`-dimensional system plus arbitrary workspace `W`.

## Main results

* `searchDiagMatrix_gap_zero`, `searchDiagMatrix_gap_marked`: exact spectral gap `λ_0 - λ_1 = 1/2`
  on both `x = 0` and `x = marked z`, establishing non-vacuity of all standing hypotheses.
* `blockEncoding_query_lower_bound`: `(1 - 2√(δ(1 - δ))) √N ≤ 2 T` for any `T`-query algorithm
  distinguishing `λ_max = 1/2` from `λ_max = 1` with error `≤ δ < 1/2`.
* `refute_lemma_largestsmallest`: refutation of Lemma 2 (`main.tex:166-169`).
-/

public section

namespace Papers.arxiv_2503_18696

open Matrix Finset Complex
open scoped Real ComplexOrder

/-! ### The hard PSD Hermitian matrix family with constant spectral gap `1/2` -/

/-- Diagonal entries of the hard `(N + 1) × (N + 1)` matrix `A_x`: entry `0` is `1/2` and entry
`j.succ` is `1` if `x j = true`, else `0`. -/
noncomputable def searchDiagEntry {N : ℕ} (x : Fin N → Bool) (i : Fin (N + 1)) : ℝ :=
  Fin.cases (1 / 2) (fun j ↦ if x j then 1 else 0) i

/-- The `(N + 1) × (N + 1)` diagonal matrix `A_x = diag(1/2, x_0, ..., x_{N-1})`. -/
noncomputable def searchDiagMatrix {N : ℕ} (x : Fin N → Bool) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal fun i ↦ (searchDiagEntry x i : ℂ)

theorem searchDiagEntry_nonneg {N : ℕ} (x : Fin N → Bool) (i : Fin (N + 1)) :
    0 ≤ searchDiagEntry x i := by
  refine Fin.cases ?_ ?_ i
  · simp [searchDiagEntry]
  · intro j; simp only [searchDiagEntry, Fin.cases_succ]; split_ifs <;> norm_num

theorem searchDiagEntry_le_one {N : ℕ} (x : Fin N → Bool) (i : Fin (N + 1)) :
    searchDiagEntry x i ≤ 1 := by
  refine Fin.cases ?_ ?_ i
  · simp [searchDiagEntry]; norm_num
  · intro j; simp only [searchDiagEntry, Fin.cases_succ]; split_ifs <;> norm_num

theorem searchDiagMatrix_isHermitian {N : ℕ} (x : Fin N → Bool) :
    (searchDiagMatrix x).IsHermitian := by
  rw [searchDiagMatrix, Matrix.isHermitian_diagonal_iff]
  intro i
  exact Complex.conj_ofReal _

theorem searchDiagMatrix_posSemidef {N : ℕ} (x : Fin N → Bool) :
    (searchDiagMatrix x).PosSemidef := by
  rw [searchDiagMatrix, Matrix.posSemidef_diagonal_iff]
  intro i
  exact Complex.zero_le_real.mpr (searchDiagEntry_nonneg x i)

theorem matOpNorm_searchDiagMatrix_le_one {N : ℕ} (x : Fin N → Bool) :
    matOpNorm (searchDiagMatrix x) ≤ 1 := by
  rw [searchDiagMatrix, matOpNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Complex.norm_real, Real.norm_of_nonneg (searchDiagEntry_nonneg x i)]
  exact searchDiagEntry_le_one x i

private theorem finset_sum_singleton_multiset {α β : Type*} (s : Finset α) (f : α → β) :
    ∑ i ∈ s, ({f i} : Multiset β) = Multiset.map f s.val := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a t ha ih
  rw [Finset.sum_insert ha, ih]
  simp [Finset.insert_val_of_notMem ha]

private theorem multiset_eigenvalues₀_searchDiag {N : ℕ} (x : Fin N → Bool) :
    Multiset.map (searchDiagMatrix_isHermitian x).eigenvalues₀ Finset.univ.val =
      Multiset.map (searchDiagEntry x) Finset.univ.val := by
  have h1 := (searchDiagMatrix_isHermitian x).roots_charpoly_eq_eigenvalues₀
  have hchar : (searchDiagMatrix x).charpoly =
      ∏ i : Fin (N + 1), (Polynomial.X - Polynomial.C (searchDiagEntry x i : ℂ)) :=
    Matrix.charpoly_diagonal _
  have hroots : (searchDiagMatrix x).charpoly.roots =
      Multiset.map (fun i : Fin (N + 1) ↦ (searchDiagEntry x i : ℂ)) Finset.univ.val := by
    rw [hchar]
    have hprod :
        (∏ i : Fin (N + 1), (Polynomial.X - Polynomial.C (searchDiagEntry x i : ℂ))).roots =
        ∑ i : Fin (N + 1), (Polynomial.X - Polynomial.C (searchDiagEntry x i : ℂ)).roots :=
      Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _)
    rw [hprod]
    simp_rw [Polynomial.roots_X_sub_C]
    exact finset_sum_singleton_multiset Finset.univ (fun i ↦ (searchDiagEntry x i : ℂ))
  have heq : Multiset.map (RCLike.ofReal ∘ (searchDiagMatrix_isHermitian x).eigenvalues₀)
      Finset.univ.val =
      Multiset.map (fun i : Fin (N + 1) ↦ (searchDiagEntry x i : ℂ)) Finset.univ.val := by
    rw [← h1, hroots]
  have hre := congr_arg (Multiset.map Complex.re) heq
  simpa [Multiset.map_map, Function.comp_def] using hre

private theorem count_map_univ_eq_card_filter {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (b : β) :
    Multiset.count b (Multiset.map f Finset.univ.val) =
      (Finset.univ.filter fun a : α ↦ f a = b).card := by
  classical
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun a _ ↦ eq_comm

/-- Exact top two eigenvalues of `A_0 = diag(1/2, 0, ..., 0)` for `N ≥ 1`:
`λ_0 = 1/2`, `λ_1 = 0`, spectral gap `λ_0 - λ_1 = 1/2`. -/
theorem searchDiagMatrix_gap_zero {N : ℕ} (hN : 0 < N) :
    let hH := searchDiagMatrix_isHermitian (fun _ : Fin N ↦ false)
    let i0 : Fin (Fintype.card (Fin (N + 1))) := ⟨0, by simp⟩
    let i1 : Fin (Fintype.card (Fin (N + 1))) := ⟨1, by simp; omega⟩
    hH.eigenvalues₀ i0 = 1 / 2 ∧
    hH.eigenvalues₀ i1 = 0 ∧
    hH.eigenvalues₀ i0 - hH.eigenvalues₀ i1 = 1 / 2 := by
  intro hH i0 i1
  have hms := multiset_eigenvalues₀_searchDiag (fun _ : Fin N ↦ false)
  have hmem : ∀ k, hH.eigenvalues₀ k = 1 / 2 ∨ hH.eigenvalues₀ k = 0 := by
    intro k
    have hk : hH.eigenvalues₀ k ∈ Multiset.map hH.eigenvalues₀ Finset.univ.val :=
      Multiset.mem_map_of_mem _ (Finset.mem_univ k)
    rw [hms, Multiset.mem_map] at hk
    rcases hk with ⟨i, _, hi⟩
    rw [← hi]
    refine Fin.cases (Or.inl rfl) (fun j ↦ Or.inr (by simp [searchDiagEntry])) i
  have hcnt : Multiset.count (1 / 2 : ℝ) (Multiset.map hH.eigenvalues₀ Finset.univ.val) = 1 := by
    rw [hms, count_map_univ_eq_card_filter]
    have hfilt : (Finset.univ.filter fun i : Fin (N + 1) ↦
        searchDiagEntry (fun _ : Fin N ↦ false) i = 1 / 2) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Fin.cases ?_ ?_ i
      · simp [searchDiagEntry]
      · intro j; simp [searchDiagEntry]
    rw [hfilt, Finset.card_singleton]
  have h0 : hH.eigenvalues₀ i0 = 1 / 2 := by
    rcases hmem i0 with h | h
    · exact h
    · exfalso
      have hex : (1 / 2 : ℝ) ∈ Multiset.map hH.eigenvalues₀ Finset.univ.val :=
        Multiset.count_pos.mp (by omega)
      rw [Multiset.mem_map] at hex
      rcases hex with ⟨k, _, hk⟩
      have hle : hH.eigenvalues₀ k ≤ hH.eigenvalues₀ i0 :=
        hH.eigenvalues₀_antitone (Nat.zero_le k.val)
      linarith
  have h1 : hH.eigenvalues₀ i1 = 0 := by
    rcases hmem i1 with h | h
    · exfalso
      have hne : i0 ≠ i1 := by
        intro heq
        have hv := congr_arg Fin.val heq
        simp [i0, i1] at hv
      have hsub : ({i0, i1} : Finset _) ⊆
          Finset.univ.filter (fun k ↦ hH.eigenvalues₀ k = 1 / 2) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hk with rfl | rfl <;> assumption
      have hcard2 : 2 ≤ (Finset.univ.filter fun k ↦ hH.eigenvalues₀ k = 1 / 2).card := by
        calc
          2 = ({i0, i1} : Finset _).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hcnt' := count_map_univ_eq_card_filter hH.eigenvalues₀ (1 / 2 : ℝ)
      omega
    · exact h
  exact ⟨h0, h1, by linarith⟩

/-- Exact top two eigenvalues of `A_{marked z} = diag(1/2, e_z)` for `N ≥ 1`:
`λ_0 = 1`, `λ_1 = 1/2`, spectral gap `λ_0 - λ_1 = 1/2`. -/
theorem searchDiagMatrix_gap_marked {N : ℕ} (hN : 0 < N) (z : Fin N) :
    let hH := searchDiagMatrix_isHermitian (Cslib.Quantum.marked z)
    let i0 : Fin (Fintype.card (Fin (N + 1))) := ⟨0, by simp⟩
    let i1 : Fin (Fintype.card (Fin (N + 1))) := ⟨1, by simp; omega⟩
    hH.eigenvalues₀ i0 = 1 ∧
    hH.eigenvalues₀ i1 = 1 / 2 ∧
    hH.eigenvalues₀ i0 - hH.eigenvalues₀ i1 = 1 / 2 := by
  intro hH i0 i1
  have hms := multiset_eigenvalues₀_searchDiag (Cslib.Quantum.marked z)
  have hmem : ∀ k,
      hH.eigenvalues₀ k = 1 ∨ hH.eigenvalues₀ k = 1 / 2 ∨ hH.eigenvalues₀ k = 0 := by
    intro k
    have hk : hH.eigenvalues₀ k ∈ Multiset.map hH.eigenvalues₀ Finset.univ.val :=
      Multiset.mem_map_of_mem _ (Finset.mem_univ k)
    rw [hms, Multiset.mem_map] at hk
    rcases hk with ⟨i, _, hi⟩
    rw [← hi]
    refine Fin.cases (Or.inr (Or.inl rfl)) (fun j ↦ ?_) i
    simp only [searchDiagEntry, Fin.cases_succ, Cslib.Quantum.marked]
    by_cases hj : j = z
    · exact Or.inl (by simp [hj])
    · exact Or.inr (Or.inr (by simp [hj]))
  have hcnt1 : Multiset.count (1 : ℝ) (Multiset.map hH.eigenvalues₀ Finset.univ.val) = 1 := by
    rw [hms, count_map_univ_eq_card_filter]
    have hfilt : (Finset.univ.filter fun i : Fin (N + 1) ↦
        searchDiagEntry (Cslib.Quantum.marked z) i = 1) = {z.succ} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Fin.cases ?_ ?_ i
      · simp only [searchDiagEntry, Fin.cases_zero, (Fin.succ_ne_zero z).symm, iff_false]
        norm_num
      · intro j
        simp only [searchDiagEntry, Fin.cases_succ, Cslib.Quantum.marked, Fin.succ_inj]
        by_cases hj : j = z <;> simp [hj]
    rw [hfilt, Finset.card_singleton]
  have hcntHalf :
      Multiset.count (1 / 2 : ℝ) (Multiset.map hH.eigenvalues₀ Finset.univ.val) = 1 := by
    rw [hms, count_map_univ_eq_card_filter]
    have hfilt : (Finset.univ.filter fun i : Fin (N + 1) ↦
        searchDiagEntry (Cslib.Quantum.marked z) i = 1 / 2) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Fin.cases ?_ ?_ i
      · simp [searchDiagEntry]
      · intro j
        simp only [searchDiagEntry, Fin.cases_succ, Cslib.Quantum.marked, Fin.succ_ne_zero,
          iff_false]
        by_cases hj : j = z <;> simp [hj]
    rw [hfilt, Finset.card_singleton]
  have h0 : hH.eigenvalues₀ i0 = 1 := by
    have hex : (1 : ℝ) ∈ Multiset.map hH.eigenvalues₀ Finset.univ.val :=
      Multiset.count_pos.mp (by omega)
    rw [Multiset.mem_map] at hex
    rcases hex with ⟨k, _, hk⟩
    have hle : hH.eigenvalues₀ k ≤ hH.eigenvalues₀ i0 :=
      hH.eigenvalues₀_antitone (Nat.zero_le k.val)
    rcases hmem i0 with h | h | h <;> linarith
  have h1 : hH.eigenvalues₀ i1 = 1 / 2 := by
    have hne01 : i0 ≠ i1 := by
      intro heq; have hv := congr_arg Fin.val heq; simp [i0, i1] at hv
    have hnot1 : hH.eigenvalues₀ i1 ≠ 1 := by
      intro h
      have hsub : ({i0, i1} : Finset _) ⊆
          Finset.univ.filter (fun k ↦ hH.eigenvalues₀ k = 1) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hk with rfl | rfl <;> assumption
      have hcard2 : 2 ≤ (Finset.univ.filter fun k ↦ hH.eigenvalues₀ k = 1).card := by
        calc
          2 = ({i0, i1} : Finset _).card := (Finset.card_pair hne01).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hcnt' := count_map_univ_eq_card_filter hH.eigenvalues₀ (1 : ℝ)
      omega
    have hex : (1 / 2 : ℝ) ∈ Multiset.map hH.eigenvalues₀ Finset.univ.val :=
      Multiset.count_pos.mp (by omega)
    rw [Multiset.mem_map] at hex
    rcases hex with ⟨k, _, hk⟩
    have hk_ne0 : k ≠ i0 := by
      intro heq; subst heq; linarith
    have hle1 : i1 ≤ k := by
      change 1 ≤ k.val
      have : k.val ≠ 0 := fun hv ↦ hk_ne0 (Fin.ext hv)
      omega
    have hle : hH.eigenvalues₀ k ≤ hH.eigenvalues₀ i1 := hH.eigenvalues₀_antitone hle1
    rcases hmem i1 with h | h | h
    · exact absurd h hnot1
    · exact h
    · linarith
  exact ⟨h0, h1, by linarith⟩

/-! ### Exact 1-ancilla Hermitian involutive block encoding of `searchDiagMatrix x` -/

/-- Hermitian involutive `2 × 2` unitary `[[1/2, √3/2], [√3/2, -1/2]]` block-encoding `1/2`. -/
noncomputable def halfBlockUnitary : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.of fun b c ↦ match b, c with
    | false, false => ((1 / 2 : ℝ) : ℂ)
    | false, true  => ((Real.sqrt 3 / 2 : ℝ) : ℂ)
    | true,  false => ((Real.sqrt 3 / 2 : ℝ) : ℂ)
    | true,  true  => -((1 / 2 : ℝ) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff']
    ext b c
    have h3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    cases b <;> cases c <;>
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Fintype.sum_bool,
        Matrix.one_apply, Complex.star_def, map_neg, Complex.conj_ofReal]
    · push_cast; ring_nf; rw [show (Real.sqrt 3 : ℂ) ^ 2 = 3 by rw [sq, h3]]; norm_num
    · push_cast; ring
    · push_cast; ring
    · push_cast; ring_nf; rw [show (Real.sqrt 3 : ℂ) ^ 2 = 3 by rw [sq, h3]]; norm_num⟩

/-- Exact 1-ancilla Hermitian involutive block encoding `U_x` of `searchDiagMatrix x`:
on `i = 0` it applies `halfBlockUnitary`; on `i = j.succ` it applies `I` if `x j = true` and
`pauliX` if `x j = false`. -/
noncomputable def searchBlockEncoding {N : ℕ} (x : Fin N → Bool) :
    Matrix.unitaryGroup (Bool × Fin (N + 1)) ℂ :=
  let block (i : Fin (N + 1)) : Matrix.unitaryGroup Bool ℂ :=
    Fin.cases halfBlockUnitary
      (fun j ↦ if x j then 1 else ⟨Cslib.Quantum.pauliX, Cslib.Quantum.pauliX_mem_unitaryGroup⟩) i
  unitaryReindex (Equiv.prodComm Bool (Fin (N + 1))) (selectUnitary block)

theorem searchBlockEncoding_isExact {N : ℕ} (x : Fin N → Bool) :
    IsExactBlockEncoding false (searchBlockEncoding x) (searchDiagMatrix x) := by
  refine isExactBlockEncoding_of_entry_eq fun i j ↦ ?_
  simp only [searchBlockEncoding, unitaryReindex_apply, Equiv.prodComm_apply, selectUnitary_apply,
    searchDiagMatrix, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    refine Fin.cases ?_ ?_ i
    · simp [halfBlockUnitary, searchDiagEntry]
    · intro k
      simp only [Fin.cases_succ, searchDiagEntry]
      by_cases hxk : x k
      · simp [hxk]
      · simp [hxk, Cslib.Quantum.pauliX_apply]
  · simp [hij]

/-! ### Query model and Ambainis lower bound refuting Lemma 2 -/

/-- State space of a quantum algorithm querying a 1-ancilla block encoding on `Fin (N + 1)` with
arbitrary finite workspace `W`. -/
abbrev BlockEncodingState (N : ℕ) (W : Type*) :=
  EuclideanSpace ℂ (Bool × Fin (N + 1) × W)

/-- Action of a 1-ancilla unitary `U` on `(Bool × Fin (N + 1))` tensored with identity on `W`. -/
noncomputable def liftBlockUnitary {N : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (U : Matrix.unitaryGroup (Bool × Fin (N + 1)) ℂ) :
    BlockEncodingState N W →ₗᵢ[ℂ] BlockEncodingState N W :=
  let Ufull : Matrix.unitaryGroup (Bool × Fin (N + 1) × W) ℂ :=
    unitaryReindex (Equiv.prodAssoc Bool (Fin (N + 1)) W).symm
      (unitaryKronecker U (1 : Matrix.unitaryGroup W ℂ))
  (Cslib.Quantum.unitaryEquiv Ufull).toLinearIsometry

/-- Final state after `T` queries to block-encoding oracle `U`, interleaved with arbitrary
oracle-independent isometries `step 0, ..., step T`. -/
noncomputable def runBlockEncoding {N : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (step : ℕ → BlockEncodingState N W →ₗᵢ[ℂ] BlockEncodingState N W)
    (ψ₀ : BlockEncodingState N W)
    (U : Matrix.unitaryGroup (Bool × Fin (N + 1)) ℂ) : ℕ → BlockEncodingState N W
  | 0 => step 0 ψ₀
  | t + 1 => step (t + 1) (liftBlockUnitary U (runBlockEncoding step ψ₀ U t))

/-- Simulation of `searchBlockEncoding x` by `T` calls to `Cslib.Quantum.phaseOracle x` on
`Cslib.Quantum.State N (Bool × Bool × W)` (when `0 < N`). -/
private theorem exists_phaseOracle_simulation {N : ℕ} (hN : 0 < N)
    {W : Type*} [Fintype W] [DecidableEq W]
    (step : ℕ → BlockEncodingState N W →ₗᵢ[ℂ] BlockEncodingState N W)
    (ψ₀ : BlockEncodingState N W) (hψ₀ : ‖ψ₀‖ = 1)
    (S : Finset (Bool × Fin (N + 1) × W)) (T : ℕ) :
    ∃ (U_sim : ℕ → Cslib.Quantum.State N (Bool × Bool × W) →ₗᵢ[ℂ]
          Cslib.Quantum.State N (Bool × Bool × W))
      (φ₀ : Cslib.Quantum.State N (Bool × Bool × W))
      (S_sim : Finset (Fin N × Bool × (Bool × Bool × W))),
      ‖φ₀‖ = 1 ∧
      ∀ (x : Fin N → Bool),
        Cslib.Quantum.measureProb (runBlockEncoding step ψ₀ (searchBlockEncoding x) T) S =
          Cslib.Quantum.measureProb (Cslib.Quantum.run U_sim φ₀ x T) S_sim := by
  classical
  let j₀ : Fin N := ⟨0, hN⟩
  let W' := Bool × Bool × W
  let inj : Bool × Fin (N + 1) × W ↪ Fin N × Bool × W' :=
    ⟨fun p ↦ Fin.cases (j₀, false, (true, p.1, p.2.2))
      (fun j ↦ (j, p.1, (false, false, p.2.2))) p.2.1, by
      intro p q hpq
      rcases p with ⟨bp, ip, wp⟩
      rcases q with ⟨bq, iq, wq⟩
      dsimp only at hpq
      revert hpq
      refine Fin.cases ?_ ?_ ip <;> refine Fin.cases ?_ ?_ iq
      · intro hpq
        simp only [Fin.cases_zero, Prod.mk.injEq] at hpq
        rcases hpq with ⟨_, _, _, rfl, rfl⟩
        rfl
      · intro jq hpq
        simp only [Fin.cases_zero, Fin.cases_succ, Prod.mk.injEq] at hpq
        exact Bool.noConfusion (congr_arg Prod.fst hpq.2.2)
      · intro jp hpq
        simp only [Fin.cases_zero, Fin.cases_succ, Prod.mk.injEq] at hpq
        exact Bool.noConfusion (congr_arg Prod.fst hpq.2.2)
      · intro jp jq hpq
        simp only [Fin.cases_succ, Prod.mk.injEq] at hpq
        rcases hpq with ⟨rfl, rfl, _, _, rfl⟩
        rfl⟩
  -- Embed BlockEncodingState N W isometrically into State N W'
  let emb : BlockEncodingState N W →ₗᵢ[ℂ] Cslib.Quantum.State N W' :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun q ↦
        if h : ∃ p, inj p = q then ψ.ofLp h.choose else 0
      map_add' := fun ψ φ ↦ by
        ext q; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c ψ ↦ by
        ext q; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp
      norm_map' := fun ψ ↦ by
        have hsq : ‖WithLp.toLp 2 (fun q ↦ if h : ∃ p, inj p = q then ψ.ofLp h.choose else 0)‖ ^ 2 =
            ‖ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q ↦ ∃ p, inj p = q)]
          have hzero : ∑ q ∈ Finset.univ.filter (fun q ↦ ¬∃ p, inj p = q),
              ‖(if h : ∃ p, inj p = q then ψ.ofLp h.choose else 0)‖ ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun q hq ↦ ?_
            have hnq : ¬∃ p, inj p = q := (Finset.mem_filter.mp hq).2
            simp [hnq]
          rw [hzero, add_zero]
          refine Finset.sum_bij (fun q hq ↦ (Finset.mem_filter.mp hq).2.choose) ?_ ?_ ?_ ?_
          · intro q _; exact Finset.mem_univ _
          · intro q₁ hq₁ q₂ hq₂ heq
            have h1 := (Finset.mem_filter.mp hq₁).2.choose_spec
            have h2 := (Finset.mem_filter.mp hq₂).2.choose_spec
            rw [← h1, ← h2, heq]
          · intro p _
            refine ⟨inj p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, rfl⟩⟩, ?_⟩
            exact inj.injective (Exists.choose_spec (⟨p, rfl⟩ : ∃ p', inj p' = inj p))
          · intro q hq
            have hq' : ∃ p, inj p = q := (Finset.mem_filter.mp hq).2
            simp only [hq', ↓reduceDIte]
        change ‖WithLp.toLp 2 (fun q ↦ if h : ∃ p, inj p = q then ψ.ofLp h.choose else 0)‖ = ‖ψ‖
        nlinarith [norm_nonneg ψ,
          norm_nonneg (WithLp.toLp 2 (fun q ↦ if h : ∃ p, inj p = q then ψ.ofLp h.choose else 0))] }
  -- Extend any linear isometry on BlockEncodingState N W to State N W' (acting as id on complement)
  let extIso (V : BlockEncodingState N W →ₗᵢ[ℂ] BlockEncodingState N W) :
      Cslib.Quantum.State N W' →ₗᵢ[ℂ] Cslib.Quantum.State N W' :=
    let proj : Cslib.Quantum.State N W' →ₗ[ℂ] BlockEncodingState N W :=
      { toFun := fun φ ↦ WithLp.toLp 2 fun p ↦ φ.ofLp (inj p)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let toF : Cslib.Quantum.State N W' →ₗ[ℂ] Cslib.Quantum.State N W' :=
      { toFun := fun φ ↦ WithLp.toLp 2 fun q ↦
          if h : ∃ p, inj p = q then (V (proj φ)).ofLp h.choose else φ.ofLp q
        map_add' := fun φ₁ φ₂ ↦ by
          ext q; simp only [PiLp.add_apply, map_add]; split_ifs <;> simp
        map_smul' := fun c φ ↦ by
          ext q; simp only [PiLp.smul_apply, RingHom.id_apply, map_smul]; split_ifs <;> simp }
    { toLinearMap := toF
      norm_map' := fun φ ↦ by
        have hsq : ‖toF φ‖ ^ 2 = ‖φ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q ↦ ∃ p, inj p = q),
            ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q ↦ ∃ p, inj p = q)]
          congr 1
          · have hL : ∑ q ∈ Finset.univ.filter (fun q ↦ ∃ p, inj p = q),
                ‖(toF φ).ofLp q‖ ^ 2 = ‖V (proj φ)‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_bij (fun q hq ↦ (Finset.mem_filter.mp hq).2.choose)
                (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
              · intro q₁ hq₁ q₂ hq₂ heq
                rw [← (Finset.mem_filter.mp hq₁).2.choose_spec,
                  ← (Finset.mem_filter.mp hq₂).2.choose_spec, heq]
              · intro p _
                refine ⟨inj p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, rfl⟩⟩, ?_⟩
                exact inj.injective (Exists.choose_spec (⟨p, rfl⟩ : ∃ p', inj p' = inj p))
              · intro q hq
                have hq' : ∃ p, inj p = q := (Finset.mem_filter.mp hq).2
                simp only [toF, LinearMap.coe_mk, AddHom.coe_mk, hq', ↓reduceDIte]
            have hR : ∑ q ∈ Finset.univ.filter (fun q ↦ ∃ p, inj p = q),
                ‖φ.ofLp q‖ ^ 2 = ‖proj φ‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_bij (fun q hq ↦ (Finset.mem_filter.mp hq).2.choose)
                (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
              · intro q₁ hq₁ q₂ hq₂ heq
                rw [← (Finset.mem_filter.mp hq₁).2.choose_spec,
                  ← (Finset.mem_filter.mp hq₂).2.choose_spec, heq]
              · intro p _
                refine ⟨inj p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, rfl⟩⟩, ?_⟩
                exact inj.injective (Exists.choose_spec (⟨p, rfl⟩ : ∃ p', inj p' = inj p))
              · intro q hq
                have hq' : ∃ p, inj p = q := (Finset.mem_filter.mp hq).2
                change ‖φ.ofLp q‖ ^ 2 = ‖φ.ofLp (inj hq'.choose)‖ ^ 2
                rw [hq'.choose_spec]
            rw [hL, hR, V.norm_map]
          · refine Finset.sum_congr rfl fun q hq ↦ ?_
            have hnq : ¬∃ p, inj p = q := (Finset.mem_filter.mp hq).2
            simp only [toF, LinearMap.coe_mk, AddHom.coe_mk, hnq, ↓reduceDIte]
        nlinarith [norm_nonneg (toF φ), norm_nonneg φ] }
  have hext_emb : ∀ (V : BlockEncodingState N W →ₗᵢ[ℂ] BlockEncodingState N W)
      (ψ : BlockEncodingState N W), extIso V (emb ψ) = emb (V ψ) := by
    intro V ψ
    ext q
    simp only [extIso, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, emb]
    split_ifs with hq
    · refine congr_arg (fun v : BlockEncodingState N W ↦ (V v).ofLp hq.choose) ?_
      ext p
      have hp : ∃ p', inj p' = inj p := ⟨p, rfl⟩
      change (if h : ∃ p', inj p' = inj p then ψ.ofLp h.choose else 0) = ψ.ofLp p
      simp only [hp, ↓reduceDIte]
      rw [inj.injective hp.choose_spec]
    · rfl
  -- Oracle-independent pre-unitary `P_pre` and post-unitary `P_post` on `BlockEncodingState N W`:
  -- On i = 0: P_pre = halfBlockUnitary, P_post = I.
  -- On i = j.succ: P_pre = H, P_post = H * Z.
  let hadU : Matrix.unitaryGroup Bool ℂ :=
    ⟨Cslib.Quantum.Gate.hadamardMatrix, Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup⟩
  let zU : Matrix.unitaryGroup Bool ℂ :=
    ⟨Cslib.Quantum.pauliZ, Cslib.Quantum.pauliZ_mem_unitaryGroup⟩
  let preMat : Matrix.unitaryGroup (Bool × Fin (N + 1)) ℂ :=
    unitaryReindex (Equiv.prodComm Bool (Fin (N + 1)))
      (selectUnitary fun i ↦ Fin.cases halfBlockUnitary (fun _ ↦ hadU) i)
  let postMat : Matrix.unitaryGroup (Bool × Fin (N + 1)) ℂ :=
    unitaryReindex (Equiv.prodComm Bool (Fin (N + 1)))
      (selectUnitary fun i ↦ Fin.cases 1 (fun _ ↦ hadU * zU) i)
  let P_pre : BlockEncodingState N W →ₗᵢ[ℂ] BlockEncodingState N W := liftBlockUnitary preMat
  let P_post : BlockEncodingState N W →ₗᵢ[ℂ] BlockEncodingState N W := liftBlockUnitary postMat
  -- Verify `extIso P_post (phaseOracle x (extIso P_pre (emb ψ))) = emb (liftBlockUnitary
  -- (searchBlockEncoding x) ψ)`
  have hsim_query : ∀ (x : Fin N → Bool) (ψ : BlockEncodingState N W),
      extIso P_post (Cslib.Quantum.phaseOracle x (extIso P_pre (emb ψ))) =
        emb (liftBlockUnitary (searchBlockEncoding x) ψ) := by
    intro x ψ
    let blockPhase : Fin (N + 1) → Matrix.unitaryGroup Bool ℂ :=
      Fin.cases 1 (fun j ↦ if x j then zU else 1)
    have hph : ∀ φ : BlockEncodingState N W,
        Cslib.Quantum.phaseOracle x (emb φ) =
          emb (liftBlockUnitary
            (unitaryReindex (Equiv.prodComm Bool (Fin (N + 1)))
              (selectUnitary blockPhase)) φ) := by
      intro φ
      ext q
      rw [Cslib.Quantum.phaseOracle_apply]
      simp only [emb, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hq : ∃ p, inj p = q
      · simp only [hq, ↓reduceDIte]
        have hq_copy := hq
        rcases hq_copy with ⟨p, hp⟩
        have hch : hq.choose = p := inj.injective (hq.choose_spec.trans hp.symm)
        rw [hch, ← hp]
        rcases p with ⟨b, i, w⟩
        have hlift : (liftBlockUnitary
            (unitaryReindex (Equiv.prodComm Bool (Fin (N + 1)))
              (selectUnitary blockPhase)) φ).ofLp (b, i, w) =
            (blockPhase i).1 b b * φ.ofLp (b, i, w) := by
          simp only [liftBlockUnitary, LinearIsometryEquiv.coe_toLinearIsometry,
            Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
            unitaryReindex_apply, Equiv.prodAssoc_symm_apply, unitaryKronecker_apply,
            Equiv.prodComm_apply, selectUnitary_apply, Submonoid.coe_one, Matrix.one_apply]
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single w]
              · simp
              · intro w' _ hw'; simp [Ne.symm hw']
              · intro h; exact absurd (Finset.mem_univ w) h
            · intro i' _ hi'
              exact Finset.sum_eq_zero fun w' _ ↦ by simp [Ne.symm hi']
            · intro h; exact absurd (Finset.mem_univ i) h
          · intro b' _ hb'
            refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun w' _ ↦ ?_
            by_cases hi' : i = i'
            · subst hi'
              have hdiag : (blockPhase i).1 b b' = 0 := by
                refine Fin.cases ?_ ?_ i
                · simp [blockPhase, Ne.symm hb']
                · intro j
                  simp only [blockPhase, Fin.cases_succ]
                  by_cases hxj : x j
                  · simp [hxj, zU, Cslib.Quantum.pauliZ_apply, Ne.symm hb']
                  · simp [hxj, Ne.symm hb']
              simp [hdiag]
            · simp [hi']
          · intro h; exact absurd (Finset.mem_univ b) h
        rw [hlift]
        have hinj0 : inj (b, 0, w) = (j₀, false, (true, b, w)) := rfl
        have hinjS : ∀ j : Fin N, inj (b, j.succ, w) = (j, b, (false, false, w)) := fun _ ↦ rfl
        refine Fin.cases ?_ ?_ i
        · rw [hinj0]
          simp [blockPhase]
        · intro j
          rw [hinjS j]
          simp only [blockPhase, Fin.cases_succ]
          by_cases hxj : x j <;> cases b <;>
            simp [hxj, zU, Cslib.Quantum.pauliZ_apply]
      · simp [hq]
    rw [hext_emb, hph, hext_emb]
    congr 1
    -- Combine the three liftBlockUnitary steps on `BlockEncodingState N W`
    have hcomp : ∀ (A B : Matrix.unitaryGroup (Bool × Fin (N + 1)) ℂ)
        (v : BlockEncodingState N W),
        liftBlockUnitary A (liftBlockUnitary B v) = liftBlockUnitary (A * B) v := by
      intro A B v
      simp only [liftBlockUnitary, LinearIsometryEquiv.coe_toLinearIsometry,
        ← Cslib.Quantum.unitaryEquiv_mul]
      refine congr_arg (fun U ↦ Cslib.Quantum.unitaryEquiv U v) ?_
      apply Subtype.ext
      ext p q
      simp only [Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type, unitaryReindex_apply,
        Equiv.prodAssoc_symm_apply, unitaryKronecker_apply, Submonoid.coe_one, Matrix.one_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single p.2.2]
      · simp only [↓reduceIte, mul_one]
        split_ifs <;> ring
      · intro w _ hw; simp [Ne.symm hw]
      · intro h; exact absurd (Finset.mem_univ p.2.2) h
    have hlift_eq : P_post (liftBlockUnitary
        (unitaryReindex (Equiv.prodComm Bool (Fin (N + 1)))
          (selectUnitary blockPhase))
        (P_pre ψ)) = liftBlockUnitary (searchBlockEncoding x) ψ := by
      dsimp only [P_post, P_pre]
      rw [hcomp, hcomp]
      refine congr_arg (fun U ↦ liftBlockUnitary U ψ) ?_
      simp only [postMat, preMat, searchBlockEncoding, unitaryReindex_mul, selectUnitary_mul]
      refine congr_arg (unitaryReindex _) (congr_arg selectUnitary (funext fun i ↦ ?_))
      refine Fin.cases ?_ ?_ i
      · simp [blockPhase]
      · intro j
        simp only [blockPhase, Fin.cases_succ]
        have hHZH : hadU * zU * hadU =
            ⟨Cslib.Quantum.pauliX, Cslib.Quantum.pauliX_mem_unitaryGroup⟩ := by
          apply Subtype.ext
          ext b c
          have h2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
            norm_num
          cases b <;> cases c <;>
            simp [hadU, zU, Matrix.mul_apply,
              Cslib.Quantum.Gate.hadamardMatrix, Cslib.Quantum.pauliZ_apply,
              Cslib.Quantum.pauliX_apply] <;>
            ring_nf <;>
            rw [show ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = 1 / 2 by rw [sq, h2]] <;>
            norm_num
        have hZZ : zU * zU = 1 := by
          apply Subtype.ext
          exact Cslib.Quantum.pauliZ_mul_self
        have hHH : hadU * hadU = 1 := by
          apply Subtype.ext
          have h := Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup.2
          rwa [Cslib.Quantum.Gate.star_hadamardMatrix] at h
        by_cases hxj : x j
        · simp only [hxj, ↓reduceIte]
          calc
            hadU * zU * zU * hadU = hadU * (zU * zU) * hadU := by simp [mul_assoc]
            _ = hadU * 1 * hadU := by rw [hZZ]
            _ = hadU * hadU := by simp
            _ = 1 := hHH
        · simp only [hxj, Bool.false_eq_true, ↓reduceIte, mul_one]
          exact hHZH
    exact hlift_eq
  let U_sim (t : ℕ) : Cslib.Quantum.State N W' →ₗᵢ[ℂ] Cslib.Quantum.State N W' :=
    if t = 0 then
      if T = 0 then extIso (step 0) else extIso (P_pre.comp (step 0))
    else if t = T then
      extIso ((step t).comp P_post)
    else
      extIso (P_pre.comp ((step t).comp P_post))
  refine ⟨U_sim, emb ψ₀, S.image inj, by rw [emb.norm_map, hψ₀], ?_⟩
  intro x
  have hstate : ∀ t ≤ T,
      Cslib.Quantum.run U_sim (emb ψ₀) x t =
        if t = T then emb (runBlockEncoding step ψ₀ (searchBlockEncoding x) t)
        else emb (P_pre (runBlockEncoding step ψ₀ (searchBlockEncoding x) t)) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Cslib.Quantum.run, runBlockEncoding, U_sim, ↓reduceIte]
      by_cases hT0 : T = 0
      · simp [hT0, hext_emb]
      · have hne : (0 : ℕ) ≠ T := Ne.symm hT0
        simp [hT0, hne, hext_emb]
    | succ t ih =>
      intro ht
      have hlt : t < T := Nat.lt_of_succ_le ht
      have ht_ne : t ≠ T := hlt.ne
      have hprev := ih hlt.le
      simp only [ht_ne, ↓reduceIte] at hprev
      have hcomp_ext : ∀ (A B : BlockEncodingState N W →ₗᵢ[ℂ] BlockEncodingState N W)
          (φ : Cslib.Quantum.State N W'),
          extIso (A.comp B) φ = extIso A (extIso B φ) := by
        intro A B φ
        ext q
        simp only [extIso, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with hq
        · simp only [LinearIsometry.coe_comp, Function.comp_apply]
          refine congr_arg (fun v : BlockEncodingState N W ↦ (A v).ofLp hq.choose) ?_
          ext p
          have hp : ∃ p', inj p' = inj p := ⟨p, rfl⟩
          symm
          change (if h : ∃ p', inj p' = inj p then
            (B (WithLp.toLp 2 fun p'' ↦ φ.ofLp (inj p''))).ofLp h.choose else φ.ofLp (inj p)) =
            (B (WithLp.toLp 2 fun p'' ↦ φ.ofLp (inj p''))).ofLp p
          simp only [hp, ↓reduceDIte]
          rw [inj.injective hp.choose_spec]
        · rfl
      simp only [Cslib.Quantum.run, hprev]
      rw [show U_sim (t + 1) = if t + 1 = T then extIso ((step (t + 1)).comp P_post)
          else extIso (P_pre.comp ((step (t + 1)).comp P_post)) by
        simp only [U_sim, Nat.succ_ne_zero, ↓reduceIte]]
      by_cases htT : t + 1 = T
      · simp only [htT, ↓reduceIte]
        have hstep : extIso ((step T).comp P_post)
            (Cslib.Quantum.phaseOracle x (emb (P_pre (runBlockEncoding step ψ₀
              (searchBlockEncoding x) t)))) =
            extIso (step T) (extIso P_post (Cslib.Quantum.phaseOracle x
              (extIso P_pre (emb (runBlockEncoding step ψ₀ (searchBlockEncoding x) t))))) := by
          rw [hext_emb]
          exact hcomp_ext (step T) P_post _
        rw [hstep, hsim_query, hext_emb]
        congr 1
        rw [← htT]
        rfl
      · simp only [htT, ↓reduceIte]
        rw [hcomp_ext P_pre ((step (t + 1)).comp P_post), hcomp_ext (step (t + 1)) P_post,
          ← hext_emb P_pre, hsim_query, hext_emb, hext_emb]
        rfl
  have hfinal := hstate T le_rfl
  simp only [↓reduceIte] at hfinal
  rw [hfinal]
  simp only [Cslib.Quantum.measureProb]
  rw [Finset.sum_image (fun a _ b _ h ↦ inj.injective h)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp : ∃ p', inj p' = inj p := ⟨p, rfl⟩
  simp only [emb, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hp, ↓reduceDIte]
  rw [inj.injective hp.choose_spec]

/-- **Unconditional `Ω(√N)` query lower bound for largest-eigenvalue estimation from block
encodings**: any `T`-query quantum algorithm (over any finite workspace `W`) that accepts
`A_{marked z}` (`λ_max = 1`, spectral gap `1/2`) with probability `≥ 1 - δ` and accepts
`A_0` (`λ_max = 1/2`, spectral gap `1/2`) with probability `≤ δ` (for `2 δ ≤ 1`) satisfies
`(1 - 2√(δ(1 - δ))) √N ≤ 2 T`. -/
theorem blockEncoding_query_lower_bound {N : ℕ} (hN : 0 < N)
    {W : Type*} [Fintype W] [DecidableEq W]
    (step : ℕ → BlockEncodingState N W →ₗᵢ[ℂ] BlockEncodingState N W)
    (ψ₀ : BlockEncodingState N W) (hψ₀ : ‖ψ₀‖ = 1)
    (S : Finset (Bool × Fin (N + 1) × W)) (T : ℕ) {δ : ℝ} (hδ : 2 * δ ≤ 1)
    (h_zero : Cslib.Quantum.measureProb
      (runBlockEncoding step ψ₀ (searchBlockEncoding (fun _ : Fin N ↦ false)) T) S ≤ δ)
    (h_marked : ∀ z : Fin N, 1 - δ ≤ Cslib.Quantum.measureProb
      (runBlockEncoding step ψ₀ (searchBlockEncoding (Cslib.Quantum.marked z)) T) S) :
    (1 - 2 * Real.sqrt (δ * (1 - δ))) * Real.sqrt N ≤ 2 * (T : ℝ) := by
  obtain ⟨U_sim, φ₀, S_sim, hφ₀, hsim⟩ :=
    exists_phaseOracle_simulation hN step ψ₀ hψ₀ S T
  let A_set : Finset (Cslib.BitString N) := Finset.univ.image Cslib.Quantum.marked
  let B_set : Finset (Cslib.BitString N) := {fun _ : Fin N ↦ false}
  have hA_nonempty : A_set.Nonempty := by
    refine ⟨Cslib.Quantum.marked ⟨0, hN⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have h1 : ∀ x ∈ A_set,
      1 - δ ≤ Cslib.Quantum.measureProb (Cslib.Quantum.run U_sim φ₀ x T) S_sim := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
    rw [← hsim (Cslib.Quantum.marked z)]
    exact h_marked z
  have h2 : ∀ y ∈ B_set, Cslib.Quantum.measureProb (Cslib.Quantum.run U_sim φ₀ y T) S_sim ≤ δ := by
    intro y hy
    rw [Finset.mem_singleton.mp hy, ← hsim (fun _ ↦ false)]
    exact h_zero
  have hm : ∀ x ∈ A_set,
      1 ≤ (Finset.univ.filter fun i : Fin N ↦ Function.update x i (!x i) ∈ B_set).card := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
    refine Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩⟩
    rw [Finset.mem_singleton]
    funext i
    by_cases hi : i = z
    · subst hi; simp [Cslib.Quantum.marked]
    · simp [Cslib.Quantum.marked, hi]
  have hm' : ∀ y ∈ B_set,
      N ≤ (Finset.univ.filter fun i : Fin N ↦ Function.update y i (!y i) ∈ A_set).card := by
    intro y hy
    rw [Finset.mem_singleton.mp hy]
    have hfilt : (Finset.univ.filter fun i : Fin N ↦
        Function.update (fun _ : Fin N ↦ false) i (!false) ∈ A_set) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj; simp [Cslib.Quantum.marked]
      · simp [Cslib.Quantum.marked, hj]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hadv := Cslib.Quantum.one_sub_two_mul_sqrt_mul_sqrt_le_two_mul_of_neighbors
    U_sim hφ₀ T S_sim hA_nonempty h1 h2 hδ (m := 1) (m' := N) hm hm'
  simpa [one_mul] using hadv

/-- Elementary inequality `Real.log x ≤ 4 * x ^ (1 / 4 : ℝ)` for all `x > 0`, used to separate
`Ω(√n)` from `O(log n)`. -/
private theorem log_le_four_mul_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

/-- **Non-vacuity witness for Lemma 2 standing hypotheses**: for every `n = N + 1 ≥ 2` (`N ≥ 1`),
both `A_0 = searchDiagMatrix (fun _ ↦ false)` and `A_{marked z} = searchDiagMatrix (marked z)`
are `n × n` Hermitian, positive-semidefinite, have operator norm `≤ 1`, have exact 1-ancilla
unitary block encodings, and have exact spectral gap `λ_0 - λ_1 = 1 / 2`. -/
theorem lemma_largestsmallest_standing_hypotheses_inhabited {N : ℕ} (hN : 0 < N) :
    let A0 := searchDiagMatrix (fun _ : Fin N ↦ false)
    let A1 := searchDiagMatrix (Cslib.Quantum.marked ⟨0, hN⟩)
    let i0 : Fin (Fintype.card (Fin (N + 1))) := ⟨0, by simp⟩
    let i1 : Fin (Fintype.card (Fin (N + 1))) := ⟨1, by simp; omega⟩
    A0.IsHermitian ∧ A0.PosSemidef ∧ matOpNorm A0 ≤ 1 ∧
      IsExactBlockEncoding false (searchBlockEncoding (fun _ : Fin N ↦ false)) A0 ∧
      (searchDiagMatrix_isHermitian (fun _ : Fin N ↦ false)).eigenvalues₀ i0 -
        (searchDiagMatrix_isHermitian (fun _ : Fin N ↦ false)).eigenvalues₀ i1 = 1 / 2 ∧
    A1.IsHermitian ∧ A1.PosSemidef ∧ matOpNorm A1 ≤ 1 ∧
      IsExactBlockEncoding false (searchBlockEncoding (Cslib.Quantum.marked ⟨0, hN⟩)) A1 ∧
      (searchDiagMatrix_isHermitian (Cslib.Quantum.marked ⟨0, hN⟩)).eigenvalues₀ i0 -
        (searchDiagMatrix_isHermitian (Cslib.Quantum.marked ⟨0, hN⟩)).eigenvalues₀ i1 = 1 / 2 :=
  ⟨searchDiagMatrix_isHermitian _, searchDiagMatrix_posSemidef _,
    matOpNorm_searchDiagMatrix_le_one _, searchBlockEncoding_isExact _,
    (searchDiagMatrix_gap_zero hN).2.2,
    searchDiagMatrix_isHermitian _, searchDiagMatrix_posSemidef _,
    matOpNorm_searchDiagMatrix_le_one _, searchBlockEncoding_isExact _,
    (searchDiagMatrix_gap_marked hN ⟨0, hN⟩).2.2⟩

/-- **Refutation of Lemma 2 (`lemma: largestsmallest`, `main.tex:166-169`)**:
for any constant `C > 0`, any accuracy `ε ∈ (0, 1/4)`, and any error rate `δ ∈ [0, 1/2)`
(for example `ε = 1/8` and `δ = 1/3`), it is **false** that for every matrix dimension
`n = N + 1 ≥ 2` there exists a quantum block-encoding query algorithm using at most
`C · ε⁻¹ · (log n + log ε⁻¹)` queries that estimates `λ_max(A)` to additive error `ε` with error
probability at most `δ` on all `n × n` positive-semidefinite Hermitian matrices `A` having spectral
gap `1/2` and an exact 1-ancilla block encoding. -/
theorem refute_lemma_largestsmallest (ε : ℝ) (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4)
    (δ : ℝ) (hδ_nn : 0 ≤ δ) (hδ_lt : δ < 1 / 2) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (hN : 0 < N),
        ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
          (step : ℕ → BlockEncodingState N W →ₗᵢ[ℂ] BlockEncodingState N W)
          (ψ₀ : BlockEncodingState N W) (S : Finset (Bool × Fin (N + 1) × W)) (T : ℕ),
          ‖ψ₀‖ = 1 ∧
          (T : ℝ) ≤ C * (1 / ε) * (Real.log (N + 1 : ℝ) + Real.log (1 / ε)) ∧
          (∀ (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
            (hH : A.IsHermitian) (_ : A.PosSemidef)
            (U : Matrix.unitaryGroup (Bool × Fin (N + 1)) ℂ)
            (_ : IsExactBlockEncoding false U A),
            let i0 : Fin (Fintype.card (Fin (N + 1))) := ⟨0, by simp⟩
            let i1 : Fin (Fintype.card (Fin (N + 1))) := ⟨1, by simp; omega⟩
            hH.eigenvalues₀ i0 - hH.eigenvalues₀ i1 = 1 / 2 →
            (hH.eigenvalues₀ i0 ≤ 1 / 2 →
              Cslib.Quantum.measureProb (runBlockEncoding step ψ₀ U T) S ≤ δ) ∧
            (1 - ε ≤ hH.eigenvalues₀ i0 →
              1 - δ ≤ Cslib.Quantum.measureProb (runBlockEncoding step ψ₀ U T) S)) := by
  rintro ⟨C, hC_pos, hall⟩
  -- Positive constant `c = 1 - 2√(δ(1 - δ)) > 0` since `δ < 1/2`
  have hprod_lt : δ * (1 - δ) < 1 / 4 := by nlinarith
  have hsqrt_lt : Real.sqrt (δ * (1 - δ)) < 1 / 2 := by
    have h14 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h14]
    exact Real.sqrt_lt_sqrt (by nlinarith) hprod_lt
  set c : ℝ := 1 - 2 * Real.sqrt (δ * (1 - δ))
  have hc_pos : 0 < c := by linarith
  -- Choose `M : ℕ` large enough that `c * M^2 > 2 * C * (1/ε) * (4 * (M^4 + 1)^(1/4) + log(1/ε))`
  -- Taking `N = M^4` with `M ≥ 1`: `√N = M^2`, while `log(N + 1) ≤ 4 * (2 * M^4)^(1/4) ≤ 8 * M`!
  let K : ℝ := 2 * C * (1 / ε)
  have hK_pos : 0 < K := by positivity
  let L : ℝ := max 0 (Real.log (1 / ε))
  have hL_nn : 0 ≤ L := le_max_left _ _
  -- Pick integer M ≥ 1 such that c * M^2 > K * (8 * M + L)
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 ((K * (8 + L)) / c))
  have hM_pos : 1 ≤ M := by
    have : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
    exact_mod_cast this.le
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hM_big : K * (8 + L) / c < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
  let N : ℕ := M ^ 4
  have hN : 0 < N := by positivity
  obtain ⟨W, _, _, step, ψ₀, S, T, hψ₀, hT_le, hcorrect⟩ := hall N hN
  -- Apply correctness to `A_0` and `A_{marked z}`
  have h_zero : Cslib.Quantum.measureProb
      (runBlockEncoding step ψ₀ (searchBlockEncoding (fun _ : Fin N ↦ false)) T) S ≤ δ := by
    have hgap := searchDiagMatrix_gap_zero hN
    have hc0 := hcorrect _ (searchDiagMatrix_isHermitian _) (searchDiagMatrix_posSemidef _)
      (searchBlockEncoding _) (searchBlockEncoding_isExact _) hgap.2.2
    exact hc0.1 (by linarith [hgap.1])
  have h_marked : ∀ z : Fin N, 1 - δ ≤ Cslib.Quantum.measureProb
      (runBlockEncoding step ψ₀ (searchBlockEncoding (Cslib.Quantum.marked z)) T) S := by
    intro z
    have hgap := searchDiagMatrix_gap_marked hN z
    have hcz := hcorrect _ (searchDiagMatrix_isHermitian _) (searchDiagMatrix_posSemidef _)
      (searchBlockEncoding _) (searchBlockEncoding_isExact _) hgap.2.2
    exact hcz.2 (by linarith [hgap.1])
  have hlb := blockEncoding_query_lower_bound hN step ψ₀ hψ₀ S T (by linarith) h_zero h_marked
  -- Compute √N = M^2 and upper-bound log(N + 1) ≤ 8 * M
  have hsqrtN : Real.sqrt (N : ℝ) = (M : ℝ) ^ 2 := by
    have hN_eq : (N : ℝ) = ((M : ℝ) ^ 2) ^ 2 := by
      simp only [N, Nat.cast_pow]; ring
    rw [hN_eq, Real.sqrt_sq (by positivity)]
  have hlogN : Real.log ((N : ℝ) + 1) ≤ 8 * (M : ℝ) := by
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 := log_le_four_mul_rpow_quarter hpos
    have hN1_le : (N : ℝ) + 1 ≤ (2 * (M : ℝ)) ^ 4 := by
      simp only [N, Nat.cast_pow]
      have hM4 : (1 : ℝ) ≤ (M : ℝ) ^ 4 := one_le_pow₀ hM_real
      nlinarith
    have hrpow : ((N : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ 2 * (M : ℝ) := by
      calc
        ((N : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ ((2 * (M : ℝ)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hpos.le hN1_le (by norm_num)
        _ = (2 * (M : ℝ)) ^ ((4 : ℝ) * (1 / 4 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        _ = 2 * (M : ℝ) := by norm_num
    linarith
  have hlog_eps : Real.log (1 / ε) ≤ L := le_max_right _ _
  have hupper : 2 * (T : ℝ) ≤ K * (8 * (M : ℝ) + L) := by
    calc
      2 * (T : ℝ) ≤ 2 * (C * (1 / ε) * (Real.log ((N : ℝ) + 1) + Real.log (1 / ε))) :=
        by linarith
      _ = K * (Real.log ((N : ℝ) + 1) + Real.log (1 / ε)) := by simp [K]; ring
      _ ≤ K * (8 * (M : ℝ) + L) :=
        mul_le_mul_of_nonneg_left (add_le_add hlogN hlog_eps) hK_pos.le
  have hlower : c * (M : ℝ) ^ 2 ≤ K * (8 * (M : ℝ) + L) := by
    rw [hsqrtN] at hlb
    exact hlb.trans hupper
  have hstrict : K * (8 * (M : ℝ) + L) < c * (M : ℝ) ^ 2 := by
    have h1 : K * (8 + L) < c * (M : ℝ) := by
      have h1' := (div_lt_iff₀ hc_pos).mp hM_big
      linarith
    have h2 : K * (8 * (M : ℝ) + L) ≤ K * (8 + L) * (M : ℝ) := by
      have : 8 * (M : ℝ) + L ≤ (8 + L) * (M : ℝ) := by nlinarith
      calc
        K * (8 * (M : ℝ) + L) ≤ K * ((8 + L) * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left this hK_pos.le
        _ = K * (8 + L) * (M : ℝ) := by ring
    have h3 : K * (8 + L) * (M : ℝ) < c * (M : ℝ) * (M : ℝ) :=
      mul_lt_mul_of_pos_right h1 (by linarith)
    nlinarith
  linarith

end Papers.arxiv_2503_18696
