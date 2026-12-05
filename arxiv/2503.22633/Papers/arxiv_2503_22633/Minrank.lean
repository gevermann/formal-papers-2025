module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22633.MatrixPencils
public import Papers.arxiv_2503_22633.MatrixSubspaceRank

import Papers.arxiv_2503_22633.PolytopeProps
import Papers.arxiv_2503_22633.Semistability
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minrank and Moment Polytope Separation for Matrix Multiplication

This module formalizes Sections 3.2–3.4 and Theorems 1.3 / 3.1 and Corollary 1.4 of
`arXiv:2503.22633`:
- `lemma_unit_restricts_polyMul` (Lemma 3.6): `U_{a + b - 1} ≥ P_{a, b}` via Vandermonde
  interpolation;
- `lemma_minrank_monotonicity` (Lemma 3.7): lower semicontinuity of `minrank3` along limits
  converging to a concise tensor;
- `lemma_minrank_polyMul` (Lemma 3.8): `minrank3 (polyMulTensor a b) = b` for `1 ≤ a, 1 ≤ b`;
- `lemma_minrank_degeneration_matmul` (Lemma 3.9): if `MM_n` degenerates to a concise tensor `T`,
  then `minrank3 T ≤ n * (n - ⌊√(a - 1)⌋)`;
- `theorem_matrix_multiplication` (Theorem 1.3 / Theorem 3.1) and `S_3`-permuted variants: for
  `n^2 - n + 1 < c ≤ n^2`, `(u_2, u_{c-1}, u_c) ∈ Δ(U_c)` and `∉ Δ(MM_n)`;
- `corollary_matmul_polytope_not_maximal` (Corollary 1.4): for `n ≥ 2`, `Δ(MM_n)` is strictly
  contained in the Kronecker polytope `Δ(ℂ^{n^2} ⊗ ℂ^{n^2} ⊗ ℂ^{n^2})`.
-/

public section

namespace Papers.arxiv_2503_22633

open scoped Matrix
open Filter Topology

/-! ### Restriction from Unit Tensors to Polynomial Multiplication (Lemma 3.6) -/

/-- Every polynomial multiplication tensor `P_{a, b}` is a restriction of the unit tensor
`U_{a + b - 1}` (Lemma 3.6 of `arXiv:2503.22633`). -/
theorem lemma_unit_restricts_polyMul (a b : ℕ) :
    RestrictsTo3 (unitTensor3 (a + b - 1)) (polyMulTensor a b) := by
  by_cases ha : a = 0
  · subst ha
    refine ⟨0, 0, 0, ?_⟩
    ext i
    exact Fin.elim0 i
  by_cases hb : b = 0
  · subst hb
    refine ⟨0, 0, 0, ?_⟩
    ext i j
    exact Fin.elim0 j
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
  let N := a + b - 1
  let α : Fin N → ℂ := fun r => (r.1 : ℂ)
  have hα : Function.Injective α := fun r₁ r₂ h => Fin.ext (Nat.cast_injective h)
  let V : Matrix (Fin N) (Fin N) ℂ := Matrix.vandermonde α
  have hV_det : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hα.ne (Finset.mem_Ioi.mp hj).ne')
  have hV_mul : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hV_det.isUnit
  let A : Matrix (Fin a) (Fin N) ℂ := Matrix.of fun i r => (r.1 : ℂ) ^ i.1
  let B : Matrix (Fin b) (Fin N) ℂ := Matrix.of fun j r => (r.1 : ℂ) ^ j.1
  refine ⟨A, B, V⁻¹, ?_⟩
  ext i j k
  simp only [map3_apply, polyMulTensor_apply, unitTensor3_apply, A, B, Matrix.of_apply]
  have hsum :
      (∑ i' : Fin N, ∑ j' : Fin N, ∑ k' : Fin N,
        (i'.1 : ℂ) ^ i.1 * (j'.1 : ℂ) ^ j.1 * V⁻¹ k k' *
          (if i' = j' ∧ j' = k' then (1 : ℂ) else 0)) =
      ∑ r : Fin N, V⁻¹ k r * V r ⟨i.1 + j.1, by omega⟩ := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have hj_sum :
        (∑ j' : Fin N, ∑ k' : Fin N,
          (r.1 : ℂ) ^ i.1 * (j'.1 : ℂ) ^ j.1 * V⁻¹ k k' *
            (if r = j' ∧ j' = k' then (1 : ℂ) else 0)) =
        ∑ k' : Fin N,
          (r.1 : ℂ) ^ i.1 * (r.1 : ℂ) ^ j.1 * V⁻¹ k k' *
            (if r = k' then (1 : ℂ) else 0) := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun k' _ => ?_
        simp [hj'.symm]
      · intro hmem; exact absurd (Finset.mem_univ r) hmem
    rw [hj_sum, Finset.sum_eq_single r]
    · simp only [↓reduceIte, mul_one, V, Matrix.vandermonde_apply, α, pow_add]
      ring
    · intro k' _ hk'; simp [hk'.symm]
    · intro hmem; exact absurd (Finset.mem_univ r) hmem
  rw [hsum]
  change (V⁻¹ * V) k ⟨i.1 + j.1, by omega⟩ = if i.1 + j.1 = k.1 then 1 else 0
  rw [hV_mul, Matrix.one_apply]
  congr 1
  exact propext ⟨fun h => (congrArg Fin.val h).symm, fun h => Fin.ext h.symm⟩

/-! ### Conciseness, Openness, and Minrank Lower Semicontinuity (Lemma 3.7) -/

private theorem continuous_flattening1 {a b c : ℕ} :
    Continuous (flattening1 (a := a) (b := b) (c := c)) :=
  continuous_pi fun _ => continuous_pi fun _ => by simp_rw [flattening1_apply]; fun_prop

private theorem continuous_flattening2 {a b c : ℕ} :
    Continuous (flattening2 (a := a) (b := b) (c := c)) :=
  continuous_pi fun _ => continuous_pi fun _ => by simp_rw [flattening2_apply]; fun_prop

private theorem continuous_flattening3 {a b c : ℕ} :
    Continuous (flattening3 (a := a) (b := b) (c := c)) :=
  continuous_pi fun _ => continuous_pi fun _ => by simp_rw [flattening3_apply]; fun_prop

private theorem continuous_sliceComb1 {a b c : ℕ} :
    Continuous (fun p : Tensor3 a b c × (Fin a → ℂ) => sliceComb1 p.1 p.2) := by
  simp_rw [sliceComb1_eq]; fun_prop

private theorem sliceComb1_smul {a b c : ℕ} (T : Tensor3 a b c) (z : ℂ) (β : Fin a → ℂ) :
    sliceComb1 T (z • β) = z • sliceComb1 T β := by
  ext j k
  simp [sliceComb1_apply, Finset.mul_sum, mul_assoc]

private theorem rank_smul_eq_of_ne_zero {m n : Type*} [Fintype n] {z : ℂ} (hz : z ≠ 0)
    (M : Matrix m n ℂ) : (z • M).rank = M.rank := by
  refine le_antisymm ?_ ?_
  · have hcol : ∀ j, (z • M).col j = z • M.col j := fun j => rfl
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
    have _ : Module.Finite ℂ (Submodule.span ℂ (Set.range M.col)) :=
      Module.Finite.span_of_finite ℂ (Set.finite_range _)
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    rw [hcol]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · have hinv : M = z⁻¹ • (z • M) := by
      ext i j; simp [inv_mul_cancel_left₀ hz]
    conv_lhs => rw [hinv]
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
    have _ : Module.Finite ℂ (Submodule.span ℂ (Set.range (z • M).col)) :=
      Module.Finite.span_of_finite ℂ (Set.finite_range _)
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    have hcol : (z⁻¹ • (z • M)).col j = z⁻¹ • (z • M).col j := rfl
    rw [hcol]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private theorem eq_zero_of_rank_eq_width_mulVec {m : Type*} {a : ℕ}
    {M : Matrix m (Fin a) ℂ} (hrank : M.rank = a) {β : Fin a → ℂ} (hmul : M *ᵥ β = 0) :
    β = 0 := by
  have hsum := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hrange : Module.finrank ℂ (LinearMap.range M.mulVecLin) = a := by
    simpa [Matrix.rank] using hrank
  have hdom : Module.finrank ℂ (Fin a → ℂ) = a := Module.finrank_fin_fun ℂ
  rw [hrange, hdom] at hsum
  have hker0 : Module.finrank ℂ (LinearMap.ker M.mulVecLin) = 0 := by omega
  have hker_bot : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker0
  have hmem : β ∈ LinearMap.ker M.mulVecLin := hmul
  rwa [hker_bot, Submodule.mem_bot] at hmem

private theorem sliceComb1_eq_zero_iff_of_isConcise3 {a b c : ℕ} {T : Tensor3 a b c}
    (hconc : IsConcise3 T) (β : Fin a → ℂ) : sliceComb1 T β = 0 ↔ β = 0 := by
  constructor
  · intro h
    have hmul : flattening1 T *ᵥ β = 0 := by
      ext ⟨j, k⟩
      have hjk := congr_fun (congr_fun h j) k
      simp only [Matrix.zero_apply, sliceComb1_apply] at hjk
      simp only [Matrix.mulVec, dotProduct, flattening1_apply, Pi.zero_apply]
      simpa [mul_comm] using hjk
    exact eq_zero_of_rank_eq_width_mulVec hconc.1 hmul
  · rintro rfl
    ext j k; simp [sliceComb1_apply]

theorem isOpen_isConcise3 (a b c : ℕ) :
    IsOpen {T : Tensor3 a b c | IsConcise3 T} := by
  have h1 : IsOpen {T : Tensor3 a b c | (flattening1 T).rank = a} := by
    by_cases ha : a = 0
    · subst ha
      have heq : {T : Tensor3 0 b c | (flattening1 T).rank = 0} = Set.univ := by
        ext T
        have hr0 : (flattening1 T).rank ≤ 0 := by
          simpa using Matrix.rank_le_card_width (flattening1 T)
        simp [Nat.le_zero.mp hr0]
      rw [heq]; exact isOpen_univ
    · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
      have heq : {T : Tensor3 a b c | (flattening1 T).rank = a} =
          (flattening1 ⁻¹' {M : Matrix (Fin b × Fin c) (Fin a) ℂ | M.rank ≤ a - 1})ᶜ := by
        ext T
        have hle : (flattening1 T).rank ≤ a := by
          simpa using Matrix.rank_le_card_width (flattening1 T)
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq]
        omega
      rw [heq]
      exact ((isClosed_rank_le (Fin b × Fin c) (Fin a) (a - 1)).preimage
        continuous_flattening1).isOpen_compl
  have h2 : IsOpen {T : Tensor3 a b c | (flattening2 T).rank = b} := by
    by_cases hb : b = 0
    · subst hb
      have heq : {T : Tensor3 a 0 c | (flattening2 T).rank = 0} = Set.univ := by
        ext T
        have hr0 : (flattening2 T).rank ≤ 0 := by
          simpa using Matrix.rank_le_card_width (flattening2 T)
        simp [Nat.le_zero.mp hr0]
      rw [heq]; exact isOpen_univ
    · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
      have heq : {T : Tensor3 a b c | (flattening2 T).rank = b} =
          (flattening2 ⁻¹' {M : Matrix (Fin a × Fin c) (Fin b) ℂ | M.rank ≤ b - 1})ᶜ := by
        ext T
        have hle : (flattening2 T).rank ≤ b := by
          simpa using Matrix.rank_le_card_width (flattening2 T)
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq]
        omega
      rw [heq]
      exact ((isClosed_rank_le (Fin a × Fin c) (Fin b) (b - 1)).preimage
        continuous_flattening2).isOpen_compl
  have h3 : IsOpen {T : Tensor3 a b c | (flattening3 T).rank = c} := by
    by_cases hc : c = 0
    · subst hc
      have heq : {T : Tensor3 a b 0 | (flattening3 T).rank = 0} = Set.univ := by
        ext T
        have hr0 : (flattening3 T).rank ≤ 0 := by
          simpa using Matrix.rank_le_card_width (flattening3 T)
        simp [Nat.le_zero.mp hr0]
      rw [heq]; exact isOpen_univ
    · have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc
      have heq : {T : Tensor3 a b c | (flattening3 T).rank = c} =
          (flattening3 ⁻¹' {M : Matrix (Fin a × Fin b) (Fin c) ℂ | M.rank ≤ c - 1})ᶜ := by
        ext T
        have hle : (flattening3 T).rank ≤ c := by
          simpa using Matrix.rank_le_card_width (flattening3 T)
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq]
        omega
      rw [heq]
      exact ((isClosed_rank_le (Fin a × Fin b) (Fin c) (c - 1)).preimage
        continuous_flattening3).isOpen_compl
  exact h1.inter (h2.inter h3)

private theorem rank_pos_iff_ne_zero {b c : ℕ} (M : Matrix (Fin b) (Fin c) ℂ) :
    0 < M.rank ↔ M ≠ 0 := by
  constructor
  · intro h h0
    subst h0
    simp at h
  · intro h
    by_contra h0
    have hr0 : M.rank = 0 := Nat.le_zero.mp (not_lt.mp h0)
    have hker : LinearMap.ker M.mulVecLin = ⊤ := by
      have hsum := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      have hrange0 : Module.finrank ℂ (LinearMap.range M.mulVecLin) = 0 := by
        simpa [Matrix.rank] using hr0
      rw [hrange0, zero_add] at hsum
      have _ : Module.Finite ℂ (Fin c → ℂ) := Module.Finite.pi
      exact Submodule.eq_top_of_finrank_eq hsum
    apply h
    ext j k
    have hmem : Pi.single k (1 : ℂ) ∈ LinearMap.ker M.mulVecLin := hker ▸ Submodule.mem_top
    have hj := congr_fun hmem j
    simpa [Matrix.mulVec_single] using hj

private theorem minrank3_le_height {a b c : ℕ} (T : Tensor3 a b c) :
    minrank3 T ≤ b := by
  rw [minrank3_eq]
  set S : Set ℕ := {r : ℕ | 0 < r ∧ ∃ β : Fin a → ℂ, (sliceComb1 T β).rank = r}
  by_cases hne : S.Nonempty
  · rcases hne with ⟨r, hr_mem⟩
    have hr_le : r ≤ b := by
      rcases hr_mem with ⟨_, β, rfl⟩
      simpa using (sliceComb1 T β).rank_le_height
    exact (Nat.sInf_le hr_mem).trans hr_le
  · have h0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [h0, Nat.sInf_empty]
    exact Nat.zero_le b

private theorem minrank3_mem_of_isConcise3 {a b c : ℕ} (ha : 1 ≤ a) {T : Tensor3 a b c}
    (hconc : IsConcise3 T) :
    0 < minrank3 T ∧ ∃ β : Fin a → ℂ, (sliceComb1 T β).rank = minrank3 T := by
  let β₀ : Fin a → ℂ := Pi.single ⟨0, ha⟩ 1
  have hβ₀ : β₀ ≠ 0 := by
    intro h0
    have := congr_fun h0 ⟨0, ha⟩
    simp [β₀] at this
  have hsc0 : sliceComb1 T β₀ ≠ 0 :=
    fun h0 => hβ₀ ((sliceComb1_eq_zero_iff_of_isConcise3 hconc β₀).mp h0)
  have hrpos : 0 < (sliceComb1 T β₀).rank := (rank_pos_iff_ne_zero _).mpr hsc0
  have hne : {r : ℕ | 0 < r ∧ ∃ β : Fin a → ℂ, (sliceComb1 T β).rank = r}.Nonempty :=
    ⟨_, hrpos, β₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Lower semicontinuity of `minrank3` (Lemma 3.7 of `arXiv:2503.22633`). -/
theorem lemma_minrank_monotonicity {a b c : ℕ} {T_seq : ℕ → Tensor3 a b c} {T : Tensor3 a b c}
    (hconv : Tendsto T_seq atTop (𝓝 T)) (hconc : IsConcise3 T) :
    minrank3 T ≤ Filter.liminf (fun i => minrank3 (T_seq i)) atTop := by
  by_cases ha : a = 0
  · subst ha
    have h0 : minrank3 T = 0 := by
      rw [minrank3_eq]
      have hempty : {r : ℕ | 0 < r ∧ ∃ β : Fin 0 → ℂ, (sliceComb1 T β).rank = r} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro hr ⟨β, hrank⟩
        have hz : sliceComb1 T β = 0 := by ext j k; simp [sliceComb1_apply]
        rw [hz, Matrix.rank_zero] at hrank
        omega
      rw [hempty, Nat.sInf_empty]
    rw [h0]
    exact Nat.zero_le _
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
  have hT_mem := minrank3_mem_of_isConcise3 ha1 hconc
  have hT_pos : 0 < minrank3 T := hT_mem.1
  have hopen_conc : ∀ᶠ i in atTop, IsConcise3 (T_seq i) :=
    hconv ((isOpen_isConcise3 a b c).mem_nhds hconc)
  have hev_le : ∀ᶠ i in atTop, minrank3 T ≤ minrank3 (T_seq i) := by
    by_contra hnot
    have hfreq : ∃ᶠ i in atTop, minrank3 (T_seq i) < minrank3 T := by
      simpa only [Filter.not_eventually, not_le] using hnot
    have hfreq2 : ∃ᶠ i in atTop, IsConcise3 (T_seq i) ∧ minrank3 (T_seq i) < minrank3 T :=
      (hfreq.and_eventually hopen_conc).mono fun _ h => ⟨h.2, h.1⟩
    have hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ m, IsConcise3 (T_seq (φ m)) ∧ minrank3 (T_seq (φ m)) < minrank3 T := by
      have hex : ∀ N : ℕ, ∃ n ≥ N,
          IsConcise3 (T_seq n) ∧ minrank3 (T_seq n) < minrank3 T :=
        fun N => Filter.frequently_atTop.mp hfreq2 N
      choose next hnext_ge hnext_P using hex
      let φ : ℕ → ℕ := Nat.rec (next 0) (fun m prev => next (prev + 1))
      have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun m => by
        change φ m < next (φ m + 1)
        have hle := hnext_ge (φ m + 1)
        omega
      have hP : ∀ m, IsConcise3 (T_seq (φ m)) ∧ minrank3 (T_seq (φ m)) < minrank3 T := by
        intro m
        induction m with
        | zero => exact hnext_P 0
        | succ m _ => exact hnext_P (φ m + 1)
      exact ⟨φ, hmono, hP⟩
    rcases hsub with ⟨φ, hφ_mono, hφ_P⟩
    have hγ : ∀ m, ∃ γ : Fin a → ℂ, γ ≠ 0 ∧
        (sliceComb1 (T_seq (φ m)) γ).rank < minrank3 T := by
      intro m
      have hconc_m := (hφ_P m).1
      rcases minrank3_mem_of_isConcise3 ha1 hconc_m with ⟨hpos_m, γ, hγ_rank⟩
      have hγ_ne : γ ≠ 0 := by
        intro h0; subst h0
        have hs0 : sliceComb1 (T_seq (φ m)) 0 = 0 := by ext j k; simp [sliceComb1_apply]
        rw [hs0, Matrix.rank_zero] at hγ_rank
        omega
      exact ⟨γ, hγ_ne, hγ_rank ▸ (hφ_P m).2⟩
    choose γ hγ_ne hγ_lt using hγ
    let βseq : ℕ → Fin a → ℂ := fun m => ((‖γ m‖⁻¹ : ℝ) : ℂ) • γ m
    have hβ_sphere : ∀ m, βseq m ∈ Metric.sphere (0 : Fin a → ℂ) 1 := by
      intro m
      rw [Metric.mem_sphere, dist_zero_right]
      simp only [βseq, norm_smul, Complex.norm_real, Real.norm_of_nonneg
        (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hγ_ne m))
    have hβ_rank : ∀ m, (sliceComb1 (T_seq (φ m)) (βseq m)).rank ≤ minrank3 T - 1 := by
      intro m
      have hzne : ((‖γ m‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hγ_ne m)))
      rw [show βseq m = ((‖γ m‖⁻¹ : ℝ) : ℂ) • γ m from rfl, sliceComb1_smul,
        rank_smul_eq_of_ne_zero hzne]
      have hlt := hγ_lt m
      omega
    rcases (isCompact_sphere (0 : Fin a → ℂ) 1).tendsto_subseq hβ_sphere with
      ⟨β, hβ_mem, ψ, hψ_mono, hψ_conv⟩
    have hβ_ne : β ≠ 0 := by
      rw [Metric.mem_sphere, dist_zero_right] at hβ_mem
      intro h0
      rw [h0, norm_zero] at hβ_mem
      norm_num at hβ_mem
    have hT_sub_conv : Tendsto (fun m => T_seq (φ (ψ m))) atTop (𝓝 T) :=
      hconv.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
    have hsc_conv : Tendsto (fun m => sliceComb1 (T_seq (φ (ψ m))) (βseq (ψ m)))
        atTop (𝓝 (sliceComb1 T β)) :=
      continuous_sliceComb1.continuousAt.tendsto.comp (hT_sub_conv.prodMk_nhds hψ_conv)
    have hcl_rank : IsClosed {M : Matrix (Fin b) (Fin c) ℂ | M.rank ≤ minrank3 T - 1} :=
      isClosed_rank_le (Fin b) (Fin c) (minrank3 T - 1)
    have hlim_rank : (sliceComb1 T β).rank ≤ minrank3 T - 1 :=
      hcl_rank.mem_of_tendsto hsc_conv (Eventually.of_forall fun m => hβ_rank (ψ m))
    have hsc_ne : sliceComb1 T β ≠ 0 :=
      fun h0 => hβ_ne ((sliceComb1_eq_zero_iff_of_isConcise3 hconc β).mp h0)
    have hr_pos : 0 < (sliceComb1 T β).rank := (rank_pos_iff_ne_zero _).mpr hsc_ne
    have hr_ge : minrank3 T ≤ (sliceComb1 T β).rank :=
      Nat.sInf_le ⟨hr_pos, β, rfl⟩
    omega
  refine Filter.le_liminf_of_le (u := fun i => minrank3 (T_seq i))
    (hf := ⟨b, fun a ha => ?_⟩) hev_le
  obtain ⟨i, hi1, hi2⟩ :=
    ((Filter.eventually_map.mp ha).and
      (Eventually.of_forall fun i => minrank3_le_height (T_seq i))).exists
  exact Nat.le_trans hi1 hi2

/-! ### Minrank of Polynomial Multiplication Tensors (Lemma 3.8) -/

/-- `minrank(P_{a, b}) = b` for all `a ≥ 1, b ≥ 1` (Lemma 3.8 of `arXiv:2503.22633`). -/
theorem lemma_minrank_polyMul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    minrank3 (polyMulTensor a b) = b := by
  have hlower : ∀ (β : Fin a → ℂ), β ≠ 0 →
      b ≤ (sliceComb1 (polyMulTensor a b) β).rank := by
    intro β hβ
    let supp := Finset.univ.filter (fun i : Fin a => β i ≠ 0)
    have hsupp_ne : supp.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      apply hβ
      ext i
      by_contra hi
      have hmem : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [h0] at hmem
      exact Finset.notMem_empty i hmem
    let i₀ : Fin a := supp.min' hsupp_ne
    have hi₀_ne : β i₀ ≠ 0 := (Finset.mem_filter.mp (supp.min'_mem hsupp_ne)).2
    have hi₀_min : ∀ i : Fin a, i.1 < i₀.1 → β i = 0 := by
      intro i hi
      by_contra hbi
      have hmem : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩
      have hle : i₀ ≤ i := Finset.min'_le supp i hmem
      exact absurd hi (not_lt.mpr hle)
    let κ : Fin b → Fin (a + b - 1) := fun j' => ⟨i₀.1 + j'.1, by omega⟩
    let S : Matrix (Fin b) (Fin b) ℂ := (sliceComb1 (polyMulTensor a b) β).submatrix id κ
    have hS_entry : ∀ j j' : Fin b,
        S j j' = ∑ i : Fin a, β i * (if i.1 + j.1 = i₀.1 + j'.1 then 1 else 0) :=
      fun j j' => rfl
    have htri : S.BlockTriangular id := by
      intro j j' hj
      change j'.1 < j.1 at hj
      rw [hS_entry]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases heq : i.1 + j.1 = i₀.1 + j'.1
      · have hilt : i.1 < i₀.1 := by omega
        simp [hi₀_min i hilt]
      · simp [heq]
    have hdiag : ∀ j : Fin b, S j j = β i₀ := by
      intro j
      rw [hS_entry, Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi
        simp only [mul_ite, mul_one, mul_zero]
        split_ifs with heq
        · exact absurd (Fin.ext (by omega : i.1 = i₀.1)) hi
        · rfl
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    have hdet : S.det = (β i₀) ^ b := by
      rw [htri.det_fintype]
      have hprod : (∏ x : Fin b, (S.toSquareBlock id x).det) = ∏ _ : Fin b, β i₀ := by
        refine Finset.prod_congr rfl fun x _ => ?_
        let _ : Unique {a : Fin b // id a = x} := ⟨⟨⟨x, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext ha⟩
        rw [Matrix.det_unique]
        exact hdiag x
      rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hS_det_ne : S.det ≠ 0 := by rw [hdet]; exact pow_ne_zero b hi₀_ne
    have hS_rank : S.rank = b := by
      have hmul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det_ne.isUnit
      have h1 : (1 : Matrix (Fin b) (Fin b) ℂ).rank ≤ S.rank := by
        rw [← hmul]
        exact Matrix.rank_mul_le_left S S⁻¹
      rw [Matrix.rank_one, Fintype.card_fin] at h1
      exact le_antisymm (by simpa using S.rank_le_width) h1
    have hsub_le : S.rank ≤ (sliceComb1 (polyMulTensor a b) β).rank := by
      let P : Matrix (Fin (a + b - 1)) (Fin b) ℂ :=
        Matrix.of fun k j' => if k = κ j' then 1 else 0
      have hSP : S = sliceComb1 (polyMulTensor a b) β * P := by
        ext j j'
        simp only [S, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, P, Matrix.of_apply]
        rw [Finset.sum_eq_single (κ j')]
        · simp
        · intro k _ hk; simp [hk]
        · intro hmem; exact absurd (Finset.mem_univ (κ j')) hmem
      rw [hSP]
      exact Matrix.rank_mul_le_left _ P
    omega
  refine le_antisymm ?_ ?_
  · let β₀ : Fin a → ℂ := Pi.single ⟨0, ha⟩ 1
    have hβ₀_ne : β₀ ≠ 0 := by
      intro h0
      have := congr_fun h0 ⟨0, ha⟩
      simp [β₀] at this
    have hge : b ≤ (sliceComb1 (polyMulTensor a b) β₀).rank := hlower β₀ hβ₀_ne
    have hle : (sliceComb1 (polyMulTensor a b) β₀).rank ≤ b := by
      simpa using (sliceComb1 (polyMulTensor a b) β₀).rank_le_height
    have heq : (sliceComb1 (polyMulTensor a b) β₀).rank = b := le_antisymm hle hge
    exact Nat.sInf_le ⟨hb, β₀, heq⟩
  · have hmem : 0 < minrank3 (polyMulTensor a b) ∨
        {r : ℕ | 0 < r ∧ ∃ β : Fin a → ℂ, (sliceComb1 (polyMulTensor a b) β).rank = r} = ∅ := by
      by_cases hne :
          {r : ℕ | 0 < r ∧ ∃ β : Fin a → ℂ, (sliceComb1 (polyMulTensor a b) β).rank = r}.Nonempty
      · exact Or.inl (Nat.sInf_mem hne).1
      · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp hne)
    let β₀ : Fin a → ℂ := Pi.single ⟨0, ha⟩ 1
    have hβ₀_ne : β₀ ≠ 0 := fun h0 => by
      have := congr_fun h0 ⟨0, ha⟩; simp [β₀] at this
    have hpos₀ : 0 < (sliceComb1 (polyMulTensor a b) β₀).rank :=
      lt_of_lt_of_le hb (hlower β₀ hβ₀_ne)
    have hne :
        {r : ℕ | 0 < r ∧ ∃ β : Fin a → ℂ, (sliceComb1 (polyMulTensor a b) β).rank = r}.Nonempty :=
      ⟨_, hpos₀, β₀, rfl⟩
    rcases Nat.sInf_mem hne with ⟨hpos_inf, β, hβ_rank⟩
    have hβ_ne : β ≠ 0 := by
      intro h0; subst h0
      have hs0 : sliceComb1 (polyMulTensor a b) 0 = 0 := by ext j k; simp [sliceComb1_apply]
      rw [hs0, Matrix.rank_zero] at hβ_rank
      omega
    change b ≤ sInf {r : ℕ | 0 < r ∧ ∃ β : Fin a → ℂ, (sliceComb1 (polyMulTensor a b) β).rank = r}
    rw [← hβ_rank]
    exact hlower β hβ_ne

/-! ### Minrank of Degenerations of Matrix Multiplication (Lemma 3.9) -/

private theorem rank_kron_id_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.of fun (jk : Fin n × Fin n) (k'i' : Fin n × Fin n) =>
      M jk.1 k'i'.2 * (if jk.2 = k'i'.1 then (1 : ℂ) else 0)).rank ≤ n * M.rank := by
  let K : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
    Matrix.of fun jk k'i' => M jk.1 k'i'.2 * (if jk.2 = k'i'.1 then 1 else 0)
  change K.rank ≤ n * M.rank
  let C : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ (Set.range M.col)
  have hC_fin : Module.finrank ℂ C = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
  let bC := Module.finBasis ℂ C
  let r₀ := Module.finrank ℂ C
  let gen : Fin r₀ × Fin n → (Fin n × Fin n → ℂ) := fun tk₀ jk =>
    if jk.2 = tk₀.2 then (bC tk₀.1 : Fin n → ℂ) jk.1 else 0
  have hsub : Submodule.span ℂ (Set.range K.col) ≤ Submodule.span ℂ (Set.range gen) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨k', i'⟩, rfl⟩
    have hcol_mem : M.col i' ∈ C := Submodule.subset_span ⟨i', rfl⟩
    let v : C := ⟨M.col i', hcol_mem⟩
    have hv : (M.col i') = ∑ t : Fin r₀, bC.repr v t • (bC t : Fin n → ℂ) := by
      have hrepr := congrArg Subtype.val (bC.sum_repr v).symm
      change M.col i' = (∑ t : Fin r₀, bC.repr v t • bC t : C).1 at hrepr
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hrepr
    have hKcol : K.col (k', i') = ∑ t : Fin r₀, bC.repr v t • gen (t, k') := by
      ext ⟨j, k⟩
      simp only [K, Matrix.col_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, gen]
      by_cases hkk' : k = k'
      · subst hkk'
        have hj := congr_fun hv j
        simpa [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
      · simp [hkk']
    rw [hKcol]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(t, k'),
      rfl⟩)
  rw [Matrix.rank_eq_finrank_span_cols]
  have _ : Module.Finite ℂ (Submodule.span ℂ (Set.range gen)) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range gen)
  have hfin_mono := Submodule.finrank_mono hsub
  have hspan_le : Module.finrank ℂ (Submodule.span ℂ (Set.range gen)) ≤
      Fintype.card (Fin r₀ × Fin n) :=
    (finrank_span_le_card (R := ℂ) (Set.range gen)).trans (by
      simpa [Set.toFinset_range] using (Finset.card_image_le (s := Finset.univ) (f := gen)))
  have hcard : Fintype.card (Fin r₀ × Fin n) = n * M.rank := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, show r₀ =
      M.rank from hC_fin]
  omega

private theorem minrank3_le_of_restrictsTo_matmul {n a b c : ℕ} (ha : 1 ≤ a)
    {S : Tensor3 a b c} (hconc : IsConcise3 S) (hres : RestrictsTo3 (matmulTensorSq n) S) :
    minrank3 S ≤ n * (n - Nat.sqrt (a - 1)) := by
  rcases hres with ⟨A, B, C, hABC⟩
  let M : Fin a → Matrix (Fin n) (Fin n) ℂ := fun l j i => A l (finProdFinEquiv (i, j))
  let B' : Matrix (Fin b) (Fin n × Fin n) ℂ := B.submatrix id finProdFinEquiv
  let C' : Matrix (Fin c) (Fin n × Fin n) ℂ := C.submatrix id finProdFinEquiv
  let K : (Fin a → ℂ) → Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := fun β =>
    Matrix.of fun jk k'i' =>
      (∑ l : Fin a, β l • M l) jk.1 k'i'.2 * (if jk.2 = k'i'.1 then (1 : ℂ) else 0)
  have hslice : ∀ β : Fin a → ℂ, sliceComb1 S β = B' * K β * C'ᵀ := by
    intro β
    ext j k
    rw [← hABC]
    simp only [sliceComb1_apply, map3_apply, matmulTensorSq_eq, matmulTensor3_apply]
    have hrhs : (B' * K β * C'ᵀ) j k =
        ∑ jk : Fin n × Fin n, ∑ k'i' : Fin n × Fin n,
          B' j jk * K β jk k'i' * C' k k'i' := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hrhs]
    calc
      (∑ l : Fin a, β l * ∑ ij : Fin (n * n), ∑ jk : Fin (n * n), ∑ ki : Fin (n * n),
          A l ij * B j jk * C k ki *
            (if (finProdFinEquiv.symm ij).2 = (finProdFinEquiv.symm jk).1 ∧
                (finProdFinEquiv.symm jk).2 = (finProdFinEquiv.symm ki).1 ∧
                (finProdFinEquiv.symm ki).2 = (finProdFinEquiv.symm ij).1 then 1 else 0))
          = ∑ jk : Fin n × Fin n, ∑ ki : Fin n × Fin n, ∑ ij : Fin n × Fin n,
              B' j jk * ((∑ l : Fin a, β l * A l (finProdFinEquiv ij)) *
                (if ij.2 = jk.1 ∧ jk.2 = ki.1 ∧ ki.2 = ij.1 then (1 : ℂ) else 0)) *
                C' k ki := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            have hs1 :
                (∑ ij : Fin (n * n), ∑ l : Fin a, ∑ jk : Fin (n * n), ∑ ki : Fin (n * n),
                  β l * (A l ij * B j jk * C k ki *
                    (if (finProdFinEquiv.symm ij).2 = (finProdFinEquiv.symm jk).1 ∧
                        (finProdFinEquiv.symm jk).2 = (finProdFinEquiv.symm ki).1 ∧
                        (finProdFinEquiv.symm ki).2 = (finProdFinEquiv.symm ij).1 then 1 else 0)))
                = ∑ jk : Fin (n * n), ∑ ki : Fin (n * n), ∑ ij : Fin (n * n),
                    B j jk * ((∑ l : Fin a, β l * A l ij) *
                      (if (finProdFinEquiv.symm ij).2 = (finProdFinEquiv.symm jk).1 ∧
                          (finProdFinEquiv.symm jk).2 = (finProdFinEquiv.symm ki).1 ∧
                          (finProdFinEquiv.symm ki).2 =
                            (finProdFinEquiv.symm ij).1 then 1 else 0)) *
                      C k ki := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              conv_lhs => arg 2; ext ij; rw [Finset.sum_comm]
              conv_lhs => arg 2; ext ij; arg 2; ext jk; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext jk; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun jk _ => Finset.sum_congr rfl fun ki _ =>
                Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl fun l _ => by ring
            rw [hs1]
            rw [← Equiv.sum_comp finProdFinEquiv]
            refine Finset.sum_congr rfl fun jk _ => ?_
            rw [← Equiv.sum_comp finProdFinEquiv]
            refine Finset.sum_congr rfl fun ki _ => ?_
            rw [← Equiv.sum_comp finProdFinEquiv]
            refine Finset.sum_congr rfl fun ij _ => ?_
            simp [B', C']
      _ = ∑ jk : Fin n × Fin n, ∑ ki : Fin n × Fin n,
            B' j jk * K β jk ki * C' k ki := by
          refine Finset.sum_congr rfl fun jk _ => Finset.sum_congr rfl fun ki _ => ?_
          rw [Finset.sum_eq_single (ki.2, jk.1)]
          · have hsumM : (∑ l : Fin a, β l • M l) jk.1 ki.2 =
                ∑ l : Fin a, β l * A l (finProdFinEquiv (ki.2, jk.1)) := by
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
              rfl
            simp only [K, Matrix.of_apply, hsumM]
            by_cases hjk : jk.2 = ki.1 <;> simp [hjk, mul_assoc]
          · intro ij _ hij
            have hne : ¬ (ij.2 = jk.1 ∧ jk.2 = ki.1 ∧ ki.2 = ij.1) := by
              intro ⟨h1, _, h2⟩
              exact hij (Prod.ext h2.symm h1)
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hM_indep : LinearIndependent ℂ M := by
    rw [Fintype.linearIndependent_iff]
    intro β hβ
    have hK0 : K β = 0 := by
      ext jk k'i'
      simp only [K, Matrix.of_apply, hβ, Matrix.zero_apply, zero_mul]
    have hsc0 : sliceComb1 S β = 0 := by rw [hslice β, hK0, Matrix.mul_zero, Matrix.zero_mul]
    intro i
    exact congr_fun ((sliceComb1_eq_zero_iff_of_isConcise3 hconc β).mp hsc0) i
  let V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) := Submodule.span ℂ (Set.range M)
  have hV_fin : Module.finrank ℂ V = a := by
    rw [finrank_span_eq_card hM_indep, Fintype.card_fin]
  have hd : 1 ≤ Module.finrank ℂ V := by omega
  rcases lemma_smallest_rank_in_matrix_subspace V hd with ⟨M₀, hM₀_mem, hM₀_ne, hM₀_rank⟩
  rw [hV_fin] at hM₀_rank
  have hM₀_span : ∃ β : Fin a → ℂ, ∑ l : Fin a, β l • M l = M₀ := by
    let bV := Module.Basis.span hM_indep
    refine ⟨fun l => bV.repr ⟨M₀, hM₀_mem⟩ l, ?_⟩
    have hs := congrArg Subtype.val (bV.sum_repr ⟨M₀, hM₀_mem⟩)
    simpa [bV, Module.Basis.span_apply] using hs
  rcases hM₀_span with ⟨β, hβ⟩
  have hβ_ne : β ≠ 0 := by
    intro h0; subst h0
    have hz : ∑ l : Fin a, ((0 : Fin a → ℂ) l) • M l = 0 := by simp
    rw [hz] at hβ
    exact hM₀_ne hβ.symm
  have hsc_ne : sliceComb1 S β ≠ 0 :=
    fun h0 => hβ_ne ((sliceComb1_eq_zero_iff_of_isConcise3 hconc β).mp h0)
  have hsc_pos : 0 < (sliceComb1 S β).rank := (rank_pos_iff_ne_zero _).mpr hsc_ne
  have hmin_le : minrank3 S ≤ (sliceComb1 S β).rank := Nat.sInf_le ⟨hsc_pos, β, rfl⟩
  have hK_eq : K β = Matrix.of fun jk k'i' : Fin n × Fin n =>
      M₀ jk.1 k'i'.2 * (if jk.2 = k'i'.1 then (1 : ℂ) else 0) := by
    dsimp only [K]
    rw [hβ]
  have hrank_K : (K β).rank ≤ n * M₀.rank := by
    rw [hK_eq]
    exact rank_kron_id_le M₀
  have hrank_sc : (sliceComb1 S β).rank ≤ (K β).rank := by
    rw [hslice β]
    exact (Matrix.rank_mul_le_left (B' * K β) C'ᵀ).trans (Matrix.rank_mul_le_right B' (K β))
  exact hmin_le.trans (hrank_sc.trans (hrank_K.trans (Nat.mul_le_mul_left n hM₀_rank)))

/-- Upper bound on the minrank of any concise degeneration of matrix multiplication
(Lemma 3.9 of `arXiv:2503.22633`). -/
theorem lemma_minrank_degeneration_matmul {n a b c : ℕ} (ha : 1 ≤ a) {T : Tensor3 a b c}
    (hconc : IsConcise3 T) (hdeg : DegeneratesTo3 (matmulTensorSq n) T) :
    minrank3 T ≤ n * (n - Nat.sqrt (a - 1)) := by
  rcases mem_closure_iff_seq_limit.mp hdeg with ⟨T_seq, hT_mem, hT_conv⟩
  have hconc_ev : ∀ᶠ i in atTop, IsConcise3 (T_seq i) :=
    hT_conv ((isOpen_isConcise3 a b c).mem_nhds hconc)
  have hr_ev : ∀ᶠ i in atTop, minrank3 (T_seq i) ≤ n * (n - Nat.sqrt (a - 1)) :=
    hconc_ev.mono fun i hi => minrank3_le_of_restrictsTo_matmul ha hi (hT_mem i)
  have hmono := lemma_minrank_monotonicity hT_conv hconc
  have hlim_le : Filter.liminf (fun i => minrank3 (T_seq i)) atTop ≤
      n * (n - Nat.sqrt (a - 1)) :=
    Filter.liminf_le_of_frequently_le hr_ev.frequently
  exact hmono.trans hlim_le

/-! ### Moment Polytope Separation and Non-Maximality (Theorems 1.3/3.1 & Corollary 1.4) -/

private theorem equiv3_pencil_polyMul (c : ℕ) (hc : 2 ≤ c) :
    Equiv3 (pencilTensor c) (polyMulTensor 2 (c - 1)) := by
  have heq : 2 + (c - 1) - 1 = c := by omega
  let C₁ : Matrix (Fin (2 + (c - 1) - 1)) (Fin c) ℂ :=
    Matrix.of fun k k' => if k.1 = k'.1 then 1 else 0
  let C₂ : Matrix (Fin c) (Fin (2 + (c - 1) - 1)) ℂ :=
    Matrix.of fun k k' => if k.1 = k'.1 then 1 else 0
  refine ⟨⟨1, 1, C₁, ?_⟩, ⟨1, 1, C₂, ?_⟩⟩
  · ext i j k
    simp only [map3_apply, Matrix.one_apply, C₁, Matrix.of_apply, pencilTensor_apply,
      polyMulTensor_apply]
    rw [Finset.sum_eq_single i (fun _ _ hi => by simp [hi.symm]) (by simp),
      Finset.sum_eq_single j (fun _ _ hj => by simp [hj.symm]) (by simp),
      Finset.sum_eq_single ⟨k.1, by omega⟩]
    · simp
    · intro k' _ hk'
      have hne : k.1 ≠ k'.1 := fun h => hk' (Fin.ext h.symm)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · ext i j k
    simp only [map3_apply, Matrix.one_apply, C₂, Matrix.of_apply, pencilTensor_apply,
      polyMulTensor_apply]
    rw [Finset.sum_eq_single i (fun _ _ hi => by simp [hi.symm]) (by simp),
      Finset.sum_eq_single j (fun _ _ hj => by simp [hj.symm]) (by simp),
      Finset.sum_eq_single ⟨k.1, by omega⟩]
    · simp
    · intro k' _ hk'
      have hne : k.1 ≠ k'.1 := fun h => hk' (Fin.ext h.symm)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem restrictsTo3_unit_pencil (c : ℕ) (hc : 2 ≤ c) :
    RestrictsTo3 (unitTensor3 c) (pencilTensor c) := by
  have heq : 2 + (c - 1) - 1 = c := by omega
  let A : Matrix (Fin (2 + (c - 1) - 1)) (Fin c) ℂ :=
    Matrix.of fun r r' => if r.1 = r'.1 then 1 else 0
  have hU : RestrictsTo3 (unitTensor3 c) (unitTensor3 (2 + (c - 1) - 1)) := by
    refine ⟨A, A, A, ?_⟩
    ext i j k
    simp only [map3_apply, unitTensor3_apply, A, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨i.1, by omega⟩]
    · rw [Finset.sum_eq_single ⟨j.1, by omega⟩]
      · rw [Finset.sum_eq_single ⟨k.1, by omega⟩]
        · simp [Fin.ext_iff]
        · intro k' _ hk'; simp [show k.1 ≠ k'.1 from fun h => hk' (Fin.ext h.symm)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun _ _ => ?_
        simp [show j.1 ≠ j'.1 from fun h => hj' (Fin.ext h.symm)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      simp [show i.1 ≠ i'.1 from fun h => hi' (Fin.ext h.symm)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  exact (hU.trans (lemma_unit_restricts_polyMul 2 (c - 1))).trans
    (equiv3_pencil_polyMul c hc).2

theorem isConcise3_polyMul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsConcise3 (polyMulTensor a b) := by
  refine ⟨?_, ?_, ?_⟩
  · have hle : (flattening1 (polyMulTensor a b)).rank ≤ a := by
      simpa using (flattening1 (polyMulTensor a b)).rank_le_card_width
    refine le_antisymm hle ?_
    have hinj : Function.Injective (flattening1 (polyMulTensor a b)).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro β hβ
      ext i
      have h0 : (flattening1 (polyMulTensor a b) *ᵥ β) (⟨0, hb⟩, ⟨i.1, by omega⟩) = 0 :=
        congr_fun hβ (⟨0, hb⟩, ⟨i.1, by omega⟩)
      simp only [Matrix.mulVec, dotProduct, flattening1_apply, polyMulTensor_apply, add_zero] at h0
      rw [Finset.sum_eq_single i] at h0
      · simpa using h0
      · intro i' _ hi'
        have hne : i'.1 ≠ i.1 := fun h => hi' (Fin.ext h)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hker : Module.finrank ℂ (LinearMap.ker (flattening1 (polyMulTensor a b)).mulVecLin) =
      0 := by
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
    have hsum := LinearMap.finrank_range_add_finrank_ker (flattening1 (polyMulTensor a b)).mulVecLin
    rw [hker, add_zero, Module.finrank_fin_fun] at hsum
    exact hsum.ge
  · have hle : (flattening2 (polyMulTensor a b)).rank ≤ b := by
      simpa using (flattening2 (polyMulTensor a b)).rank_le_card_width
    refine le_antisymm hle ?_
    have hinj : Function.Injective (flattening2 (polyMulTensor a b)).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro γ hγ
      ext j
      have h0 : (flattening2 (polyMulTensor a b) *ᵥ γ) (⟨0, ha⟩, ⟨j.1, by omega⟩) = 0 :=
        congr_fun hγ (⟨0, ha⟩, ⟨j.1, by omega⟩)
      simp only [Matrix.mulVec, dotProduct, flattening2_apply, polyMulTensor_apply, zero_add] at h0
      rw [Finset.sum_eq_single j] at h0
      · simpa using h0
      · intro j' _ hj'
        have hne : j'.1 ≠ j.1 := fun h => hj' (Fin.ext h)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    have hker : Module.finrank ℂ (LinearMap.ker (flattening2 (polyMulTensor a b)).mulVecLin) =
      0 := by
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
    have hsum := LinearMap.finrank_range_add_finrank_ker (flattening2 (polyMulTensor a b)).mulVecLin
    rw [hker, add_zero, Module.finrank_fin_fun] at hsum
    exact hsum.ge
  · have hle : (flattening3 (polyMulTensor a b)).rank ≤ a + b - 1 := by
      simpa using (flattening3 (polyMulTensor a b)).rank_le_card_width
    refine le_antisymm hle ?_
    have hinj : Function.Injective (flattening3 (polyMulTensor a b)).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro δ hδ
      ext k
      have hk_case : k.1 < a ∨ a ≤ k.1 := lt_or_ge k.1 a
      rcases hk_case with hklt | hkge
      · have h0 : (flattening3 (polyMulTensor a b) *ᵥ δ) (⟨k.1, hklt⟩, ⟨0, hb⟩) = 0 :=
          congr_fun hδ (⟨k.1, hklt⟩, ⟨0, hb⟩)
        simp only [Matrix.mulVec, dotProduct, flattening3_apply, polyMulTensor_apply,
          add_zero] at h0
        rw [Finset.sum_eq_single k] at h0
        · simpa using h0
        · intro k' _ hk'
          have hne : k.1 ≠ k'.1 := fun h => hk' (Fin.ext h.symm)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ k) hm
      · have h0 : (flattening3 (polyMulTensor a b) *ᵥ δ)
            (⟨a - 1, by omega⟩, ⟨k.1 - (a - 1), by omega⟩) = 0 :=
          congr_fun hδ (⟨a - 1, by omega⟩, ⟨k.1 - (a - 1), by omega⟩)
        simp only [Matrix.mulVec, dotProduct, flattening3_apply, polyMulTensor_apply] at h0
        rw [Finset.sum_eq_single k] at h0
        · have heq : (a - 1) + (k.1 - (a - 1)) = k.1 := by omega
          simpa [heq] using h0
        · intro k' _ hk'
          have hne : (a - 1) + (k.1 - (a - 1)) ≠ k'.1 := by omega
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ k) hm
    have hker : Module.finrank ℂ (LinearMap.ker (flattening3 (polyMulTensor a b)).mulVecLin) =
      0 := by
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
    have hsum := LinearMap.finrank_range_add_finrank_ker (flattening3 (polyMulTensor a b)).mulVecLin
    rw [hker, add_zero, Module.finrank_fin_fun] at hsum
    exact hsum.ge

theorem padPoint3_padPoint3 {a b c a' b' c' a'' b'' c'' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c')
    (p : (Fin a → ℝ) × (Fin b → ℝ) × (Fin c → ℝ)) :
    padPoint3 a'' b'' c'' (padPoint3 a' b' c' p) = padPoint3 a'' b'' c'' p := by
  have hpv : ∀ {m m' m'' : ℕ} (hm : m ≤ m') (v : Fin m → ℝ),
      padVec m'' (padVec m' v) = padVec m'' v := by
    intro m m' m'' hm v
    ext i
    by_cases h1 : i.1 < m <;> by_cases h2 : i.1 < m'
    · simp [padVec_apply, h1, h2]
    · exact absurd (Nat.lt_of_lt_of_le h1 hm) h2
    · simp [padVec_apply, h1, h2]
    · simp [padVec_apply, h1, h2]
  exact Prod.ext (hpv ha p.1) (Prod.ext (hpv hb p.2.1) (hpv hc p.2.2))

theorem padPoint3_self {a b c : ℕ} (p : (Fin a → ℝ) × (Fin b → ℝ) × (Fin c → ℝ)) :
    padPoint3 a b c p = p := by
  have h : ∀ {m : ℕ} (v : Fin m → ℝ), padVec m v = v := fun v => by
    ext i; simp [padVec_apply, i.isLt]
  exact Prod.ext (h p.1) (Prod.ext (h p.2.1) (h p.2.2))

theorem momentPolytope3_subset_kroneckerPolytope3 {a b c : ℕ} (T : Tensor3 a b c) :
    momentPolytope3 T ⊆ kroneckerPolytope3 a b c :=
  fun _ ⟨S, _, hSne, hsp⟩ => ⟨S, Set.mem_univ S, hSne, hsp⟩

/-- Separation between moment polytopes of unit tensors and matrix multiplication tensors
(Theorem 1.3 / Theorem 3.1 of `arXiv:2503.22633`). -/
theorem theorem_matrix_multiplication {n c : ℕ} (hn : 1 ≤ n)
    (hc_lo : n * n - n + 1 < c) (hc_hi : c ≤ n * n) :
    let p_c := (uniformVec 2, uniformVec (c - 1), uniformVec c)
    padPoint3 c c c p_c ∈ momentPolytope3 (unitTensor3 c) ∧
    padPoint3 (n * n) (n * n) (n * n) p_c ∉ momentPolytope3 (matmulTensorSq n) ∧
    ¬ (padPoint3 (n * n) (n * n) (n * n) '' momentPolytope3 (unitTensor3 c) ⊆
      momentPolytope3 (matmulTensorSq n)) := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1; omega
  have h2n : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn2
  have hc4 : 4 ≤ c := by omega
  have hc2 : 2 ≤ c := by omega
  let p_c := (uniformVec 2, uniformVec (c - 1), uniformVec c)
  have hp_in_unit : padPoint3 c c c p_c ∈ momentPolytope3 (unitTensor3 c) := by
    have hss : IsSLSemistable3 (pencilTensor c) :=
      (corollary_P_c_all_semistable hc2 (pencilTensor c)).mp (self_mem_glOrbit3 _)
    have hp_Pc : p_c ∈ momentPolytope3 (pencilTensor c) :=
      (theorem_uniform_marginals (pencilTensor c)).mp hss
    have hmono := proposition_degeneration_monotone (a := c) (b := c) (c := c)
      (a' := 2) (b' := c - 1) (c' := c) hc2 (by omega) le_rfl
      (.of_restrictsTo3 (restrictsTo3_unit_pencil c hc2))
    exact hmono ⟨p_c, hp_Pc, rfl⟩
  have hp_not_mm : padPoint3 (n * n) (n * n) (n * n) p_c ∉ momentPolytope3 (matmulTensorSq n) := by
    intro hmem
    have hres_ex := ((lemma_tensor_semistability (a := 2) (b := c - 1) (c := c)
      (a' := n * n) (b' := n * n) (c' := n * n)
      (by omega) (by omega) hc_hi (matmulTensorSq n)).1).mp hmem
    rcases hres_ex with ⟨S, hS_ss, hS_res⟩
    have hS_orb : S ∈ glOrbit3 (pencilTensor c) :=
      (corollary_P_c_all_semistable hc2 S).mpr hS_ss
    rcases hS_orb with ⟨g, rfl⟩
    have hPc_res : RestrictsTo3 (glAction3 g (pencilTensor c)) (pencilTensor c) :=
      ⟨g.1⁻¹.1, g.2.1⁻¹.1, g.2.2⁻¹.1, by
        have h1 : map3 g.1⁻¹.1 g.2.1⁻¹.1 g.2.2⁻¹.1 (glAction3 g (pencilTensor c)) =
            glAction3 (g.1⁻¹, g.2.1⁻¹, g.2.2⁻¹) (glAction3 g (pencilTensor c)) := rfl
        rw [h1, ← glAction3_mul, show (g.1⁻¹, g.2.1⁻¹, g.2.2⁻¹) * g = 1 from inv_mul_cancel g,
          glAction3_one]⟩
    have hdeg_poly : DegeneratesTo3 (matmulTensorSq n) (polyMulTensor 2 (c - 1)) :=
      .of_restrictsTo3 ((hS_res.trans hPc_res).trans (equiv3_pencil_polyMul c hc2).1)
    have hbound := lemma_minrank_degeneration_matmul (ha := by omega)
      (isConcise3_polyMul (a := 2) (b := c - 1) (by omega) (by omega)) hdeg_poly
    have hmr := lemma_minrank_polyMul (a := 2) (b := c - 1) (by omega) (by omega)
    rw [hmr] at hbound
    simp only [show 2 - 1 = 1 by rfl, Nat.sqrt_one] at hbound
    have hc_le : c - 1 ≤ n * n - n := by
      have : n * (n - 1) = n * n - n := by rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    omega
  refine ⟨hp_in_unit, hp_not_mm, fun hsub => hp_not_mm ?_⟩
  have heq : padPoint3 (n * n) (n * n) (n * n) (padPoint3 c c c p_c) =
      padPoint3 (n * n) (n * n) (n * n) p_c :=
    padPoint3_padPoint3 hc2 (by omega) le_rfl p_c
  rw [← heq]
  exact hsub ⟨_, hp_in_unit, rfl⟩

/-- Unpadded `c = n^2` version of Theorem 1.3 / 3.1: `Δ(U_{n^2}) ⊈ Δ(MM_n)` for `n ≥ 2`. -/
theorem theorem_matrix_multiplication_sq {n : ℕ} (hn : 2 ≤ n) :
    ¬ (momentPolytope3 (unitTensor3 (n * n)) ⊆ momentPolytope3 (matmulTensorSq n)) := by
  have h2n : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
  have hc_lo : n * n - n + 1 < n * n := by omega
  have h := (theorem_matrix_multiplication (by omega : 1 ≤ n) hc_lo le_rfl).2.2
  intro hsub
  apply h
  rintro _ ⟨q, hq, rfl⟩
  rw [padPoint3_self]
  exact hsub hq

/-- Non-maximality of the matrix multiplication moment polytope (Corollary 1.4 of
`arXiv:2503.22633`). -/
theorem corollary_matmul_polytope_not_maximal {n : ℕ} (hn : 2 ≤ n) :
    momentPolytope3 (matmulTensorSq n) ⊂ kroneckerPolytope3 (n * n) (n * n) (n * n) ∧
    momentPolytope3 (matmulTensorSq n) ≠ kroneckerPolytope3 (n * n) (n * n) (n * n) := by
  have hsub := momentPolytope3_subset_kroneckerPolytope3 (matmulTensorSq n)
  have hne : momentPolytope3 (matmulTensorSq n) ≠ kroneckerPolytope3 (n * n) (n * n) (n * n) := by
    intro heq
    apply theorem_matrix_multiplication_sq hn
    rw [heq]
    exact momentPolytope3_subset_kroneckerPolytope3 (unitTensor3 (n * n))
  exact ⟨ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩, hne⟩

/-- `S_3`-permuted separation for `unitTensor3 c` and `matmulTensorSq n`:
any permutation of the three components of `(u_2, u_{c-1}, u_c)` lies in `Δ(U_c)` and outside
`Δ(MM_n)`. -/
theorem theorem_matrix_multiplication_perm {n c : ℕ} (hn : 1 ≤ n)
    (hc_lo : n * n - n + 1 < c) (hc_hi : c ≤ n * n) :
    let u2 := padVec c (uniformVec 2)
    let uc1 := padVec c (uniformVec (c - 1))
    let uc := padVec c (uniformVec c)
    let v2 := padVec (n * n) (uniformVec 2)
    let vc1 := padVec (n * n) (uniformVec (c - 1))
    let vc := padVec (n * n) (uniformVec c)
    ((u2, uc1, uc) ∈ momentPolytope3 (unitTensor3 c) ∧
     (u2, uc, uc1) ∈ momentPolytope3 (unitTensor3 c) ∧
     (uc1, u2, uc) ∈ momentPolytope3 (unitTensor3 c) ∧
     (uc1, uc, u2) ∈ momentPolytope3 (unitTensor3 c) ∧
     (uc, u2, uc1) ∈ momentPolytope3 (unitTensor3 c) ∧
     (uc, uc1, u2) ∈ momentPolytope3 (unitTensor3 c)) ∧
    ((v2, vc1, vc) ∉ momentPolytope3 (matmulTensorSq n) ∧
     (v2, vc, vc1) ∉ momentPolytope3 (matmulTensorSq n) ∧
     (vc1, v2, vc) ∉ momentPolytope3 (matmulTensorSq n) ∧
     (vc1, vc, v2) ∉ momentPolytope3 (matmulTensorSq n) ∧
     (vc, v2, vc1) ∉ momentPolytope3 (matmulTensorSq n) ∧
     (vc, vc1, v2) ∉ momentPolytope3 (matmulTensorSq n)) := by
  have hmain := theorem_matrix_multiplication hn hc_lo hc_hi
  have hpU : padPoint3 c c c (uniformVec 2, uniformVec (c - 1), uniformVec c) ∈
      momentPolytope3 (unitTensor3 c) := hmain.1
  have hpM : padPoint3 (n * n) (n * n) (n * n) (uniformVec 2, uniformVec (c - 1), uniformVec c) ∉
      momentPolytope3 (matmulTensorSq n) := hmain.2.1
  have hswap12 : ∀ {m : ℕ} {T : Tensor3 m m m} {p₁ p₂ p₃ : Fin m → ℝ},
      (∀ i j k, T i j k = T j i k) →
      (p₁, p₂, p₃) ∈ momentPolytope3 T → (p₂, p₁, p₃) ∈ momentPolytope3 T := by
    intro m T p₁ p₂ p₃ hsym ⟨S, hS_mem, hS_ne, hsp⟩
    let swapT : Tensor3 m m m → Tensor3 m m m := fun R i j k => R j i k
    have hcont : Continuous swapT := by unfold swapT; fun_prop
    have hmem : swapT S ∈ closure (glOrbit3 T) := by
      have himg := image_closure_subset_closure_image hcont ⟨S, hS_mem, rfl⟩
      refine closure_mono ?_ himg
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      refine ⟨(g.2.1, g.1, g.2.2), ?_⟩
      ext i j k
      simp only [swapT, glAction3_apply, map3_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => ?_
      rw [hsym]; ring
    have hne : swapT S ≠ 0 :=
      fun h0 => hS_ne (by ext i j k; exact congr_fun (congr_fun (congr_fun h0 j) i) k)
    have hspec : specMoment3 (swapT S) = (p₂, p₁, p₃) := by
      have hnorm : normSq3 (swapT S) = normSq3 S := by
        rw [normSq3_eq, normSq3_eq]; dsimp only [swapT]; rw [Finset.sum_comm]
      have hm1 : momentMarginal1 (swapT S) = momentMarginal2 S := by
        ext j j'
        simp [momentMarginal1_eq, momentMarginal2_eq, hnorm, flattening1_apply, flattening2_apply,
          swapT, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      have hm2 : momentMarginal2 (swapT S) = momentMarginal1 S := by
        ext i i'
        simp [momentMarginal1_eq, momentMarginal2_eq, hnorm, flattening1_apply, flattening2_apply,
          swapT, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      have hm3 : momentMarginal3 (swapT S) = momentMarginal3 S := by
        ext k k'
        simp only [momentMarginal3_eq, hnorm, flattening3_apply, swapT, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
        congr 1; exact Finset.sum_comm
      have hsp1 := congrArg Prod.fst hsp
      have hsp2 := congrArg (fun x => x.2.1) hsp
      have hsp3 := congrArg (fun x => x.2.2) hsp
      exact Prod.ext
        ((specHerm_congr (momentMarginal1_isHermitian _)
          (momentMarginal2_isHermitian _) hm1).trans hsp2)
        (Prod.ext
          ((specHerm_congr (momentMarginal2_isHermitian _)
            (momentMarginal1_isHermitian _) hm2).trans hsp1)
          ((specHerm_congr (momentMarginal3_isHermitian _)
            (momentMarginal3_isHermitian _) hm3).trans hsp3))
    exact ⟨swapT S, hmem, hne, hspec⟩
  have hcyc : ∀ {m : ℕ} {T : Tensor3 m m m} {p₁ p₂ p₃ : Fin m → ℝ},
      (∀ i j k, T i j k = T j k i) →
      (p₁, p₂, p₃) ∈ momentPolytope3 T → (p₃, p₁, p₂) ∈ momentPolytope3 T := by
    intro m T p₁ p₂ p₃ hsym ⟨S, hS_mem, hS_ne, hsp⟩
    let cycT : Tensor3 m m m → Tensor3 m m m := fun R i j k => R j k i
    have hcont : Continuous cycT := by unfold cycT; fun_prop
    have hmem : cycT S ∈ closure (glOrbit3 T) := by
      have himg := image_closure_subset_closure_image hcont ⟨S, hS_mem, rfl⟩
      refine closure_mono ?_ himg
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      refine ⟨(g.2.2, g.1, g.2.1), ?_⟩
      ext i j k
      simp only [cycT, glAction3_apply, map3_apply]
      have hswap_inner :
          (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
            g.1.1 j a * g.2.1.1 k b * g.2.2.1 i c * T a b c) =
          ∑ a : Fin m, ∑ c : Fin m, ∑ b : Fin m,
            g.1.1 j a * g.2.1.1 k b * g.2.2.1 i c * T a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap_inner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      rw [hsym a c b]; ring
    have hne : cycT S ≠ 0 :=
      fun h0 => hS_ne (by ext i j k; exact congr_fun (congr_fun (congr_fun h0 k) i) j)
    have hspec : specMoment3 (cycT S) = (p₃, p₁, p₂) := by
      have hnorm : normSq3 (cycT S) = normSq3 S := by
        rw [normSq3_eq, normSq3_eq]; dsimp only [cycT]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have hm1 : momentMarginal1 (cycT S) = momentMarginal3 S := by
        ext k k'
        simp only [momentMarginal1_eq, momentMarginal3_eq, hnorm, flattening1_apply,
          flattening3_apply, cycT, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type]
      have hm2 : momentMarginal2 (cycT S) = momentMarginal1 S := by
        ext i i'
        simp only [momentMarginal2_eq, momentMarginal1_eq, hnorm, flattening2_apply,
          flattening1_apply, cycT, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type]
        congr 1; exact Finset.sum_comm
      have hm3 : momentMarginal3 (cycT S) = momentMarginal2 S := by
        ext j j'
        simp only [momentMarginal3_eq, momentMarginal2_eq, hnorm, flattening3_apply,
          flattening2_apply, cycT, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type]
        congr 1; exact Finset.sum_comm
      have hsp1 := congrArg Prod.fst hsp
      have hsp2 := congrArg (fun x => x.2.1) hsp
      have hsp3 := congrArg (fun x => x.2.2) hsp
      exact Prod.ext
        ((specHerm_congr (momentMarginal1_isHermitian _)
          (momentMarginal3_isHermitian _) hm1).trans hsp3)
        (Prod.ext
          ((specHerm_congr (momentMarginal2_isHermitian _)
            (momentMarginal1_isHermitian _) hm2).trans hsp1)
          ((specHerm_congr (momentMarginal3_isHermitian _)
            (momentMarginal2_isHermitian _) hm3).trans hsp2))
    exact ⟨cycT S, hmem, hne, hspec⟩
  have hunit_swap : ∀ i j k : Fin c, unitTensor3 c i j k = unitTensor3 c j i k := fun i j k => by
    by_cases hij : i = j <;> by_cases hjk : j = k <;> by_cases hik : i = k <;>
      simp [unitTensor3_apply, hij, hjk, hik, eq_comm]
  have hunit_cyc : ∀ i j k : Fin c, unitTensor3 c i j k = unitTensor3 c j k i := fun i j k => by
    simp only [unitTensor3_apply]
    congr 1
    exact propext ⟨fun ⟨h1, h2⟩ => ⟨h2, (h1.trans h2).symm⟩,
      fun ⟨h1, h2⟩ => ⟨(h1.trans h2).symm, h1⟩⟩
  have hmm_cyc : ∀ i j k : Fin (n * n), matmulTensorSq n i j k = matmulTensorSq n j k i :=
    fun i j k => by
    simp only [matmulTensorSq_eq, matmulTensor3_apply]
    congr 1
    exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩, fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩⟩
  have hmm_cyc2 : ∀ {p₁ p₂ p₃ : Fin (n * n) → ℝ},
      (p₁, p₂, p₃) ∈ momentPolytope3 (matmulTensorSq n) →
      (p₃, p₁, p₂) ∈ momentPolytope3 (matmulTensorSq n) := fun hp => hcyc hmm_cyc hp
  have hmm_swap12 : ∀ {p₁ p₂ p₃ : Fin (n * n) → ℝ},
      (p₁, p₂, p₃) ∈ momentPolytope3 (matmulTensorSq n) →
      (p₂, p₁, p₃) ∈ momentPolytope3 (matmulTensorSq n) := by
    let sw : Equiv.Perm (Fin (n * n)) :=
      (finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).trans finProdFinEquiv
    have hsw_inv : ∀ x, sw (sw x) = x := fun x => by
      simp only [sw, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply,
        Prod.swap_swap, Equiv.apply_symm_apply]
    let P : Matrix (Fin (n * n)) (Fin (n * n)) ℂ := Matrix.of fun i j => if i = sw j then 1 else 0
    have hP_unit : Pᴴ * P = 1 := by
      ext i j
      simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (sw i)]
      · simp [sw.injective.eq_iff]
      · intro k _ hk; simp [hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hP_det : P.det ≠ 0 := by
      intro h0
      have h := congrArg Matrix.det hP_unit
      rw [Matrix.det_mul, Matrix.det_conjTranspose, h0, star_zero, zero_mul, Matrix.det_one] at h
      exact zero_ne_one h
    have hmul_P : ∀ (M : Matrix (Fin (n * n)) (Fin (n * n)) ℂ) r c, (M * P) r c = M r (sw c) := by
      intro M r c
      simp only [Matrix.mul_apply, P, Matrix.of_apply]
      rw [Finset.sum_eq_single (sw c)]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hMM_sw : ∀ i j k : Fin (n * n),
        matmulTensorSq n i j k = matmulTensorSq n (sw j) (sw i) (sw k) := by
      intro i j k
      simp only [matmulTensorSq_eq, matmulTensor3_apply, sw, Equiv.trans_apply,
        Equiv.prodComm_apply, Equiv.symm_apply_apply, Prod.fst_swap, Prod.snd_swap]
      congr 1
      exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3.symm, h2.symm⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3.symm, h2.symm⟩⟩
    intro p₁ p₂ p₃ ⟨S, hS_mem, hS_ne, hsp⟩
    let swapS : Tensor3 (n * n) (n * n) (n * n) → Tensor3 (n * n) (n * n) (n * n) :=
      fun R i j k => R j i k
    have hcont_sw : Continuous swapS := by unfold swapS; fun_prop
    have hS_sw : swapS S ∈ closure (glOrbit3 (matmulTensorSq n)) := by
      have himg := image_closure_subset_closure_image hcont_sw ⟨S, hS_mem, rfl⟩
      refine closure_mono ?_ himg
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      let Pgl := Matrix.GeneralLinearGroup.mkOfDetNeZero P hP_det
      have hPgl : (Pgl : Matrix (Fin (n * n)) (Fin (n * n)) ℂ) = P := rfl
      refine ⟨(g.2.1 * Pgl, g.1 * Pgl, g.2.2 * Pgl), ?_⟩
      ext i j k
      simp only [swapS, glAction3_apply, map3_apply, Matrix.GeneralLinearGroup.coe_mul, hPgl,
        hmul_P]
      calc
        ∑ i' : Fin (n * n), ∑ j' : Fin (n * n), ∑ k' : Fin (n * n),
            g.2.1.1 i (sw i') * g.1.1 j (sw j') * g.2.2.1 k (sw k') * matmulTensorSq n i' j' k'
            = ∑ i' : Fin (n * n), ∑ j' : Fin (n * n), ∑ k' : Fin (n * n),
                g.1.1 j (sw j') * g.2.1.1 i (sw i') * g.2.2.1 k (sw k') *
                  matmulTensorSq n (sw j') (sw i') (sw k') := by
              refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ =>
                Finset.sum_congr rfl fun k' _ => ?_
              rw [hMM_sw i' j' k']; ring
        _ = ∑ x : Fin (n * n), ∑ y : Fin (n * n), ∑ z : Fin (n * n),
              g.1.1 j y * g.2.1.1 i x * g.2.2.1 k z * matmulTensorSq n y x z := by
            rw [← Equiv.sum_comp sw]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Equiv.sum_comp sw]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Equiv.sum_comp sw]
            simp_rw [hsw_inv]
        _ = ∑ y : Fin (n * n), ∑ x : Fin (n * n), ∑ z : Fin (n * n),
              g.1.1 j y * g.2.1.1 i x * g.2.2.1 k z * matmulTensorSq n y x z := Finset.sum_comm
    have hne : swapS S ≠ 0 :=
      fun h0 => hS_ne (by ext i j k; exact congr_fun (congr_fun (congr_fun h0 j) i) k)
    have hspec : specMoment3 (swapS S) = (p₂, p₁, p₃) := by
      have hnorm : normSq3 (swapS S) = normSq3 S := by
        rw [normSq3_eq, normSq3_eq]; dsimp only [swapS]; rw [Finset.sum_comm]
      have hm1 : momentMarginal1 (swapS S) = momentMarginal2 S := by
        ext j j'
        simp [momentMarginal1_eq, momentMarginal2_eq, hnorm, flattening1_apply, flattening2_apply,
          swapS, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      have hm2 : momentMarginal2 (swapS S) = momentMarginal1 S := by
        ext i i'
        simp [momentMarginal1_eq, momentMarginal2_eq, hnorm, flattening1_apply, flattening2_apply,
          swapS, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      have hm3 : momentMarginal3 (swapS S) = momentMarginal3 S := by
        ext k k'
        simp only [momentMarginal3_eq, hnorm, flattening3_apply, swapS, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
        congr 1; exact Finset.sum_comm
      have hsp1 := congrArg Prod.fst hsp
      have hsp2 := congrArg (fun x => x.2.1) hsp
      have hsp3 := congrArg (fun x => x.2.2) hsp
      exact Prod.ext
        ((specHerm_congr (momentMarginal1_isHermitian _)
          (momentMarginal2_isHermitian _) hm1).trans hsp2)
        (Prod.ext
          ((specHerm_congr (momentMarginal2_isHermitian _)
            (momentMarginal1_isHermitian _) hm2).trans hsp1)
          ((specHerm_congr (momentMarginal3_isHermitian _)
            (momentMarginal3_isHermitian _) hm3).trans hsp3))
    exact ⟨swapS S, hS_sw, hne, hspec⟩
  have hunit_all : ∀ {p₁ p₂ p₃ : Fin c → ℝ}, (p₁, p₂, p₃) ∈ momentPolytope3 (unitTensor3 c) →
      (p₁, p₂, p₃) ∈ momentPolytope3 (unitTensor3 c) ∧
      (p₁, p₃, p₂) ∈ momentPolytope3 (unitTensor3 c) ∧
      (p₂, p₁, p₃) ∈ momentPolytope3 (unitTensor3 c) ∧
      (p₂, p₃, p₁) ∈ momentPolytope3 (unitTensor3 c) ∧
      (p₃, p₁, p₂) ∈ momentPolytope3 (unitTensor3 c) ∧
      (p₃, p₂, p₁) ∈ momentPolytope3 (unitTensor3 c) := by
    intro p₁ p₂ p₃ h
    have h312 := hcyc hunit_cyc h
    have h231 := hcyc hunit_cyc h312
    have h213 := hswap12 hunit_swap h
    have h132 := hswap12 hunit_swap h312
    have h321 := hswap12 hunit_swap h231
    exact ⟨h, h132, h213, h231, h312, h321⟩
  refine ⟨hunit_all hpU, ?_⟩
  refine ⟨hpM, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => hpM (hmm_swap12 (hmm_cyc2 h))
  · exact fun h => hpM (hmm_swap12 h)
  · exact fun h => hpM (hmm_cyc2 h)
  · exact fun h => hpM (hmm_cyc2 (hmm_cyc2 h))
  · exact fun h => hpM (hmm_cyc2 (hmm_swap12 h))

end Papers.arxiv_2503_22633
