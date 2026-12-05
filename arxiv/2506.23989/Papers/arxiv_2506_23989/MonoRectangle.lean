module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Balla, Lianna Hambardzumyan, István
   Tomon, "Factorization norms and an inverse theorem for MaxCut", arXiv:2506.23989,
   https://arxiv.org/abs/2506.23989, DOI: https://doi.org/10.1007/s00208-026-03355-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23989.Sparsifying

/-!
# Large Monochromatic Submatrices for Bounded `γ₂`-Norm (Section 5 and Theorem 1.1)

This module formalizes Section 5 of Balla, Hambardzumyan, and Tomon (`arXiv:2506.23989`), proving
the main monochromatic-rectangle theorem:

* `lemma_trace_to_gamma` (**Lemma 5.1**, `lemma:trace_to_gamma`): passing from normalized trace norm
  `‖M‖_tr ≤ γ √(m n)` to a `(1 - ε) m × (1 - ε) n` submatrix with `γ₂ ≤ γ / ε`.
* `IsBrilliantRow`, `IsBrilliantCol` (**Definition 1**) and `lemma_brilliant` (**Lemma 5.4**,
  `lemma:brilliant`): every factorization `M = U V` of a nonzero Boolean matrix admits a brilliant
  row or a brilliant column.
* `lemma_main` (**Lemma 5.3**, `lemma:main`) and `lemma_main_rect`: single `γ₂`-norm decrement step
  `γ₂(N) ≤ γ - 1 / (16 γ)` on a linear-sized submatrix `N` of density at most `1 / 2`.
* `thm_all_zero` (**Theorem 5.2**, `thm:all_zero`) and `thm_all_zero_rect`: every Boolean matrix
  with `γ₂(M) ≤ γ` and density `p(M) ≤ 1 / 2` contains an all-zeros submatrix of fractional side
  lengths at least `2^{-O(γ^3)}`.
* `thm_mono_rectangle` (**Theorem 1.1**, `thm:mono_rectangle`): every `m × n` Boolean matrix with
  `γ₂(M) ≤ γ` contains an all-zeros or all-ones submatrix of size at least
  `2^{-C γ^3} m × 2^{-C γ^3} n`.

Corollaries 1.2–1.3 (`cor_trace`, `cor_integer`) and Theorem 2.4 (`thm_equiangular_lines`) are
proved in `Papers.arxiv_2506_23989.Corollaries`.
-/

public section

open scoped BigOperators
open PaperLib PaperLib.Matrix

namespace Papers.arxiv_2506_23989

variable {m n k V : Type*}

/-! ### Lemma 5.1: Normalized trace norm to `γ₂`-norm on a large submatrix -/

/-- **Lemma 5.1 (`lemma:trace_to_gamma`)**: if `M ∈ ℝ^{m × n}` satisfies
`traceNorm M ≤ γ * √(|m| * |n|)`, then for every `ε ∈ (0, 1/2]`, `M` contains a submatrix indexed by
`A ⊆ m` and `B ⊆ n` with `(1 - ε) * |m| ≤ |A|`, `(1 - ε) * |n| ≤ |B|`, and
`gamma2 (M[A × B]) ≤ γ / ε`. -/
theorem lemma_trace_to_gamma [Fintype m] [Fintype n] (M : Matrix m n ℝ) {γ ε : ℝ}
    (hγ : 0 ≤ γ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (htr : traceNorm M ≤ γ * √((Fintype.card m : ℝ) * Fintype.card n)) :
    ∃ (A : Finset m) (B : Finset n),
      (1 - ε) * (Fintype.card m : ℝ) ≤ (A.card : ℝ) ∧
      (1 - ε) * (Fintype.card n : ℝ) ≤ (B.card : ℝ) ∧
      gamma2 (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) ≤ γ / ε :=
  let _ := hε1
  exists_submatrix_gamma2_le_of_traceNorm_le M hγ hε0 htr

/-! ### Definition 1 and Lemma 5.4: Brilliant rows and brilliant columns -/

/-- **Definition 1 (brilliant row)**: for a matrix `M ∈ ℝ^{m × n}` and left factor `U ∈ ℝ^{m × k}`,
row `r` is *brilliant* if `U r ≠ 0` and `∑ j, M r j ≤ ∑ i, ⟨U r, U i⟩ ^ 2`. -/
def IsBrilliantRow [Fintype m] [Fintype n] [Fintype k]
    (M : Matrix m n ℝ) (U : Matrix m k ℝ) (r : m) : Prop :=
  U r ≠ 0 ∧ (∑ j : n, M r j) ≤ ∑ i : m, dotProduct (U r) (U i) ^ 2

/-- **Definition 1 (brilliant column)**: for a matrix `M ∈ ℝ^{m × n}` and right factor
`V ∈ ℝ^{k × n}`, column `c` is *brilliant* if `V(·, c) ≠ 0` and
`∑ i, M i c ≤ ∑ j, ⟨V(·, c), V(·, j)⟩ ^ 2`. -/
def IsBrilliantCol [Fintype m] [Fintype n] [Fintype k]
    (M : Matrix m n ℝ) (V : Matrix k n ℝ) (c : n) : Prop :=
  (fun a ↦ V a c) ≠ 0 ∧
    (∑ i : m, M i c) ≤ ∑ j : n, dotProduct (fun a ↦ V a c) (fun a ↦ V a j) ^ 2

private theorem gram_frob_eq {α β k : Type*} [Fintype α] [Fintype β] [Fintype k]
    (X : α → k → ℝ) (Y : β → k → ℝ) :
    (∑ a : k, ∑ b : k, (∑ i : α, X i a * X i b) * (∑ j : β, Y j a * Y j b)) =
      ∑ i : α, ∑ j : β, dotProduct (X i) (Y j) ^ 2 := by
  calc ∑ a : k, ∑ b : k, (∑ i : α, X i a * X i b) * (∑ j : β, Y j a * Y j b)
      = ∑ a : k, ∑ i : α, ∑ b : k, ∑ j : β, (X i a * Y j a) * (X i b * Y j b) :=
        Finset.sum_congr rfl fun a _ ↦ by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : α, ∑ j : β, ∑ a : k, ∑ b : k, (X i a * Y j a) * (X i b * Y j b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc ∑ a : k, ∑ b : k, ∑ j : β, (X i a * Y j a) * (X i b * Y j b)
            = ∑ a : k, ∑ j : β, ∑ b : k, (X i a * Y j a) * (X i b * Y j b) :=
              Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
          _ = ∑ j : β, ∑ a : k, ∑ b : k, (X i a * Y j a) * (X i b * Y j b) := Finset.sum_comm
    _ = ∑ i : α, ∑ j : β, dotProduct (X i) (Y j) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq, dotProduct]

/-- **Lemma 5.4 (`lemma:brilliant`)**: every factorization `U * V = M` of a nonzero Boolean matrix
`M` has either a brilliant row or a brilliant column. -/
theorem lemma_brilliant [Fintype m] [Fintype n] [Fintype k]
    {M : Matrix m n ℝ} (hM : IsBooleanMatrix M) (hM0 : M ≠ 0)
    {U : Matrix m k ℝ} {V : Matrix k n ℝ} (hUV : U * V = M) :
    (∃ r : m, IsBrilliantRow M U r) ∨ (∃ c : n, IsBrilliantCol M V c) := by
  by_contra h
  push Not at h
  obtain ⟨hrow, hcol⟩ := h
  have hex : ∃ (r₀ : m) (c₀ : n), M r₀ c₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hM0 (Matrix.ext hall)
  obtain ⟨r₀, c₀, hrc₀⟩ := hex
  have hr₀_ne : U r₀ ≠ 0 := fun h0 ↦ hrc₀ (by simp [← hUV, Matrix.mul_apply, h0])
  have hrow_le : ∀ r : m, (∑ i : m, dotProduct (U r) (U i) ^ 2) ≤ ∑ j : n, M r j := fun r ↦ by
    by_cases hr : U r = 0
    · simp [hr, ← hUV, Matrix.mul_apply, dotProduct]
    · exact le_of_not_ge fun hge ↦ hrow r ⟨hr, hge⟩
  have hr₀_lt : (∑ i : m, dotProduct (U r₀) (U i) ^ 2) < ∑ j : n, M r₀ j :=
    lt_of_not_ge fun hge ↦ hrow r₀ ⟨hr₀_ne, hge⟩
  have hsumU : (∑ r : m, ∑ i : m, dotProduct (U r) (U i) ^ 2) < oneCount M := by
    rw [oneCount_eq_sum]
    exact Finset.sum_lt_sum (fun r _ ↦ hrow_le r) ⟨r₀, Finset.mem_univ r₀, hr₀_lt⟩
  have hcol_le : ∀ c : n,
      (∑ j : n, dotProduct (fun a ↦ V a c) (fun a ↦ V a j) ^ 2) ≤ ∑ i : m, M i c := fun c ↦ by
    by_cases hc : (fun a ↦ V a c) = 0
    · have hc' : ∀ a, V a c = 0 := congrFun hc
      simp [hc', ← hUV, Matrix.mul_apply, dotProduct]
    · exact le_of_not_ge fun hge ↦ hcol c ⟨hc, hge⟩
  have hsumV : (∑ c : n, ∑ j : n, dotProduct (fun a ↦ V a c) (fun a ↦ V a j) ^ 2) ≤ oneCount M := by
    calc ∑ c : n, ∑ j : n, dotProduct (fun a ↦ V a c) (fun a ↦ V a j) ^ 2
        ≤ ∑ c : n, ∑ i : m, M i c := Finset.sum_le_sum fun c _ ↦ hcol_le c
      _ = oneCount M := by rw [oneCount_eq_sum, Finset.sum_comm]
  -- Expand `0 ≤ ‖Uᵀ U - V Vᵀ‖_F ^ 2`.
  have hnn : 0 ≤ ∑ a : k, ∑ b : k,
      ((∑ i : m, U i a * U i b) - (∑ j : n, V a j * V b j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ a : k, ∑ b : k,
      ((∑ i : m, U i a * U i b) - (∑ j : n, V a j * V b j)) ^ 2) =
      (∑ r : m, ∑ i : m, dotProduct (U r) (U i) ^ 2) +
      (∑ c : n, ∑ j : n, dotProduct (fun a ↦ V a c) (fun a ↦ V a j) ^ 2) -
      2 * (∑ i : m, ∑ j : n, dotProduct (U i) (fun a ↦ V a j) ^ 2) := by
    have hsub : ∀ a b : k,
        ((∑ i : m, U i a * U i b) - (∑ j : n, V a j * V b j)) ^ 2 =
        (∑ i : m, U i a * U i b) * (∑ i : m, U i a * U i b) +
        (∑ j : n, V a j * V b j) * (∑ j : n, V a j * V b j) -
        2 * ((∑ i : m, U i a * U i b) * (∑ j : n, V a j * V b j)) := fun _ _ ↦ by ring
    simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := gram_frob_eq (fun i a ↦ U i a) (fun i a ↦ U i a)
    have h2 := gram_frob_eq (fun j a ↦ V a j) (fun j a ↦ V a j)
    have h3 := gram_frob_eq (fun i a ↦ U i a) (fun j a ↦ V a j)
    exact congrArg₂ Sub.sub (congrArg₂ Add.add h1 h2) (congrArg (2 * ·) h3)
  have hcross : (∑ i : m, ∑ j : n, dotProduct (U i) (fun a ↦ V a j) ^ 2) = oneCount M := by
    rw [oneCount_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : dotProduct (U i) (fun a ↦ V a j) = M i j := by
      rw [← hUV, Matrix.mul_apply, dotProduct]
    rw [hij, hM.sq_eq]
  rw [hexp, hcross] at hnn
  linarith

/-! ### Orthogonal projection helper for Lemma 5.3 -/

/-- Projection of `x : k → ℝ` onto the orthogonal complement of `u : k → ℝ`. -/
private noncomputable def projOrth [Fintype k] (u x : k → ℝ) : k → ℝ :=
  fun a ↦ x a - (dotProduct u x / dotProduct u u) * u a

private theorem dotProduct_self_pos [Fintype k] {u : k → ℝ} (hu : u ≠ 0) :
    0 < dotProduct u u := by
  have hne : ∃ a : k, u a ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  obtain ⟨a₀, ha₀⟩ := hne
  exact Finset.sum_pos' (fun a _ ↦ mul_self_nonneg (u a))
    ⟨a₀, Finset.mem_univ a₀, mul_self_pos.mpr ha₀⟩

private theorem projOrth_self [Fintype k] (u : k → ℝ) (hu : u ≠ 0) :
    projOrth u u = 0 := by
  have hpos := (dotProduct_self_pos hu).ne'
  funext a; simp [projOrth, div_self hpos]

private theorem projOrth_zero [Fintype k] (u : k → ℝ) :
    projOrth u 0 = 0 := by
  funext a; simp [projOrth]

private theorem dotProduct_projOrth_of_orth [Fintype k] {u y : k → ℝ} (x : k → ℝ)
    (hy : dotProduct u y = 0) :
    dotProduct (projOrth u x) y = dotProduct x y := by
  have h : dotProduct (projOrth u x) y =
      dotProduct x y - (dotProduct u x / dotProduct u u) * dotProduct u y := by
    simp only [dotProduct, projOrth, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [h, hy, mul_zero, sub_zero]

private theorem dotProduct_projOrth_self [Fintype k] {u : k → ℝ} (hu : u ≠ 0) (x : k → ℝ) :
    dotProduct (projOrth u x) (projOrth u x) =
      dotProduct x x - dotProduct u x ^ 2 / dotProduct u u := by
  have hpos := (dotProduct_self_pos hu).ne'
  set t := dotProduct u x / dotProduct u u
  have hexp : dotProduct (projOrth u x) (projOrth u x) =
      dotProduct x x - 2 * t * dotProduct u x + t ^ 2 * dotProduct u u := by
    calc dotProduct (projOrth u x) (projOrth u x)
        = ∑ a : k, (x a * x a - 2 * t * (u a * x a) + t ^ 2 * (u a * u a)) :=
          Finset.sum_congr rfl fun a _ ↦ by simp only [projOrth, t]; ring
      _ = dotProduct x x - 2 * t * dotProduct u x + t ^ 2 * dotProduct u u := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, dotProduct]
  rw [hexp]
  simp only [t]
  field_simp [hpos]
  ring

private theorem dotProduct_projOrth_self_le [Fintype k] {u : k → ℝ} (hu : u ≠ 0) (x : k → ℝ) :
    dotProduct (projOrth u x) (projOrth u x) ≤ dotProduct x x := by
  rw [dotProduct_projOrth_self hu x]
  linarith [div_nonneg (sq_nonneg (dotProduct u x)) (dotProduct_self_pos hu).le]

private theorem dotProduct_projOrth_self_le_sub [Fintype k] {u : k → ℝ} {B : ℝ}
    (hu : u ≠ 0) (huB : dotProduct u u ≤ B) (x : k → ℝ) :
    dotProduct (projOrth u x) (projOrth u x) ≤ dotProduct x x - dotProduct u x ^ 2 / B := by
  rw [dotProduct_projOrth_self hu x]
  have hpos := dotProduct_self_pos hu
  have hdiv : dotProduct u x ^ 2 / B ≤ dotProduct u x ^ 2 / dotProduct u u :=
    div_le_div_of_nonneg_left (sq_nonneg _) hpos huB
  linarith

/-! ### Phase 1 and Phase 2 of Lemma 5.3 (`lemma:main`) -/

/-- Phase 1 of Lemma 5.3: iteratively eliminate brilliant rows by orthogonal projection and deleting
their `1`-columns until either `T'.card < T.card / 2` or no brilliant row remains. -/
private theorem phase1_elim_rows [Fintype k]
    {M : Matrix m n ℝ} (hM : IsBooleanMatrix M) {S : Finset m} {T : Finset n}
    {V : n → k → ℝ} {B : ℝ} (hB : 0 < B)
    (hrow_deg : ∀ i ∈ S, ∑ j ∈ T, M i j ≤ (1 / 10 : ℝ) * (T.card : ℝ)) :
    ∀ (nz : ℕ) (T' : Finset n) (U : S → k → ℝ),
      (Finset.univ.filter fun i : S ↦ U i ≠ 0).card ≤ nz →
      T' ⊆ T →
      (T.card : ℝ) / 4 ≤ (T'.card : ℝ) →
      (∀ i : S, ∀ j ∈ T', dotProduct (U i) (V j) = M i.1 j) →
      (∀ i : S, dotProduct (U i) (U i) ≤ B) →
      (∑ i : S, dotProduct (U i) (U i)) ≤
        (S.card : ℝ) * B - ((T.card - T'.card : ℕ) : ℝ) / B →
      ∃ (T₁ : Finset n) (U₁ : S → k → ℝ),
        T₁ ⊆ T ∧
        (T.card : ℝ) / 4 ≤ (T₁.card : ℝ) ∧
        (∀ i : S, ∀ j ∈ T₁, dotProduct (U₁ i) (V j) = M i.1 j) ∧
        (∀ i : S, dotProduct (U₁ i) (U₁ i) ≤ B) ∧
        (∑ i : S, dotProduct (U₁ i) (U₁ i)) ≤
          (S.card : ℝ) * B - ((T.card - T₁.card : ℕ) : ℝ) / B ∧
        ((T₁.card : ℝ) < (T.card : ℝ) / 2 ∨
          ((T.card : ℝ) / 2 ≤ (T₁.card : ℝ) ∧
            ∀ r : S, ¬ IsBrilliantRow
              (M.submatrix (fun i : S ↦ i.1) (fun j : T₁ ↦ j.1)) (Matrix.of U₁) r)) := by
  classical
  intro nz
  induction nz with
  | zero =>
    intro T' U hnz hsub hT'4 hfac hnorm hsum
    have hU0 : ∀ i : S, U i = 0 := fun i ↦ by
      by_contra hne
      have hpos : 0 < (Finset.univ.filter fun x : S ↦ U x ≠ 0).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
      omega
    refine ⟨T', U, hsub, hT'4, hfac, hnorm, hsum, ?_⟩
    by_cases hlt : (T'.card : ℝ) < (T.card : ℝ) / 2
    · exact Or.inl hlt
    · exact Or.inr ⟨le_of_not_gt hlt, fun r hr ↦ hr.1 (hU0 r)⟩
  | succ nz ih =>
    intro T' U hnz hsub hT'4 hfac hnorm hsum
    by_cases hlt : (T'.card : ℝ) < (T.card : ℝ) / 2
    · exact ⟨T', U, hsub, hT'4, hfac, hnorm, hsum, Or.inl hlt⟩
    have hge : (T.card : ℝ) / 2 ≤ (T'.card : ℝ) := le_of_not_gt hlt
    by_cases hbril : ∃ r : S,
        IsBrilliantRow (M.submatrix (fun i : S ↦ i.1) (fun j : T' ↦ j.1)) (Matrix.of U) r
    · obtain ⟨r, hr_ne, hr_sum⟩ := hbril
      change U r ≠ 0 at hr_ne
      let T'' : Finset n := T'.filter fun j ↦ M r.1 j = 0
      let U' : S → k → ℝ := fun i ↦ projOrth (U r) (U i)
      have hT''_sub' : T'' ⊆ T' := Finset.filter_subset _ T'
      have hT''_sub : T'' ⊆ T := hT''_sub'.trans hsub
      -- Number of removed columns equals `∑ j ∈ T', M r.1 j`.
      have hrem : ((T'.card - T''.card : ℕ) : ℝ) = ∑ j ∈ T', M r.1 j := by
        have h1 : (T' \ T'').card + T''.card = T'.card :=
          Finset.card_sdiff_add_card_eq_card hT''_sub'
        have h2 : T' \ T'' = T'.filter fun j ↦ M r.1 j = 1 := by
          ext j; simp only [T'', Finset.mem_sdiff, Finset.mem_filter]
          refine ⟨fun ⟨hj, hn0⟩ ↦ ⟨hj, (hM r.1 j).resolve_left fun h0 ↦ hn0 ⟨hj, h0⟩⟩,
            fun ⟨hj, h1'⟩ ↦ ⟨hj, fun ⟨_, h0⟩ ↦ by linarith⟩⟩
        have h3 : (∑ j ∈ T', M r.1 j) = ((T'.filter fun j ↦ M r.1 j = 1).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rcases hM r.1 j with h | h <;> simp [h]
        rw [h3, ← h2]
        have : T'.card - T''.card = (T' \ T'').card := by omega
        exact_mod_cast this
      have hrem_le : ∑ j ∈ T', M r.1 j ≤ (1 / 10 : ℝ) * (T.card : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hM.nonneg r.1 j).trans
          (hrow_deg r.1 r.2)
      have hT''4 : (T.card : ℝ) / 4 ≤ (T''.card : ℝ) := by
        have hcast : (T''.card : ℝ) + ((T'.card - T''.card : ℕ) : ℝ) = T'.card := by
          exact_mod_cast Nat.add_sub_of_le (Finset.card_le_card hT''_sub')
        linarith
      have hnz' : (Finset.univ.filter fun i : S ↦ U' i ≠ 0).card ≤ nz := by
        have hsub_nz : (Finset.univ.filter fun i : S ↦ U' i ≠ 0) ⊆
            (Finset.univ.filter fun i : S ↦ U i ≠ 0) := fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            fun h0 ↦ (Finset.mem_filter.mp hi).2 (by simp [U', h0, projOrth_zero])⟩
        have hssub : (Finset.univ.filter fun i : S ↦ U' i ≠ 0) ⊂
            (Finset.univ.filter fun i : S ↦ U i ≠ 0) :=
          Finset.ssubset_iff_of_subset hsub_nz |>.mpr
            ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_ne⟩,
              fun hr' ↦ (Finset.mem_filter.mp hr').2 (projOrth_self (U r) hr_ne)⟩
        exact Nat.lt_succ_iff.mp ((Finset.card_lt_card hssub).trans_le hnz)
      have hfac' : ∀ i : S, ∀ j ∈ T'', dotProduct (U' i) (V j) = M i.1 j := fun i j hj ↦ by
        obtain ⟨hjT', hj0⟩ := Finset.mem_filter.mp hj
        rw [dotProduct_projOrth_of_orth (U i) ((hfac r j hjT').trans hj0), hfac i j hjT']
      have hnorm' : ∀ i : S, dotProduct (U' i) (U' i) ≤ B := fun i ↦
        (dotProduct_projOrth_self_le hr_ne (U i)).trans (hnorm i)
      have hsum' : (∑ i : S, dotProduct (U' i) (U' i)) ≤
          (S.card : ℝ) * B - ((T.card - T''.card : ℕ) : ℝ) / B := by
        have hstep : (∑ i : S, dotProduct (U' i) (U' i)) ≤
            (∑ i : S, dotProduct (U i) (U i)) - (∑ i : S, dotProduct (U r) (U i) ^ 2) / B := by
          rw [Finset.sum_div, ← Finset.sum_sub_distrib]
          exact Finset.sum_le_sum fun i _ ↦ dotProduct_projOrth_self_le_sub hr_ne (hnorm r) (U i)
        have hbr : ∑ j ∈ T', M r.1 j ≤ ∑ i : S, dotProduct (U r) (U i) ^ 2 := by
          rw [← Finset.sum_coe_sort T' (fun j ↦ M r.1 j)]
          exact hr_sum
        have hdiv : ((T'.card - T''.card : ℕ) : ℝ) / B ≤
            (∑ i : S, dotProduct (U r) (U i) ^ 2) / B :=
          div_le_div_of_nonneg_right (hrem.le.trans hbr) hB.le
        have hsplit : ((T.card - T''.card : ℕ) : ℝ) =
            ((T.card - T'.card : ℕ) : ℝ) + ((T'.card - T''.card : ℕ) : ℝ) := by
          have hle1 := Finset.card_le_card hT''_sub'
          have hle2 := Finset.card_le_card hsub
          exact_mod_cast (show T.card - T''.card = (T.card - T'.card) + (T'.card - T''.card)
            by omega)
        rw [hsplit, add_div]
        linarith
      exact ih T'' U' hnz' hT''_sub hT''4 hfac' hnorm' hsum'
    · push Not at hbril
      exact ⟨T', U, hsub, hT'4, hfac, hnorm, hsum, Or.inr ⟨hge, hbril⟩⟩

/-- Phase 2 of Lemma 5.3: assuming no brilliant row exists on `S × T₁`, iteratively eliminate
brilliant columns (preserving row non-brilliance since only rows are deleted) until either
`M[S' × T₁] = 0` or `S'.card < S.card / 2`. -/
private theorem phase2_elim_cols [Fintype k]
    {M : Matrix m n ℝ} (hM : IsBooleanMatrix M) {S : Finset m} {T₁ : Finset n}
    {U₁ : S → k → ℝ} {B' : ℝ} (hB' : 0 < B')
    (hcol_deg : ∀ j ∈ T₁, ∑ i ∈ S, M i j ≤ (1 / 10 : ℝ) * (S.card : ℝ))
    (hno_row : ∀ r : S, ¬ IsBrilliantRow
      (M.submatrix (fun i : S ↦ i.1) (fun j : T₁ ↦ j.1)) (Matrix.of U₁) r) :
    ∀ (nz : ℕ) (S' : Finset m) (hs : S' ⊆ S) (W : T₁ → k → ℝ),
      (Finset.univ.filter fun j : T₁ ↦ W j ≠ 0).card ≤ nz →
      (S.card : ℝ) / 4 ≤ (S'.card : ℝ) →
      (∀ (i : S') (j : T₁), dotProduct (U₁ ⟨i.1, hs i.2⟩) (W j) = M i.1 j.1) →
      (∀ j : T₁, dotProduct (W j) (W j) ≤ B') →
      (∑ j : T₁, dotProduct (W j) (W j)) ≤
        (T₁.card : ℝ) * B' - ((S.card - S'.card : ℕ) : ℝ) / B' →
      ∃ (S₂ : Finset m) (hs₂ : S₂ ⊆ S) (W₂ : T₁ → k → ℝ),
        (S.card : ℝ) / 4 ≤ (S₂.card : ℝ) ∧
        (∀ (i : S₂) (j : T₁), dotProduct (U₁ ⟨i.1, hs₂ i.2⟩) (W₂ j) = M i.1 j.1) ∧
        (∀ j : T₁, dotProduct (W₂ j) (W₂ j) ≤ B') ∧
        (∑ j : T₁, dotProduct (W₂ j) (W₂ j)) ≤
          (T₁.card : ℝ) * B' - ((S.card - S₂.card : ℕ) : ℝ) / B' ∧
        (IsConstantRect M S₂ T₁ 0 ∨ (S₂.card : ℝ) < (S.card : ℝ) / 2) := by
  classical
  intro nz
  induction nz with
  | zero =>
    intro S' hs W hnz hS'4 hfac hnorm hsum
    have hW0 : ∀ j : T₁, W j = 0 := fun j ↦ by
      by_contra hne
      have hpos : 0 < (Finset.univ.filter fun y : T₁ ↦ W y ≠ 0).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩⟩
      omega
    refine ⟨S', hs, W, hS'4, hfac, hnorm, hsum, Or.inl fun i hi j hj ↦ ?_⟩
    rw [← hfac ⟨i, hi⟩ ⟨j, hj⟩, hW0 ⟨j, hj⟩]; simp
  | succ nz ih =>
    intro S' hs W hnz hS'4 hfac hnorm hsum
    by_cases hzero : M.submatrix (fun i : S' ↦ i.1) (fun j : T₁ ↦ j.1) = 0
    · refine ⟨S', hs, W, hS'4, hfac, hnorm, hsum, Or.inl fun i hi j hj ↦ ?_⟩
      exact congrFun (congrFun hzero ⟨i, hi⟩) ⟨j, hj⟩
    by_cases hlt : (S'.card : ℝ) < (S.card : ℝ) / 2
    · exact ⟨S', hs, W, hS'4, hfac, hnorm, hsum, Or.inr hlt⟩
    have hge : (S.card : ℝ) / 2 ≤ (S'.card : ℝ) := le_of_not_gt hlt
    -- Factor `M[S' × T₁] = U_sub * V_sub`; no row is brilliant, so some column `c : T₁` is!
    let U_sub : Matrix S' k ℝ := Matrix.of fun i ↦ U₁ ⟨i.1, hs i.2⟩
    let V_sub : Matrix k T₁ ℝ := Matrix.of fun a j ↦ W j a
    have hUV : U_sub * V_sub = M.submatrix (fun i : S' ↦ i.1) (fun j : T₁ ↦ j.1) := by
      ext i j; simpa [U_sub, V_sub, Matrix.mul_apply, dotProduct] using hfac i j
    have hno_row' : ∀ r : S',
        ¬ IsBrilliantRow (M.submatrix (fun i : S' ↦ i.1) (fun j : T₁ ↦ j.1)) U_sub r := by
      intro r ⟨hr_ne, hr_sum⟩
      refine hno_row ⟨r.1, hs r.2⟩ ⟨hr_ne, hr_sum.trans ?_⟩
      let emb : S' → S := fun i ↦ ⟨i.1, hs i.2⟩
      have hinj : Function.Injective emb := fun _ _ h ↦
        Subtype.ext (congrArg (Subtype.val : S → m) h)
      calc ∑ i : S', dotProduct (U_sub r) (U_sub i) ^ 2
          = ∑ x ∈ Finset.univ.image emb, dotProduct (U₁ ⟨r.1, hs r.2⟩) (U₁ x) ^ 2 := by
            rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]; rfl
        _ ≤ ∑ x : S, dotProduct (U₁ ⟨r.1, hs r.2⟩) (U₁ x) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hbril_col : ∃ c : T₁,
        IsBrilliantCol (M.submatrix (fun i : S' ↦ i.1) (fun j : T₁ ↦ j.1)) V_sub c :=
      (lemma_brilliant (hM.submatrix _ _) hzero hUV).resolve_left
        fun ⟨r, hr⟩ ↦ hno_row' r hr
    obtain ⟨c, hc_ne, hc_sum⟩ := hbril_col
    change W c ≠ 0 at hc_ne
    let S'' : Finset m := S'.filter fun i ↦ M i c.1 = 0
    have hS''_sub' : S'' ⊆ S' := Finset.filter_subset _ S'
    have hs'' : S'' ⊆ S := hS''_sub'.trans hs
    let W' : T₁ → k → ℝ := fun j ↦ projOrth (W c) (W j)
    have hrem : ((S'.card - S''.card : ℕ) : ℝ) = ∑ i ∈ S', M i c.1 := by
      have h1 : (S' \ S'').card + S''.card = S'.card :=
        Finset.card_sdiff_add_card_eq_card hS''_sub'
      have h2 : S' \ S'' = S'.filter fun i ↦ M i c.1 = 1 := by
        ext i; simp only [S'', Finset.mem_sdiff, Finset.mem_filter]
        refine ⟨fun ⟨hi, hn0⟩ ↦ ⟨hi, (hM i c.1).resolve_left fun h0 ↦ hn0 ⟨hi, h0⟩⟩,
          fun ⟨hi, h1'⟩ ↦ ⟨hi, fun ⟨_, h0⟩ ↦ by linarith⟩⟩
      have h3 : (∑ i ∈ S', M i c.1) = ((S'.filter fun i ↦ M i c.1 = 1).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rcases hM i c.1 with h | h <;> simp [h]
      rw [h3, ← h2]
      have : S'.card - S''.card = (S' \ S'').card := by omega
      exact_mod_cast this
    have hrem_le : ∑ i ∈ S', M i c.1 ≤ (1 / 10 : ℝ) * (S.card : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ ↦ hM.nonneg i c.1).trans
        (hcol_deg c.1 c.2)
    have hS''4 : (S.card : ℝ) / 4 ≤ (S''.card : ℝ) := by
      have hcast : (S''.card : ℝ) + ((S'.card - S''.card : ℕ) : ℝ) = S'.card := by
        exact_mod_cast Nat.add_sub_of_le (Finset.card_le_card hS''_sub')
      linarith
    have hnz' : (Finset.univ.filter fun j : T₁ ↦ W' j ≠ 0).card ≤ nz := by
      have hsub_nz : (Finset.univ.filter fun j : T₁ ↦ W' j ≠ 0) ⊆
          (Finset.univ.filter fun j : T₁ ↦ W j ≠ 0) := fun j hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          fun h0 ↦ (Finset.mem_filter.mp hj).2 (by simp [W', h0, projOrth_zero])⟩
      have hssub : (Finset.univ.filter fun j : T₁ ↦ W' j ≠ 0) ⊂
          (Finset.univ.filter fun j : T₁ ↦ W j ≠ 0) :=
        Finset.ssubset_iff_of_subset hsub_nz |>.mpr
          ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_ne⟩,
            fun hc' ↦ (Finset.mem_filter.mp hc').2 (projOrth_self (W c) hc_ne)⟩
      exact Nat.lt_succ_iff.mp ((Finset.card_lt_card hssub).trans_le hnz)
    have hfac' : ∀ (i : S'') (j : T₁), dotProduct (U₁ ⟨i.1, hs'' i.2⟩) (W' j) = M i.1 j.1 := by
      intro i j
      obtain ⟨hiS', hi0⟩ := Finset.mem_filter.mp i.2
      rw [dotProduct_comm, dotProduct_projOrth_of_orth (W j)
        ((dotProduct_comm _ _).trans ((hfac ⟨i.1, hiS'⟩ c).trans hi0)),
        dotProduct_comm, hfac ⟨i.1, hiS'⟩ j]
    have hnorm' : ∀ j : T₁, dotProduct (W' j) (W' j) ≤ B' := fun j ↦
      (dotProduct_projOrth_self_le hc_ne (W j)).trans (hnorm j)
    have hsum' : (∑ j : T₁, dotProduct (W' j) (W' j)) ≤
        (T₁.card : ℝ) * B' - ((S.card - S''.card : ℕ) : ℝ) / B' := by
      have hstep : (∑ j : T₁, dotProduct (W' j) (W' j)) ≤
          (∑ j : T₁, dotProduct (W j) (W j)) - (∑ j : T₁, dotProduct (W c) (W j) ^ 2) / B' := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun j _ ↦ dotProduct_projOrth_self_le_sub hc_ne (hnorm c) (W j)
      have hbc : ∑ i ∈ S', M i c.1 ≤ ∑ j : T₁, dotProduct (W c) (W j) ^ 2 := by
        rw [← Finset.sum_coe_sort S' (fun i ↦ M i c.1)]
        exact hc_sum
      have hdiv : ((S'.card - S''.card : ℕ) : ℝ) / B' ≤
          (∑ j : T₁, dotProduct (W c) (W j) ^ 2) / B' :=
        div_le_div_of_nonneg_right (hrem.le.trans hbc) hB'.le
      have hsplit : ((S.card - S''.card : ℕ) : ℝ) =
          ((S.card - S'.card : ℕ) : ℝ) + ((S'.card - S''.card : ℕ) : ℝ) := by
        have hle1 := Finset.card_le_card hS''_sub'
        have hle2 := Finset.card_le_card hs
        exact_mod_cast (show S.card - S''.card = (S.card - S'.card) + (S'.card - S''.card)
          by omega)
      rw [hsplit, add_div]
      linarith
    exact ih S'' hs'' W' hnz' hS''4 hfac' hnorm' hsum'

/-- Arithmetic bound `√(γ - 1 / (4 γ)) * √γ ≤ γ - 1 / (16 γ)` for all `γ ≥ 1`. -/
private theorem sqrt_decrement_le {γ : ℝ} (hγ1 : 1 ≤ γ) :
    √((γ - 1 / (4 * γ)) * γ) ≤ γ - 1 / (16 * γ) := by
  have hγ0 : 0 < γ := by linarith
  have h16 : 0 < 16 * γ := by positivity
  have h4 : 0 < 4 * γ := by positivity
  have hrhs : 0 ≤ γ - 1 / (16 * γ) := by
    rw [sub_nonneg, div_le_iff₀ h16]; nlinarith
  rw [← Real.sqrt_sq hrhs]
  refine Real.sqrt_le_sqrt ?_
  have hprod : (γ - 1 / (4 * γ)) * γ = γ ^ 2 - 1 / 4 := by field_simp [hγ0.ne']
  have hsq : (γ - 1 / (16 * γ)) ^ 2 = γ ^ 2 - 1 / 8 + 1 / (256 * γ ^ 2) := by
    field_simp [hγ0.ne']; ring
  have hsmall : 0 ≤ 1 / (256 * γ ^ 2) := by positivity
  linarith

/-- Greedy averaging: every finite set `A` admits a subset `A' ⊆ A` of any given cardinality
`k ≤ A.card` whose average value under `f : α → ℝ` does not exceed the average on `A`. -/
private theorem exists_subset_card_sum_le {α : Type*}
    (f : α → ℝ) : ∀ (d : ℕ) (A : Finset α) (k : ℕ),
      A.card - k = d → k ≤ A.card →
      ∃ A' ⊆ A, A'.card = k ∧ (∑ x ∈ A', f x) * (A.card : ℝ) ≤ (∑ x ∈ A, f x) * (k : ℝ) := by
  classical
  intro d
  induction d with
  | zero =>
    intro A k hd hk
    have heq : k = A.card := by omega
    subst heq
    exact ⟨A, Finset.Subset.rfl, rfl, le_rfl⟩
  | succ d ih =>
    intro A k hd hk
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haA, hamax⟩ := A.exists_max_image f hAne
    have hsum_le : ∑ x ∈ A, f x ≤ (A.card : ℝ) * f a := by
      simpa using Finset.sum_le_card_nsmul A f (f a) hamax
    let B := A.erase a
    have hBc : B.card + 1 = A.card := Finset.card_erase_add_one haA
    have hBsum : (∑ x ∈ B, f x) + f a = ∑ x ∈ A, f x := Finset.sum_erase_add A f haA
    have hstep : (∑ x ∈ B, f x) * (A.card : ℝ) ≤ (∑ x ∈ A, f x) * (B.card : ℝ) := by
      have hBc' : (A.card : ℝ) = (B.card : ℝ) + 1 := by exact_mod_cast hBc.symm
      rw [hBc']
      calc (∑ x ∈ B, f x) * ((B.card : ℝ) + 1)
          = ((∑ x ∈ A, f x) - f a) * (B.card : ℝ) + ((∑ x ∈ A, f x) - f a) := by
            rw [← hBsum]; ring
        _ = (∑ x ∈ A, f x) * (B.card : ℝ) + ((∑ x ∈ A, f x) - ((B.card : ℝ) + 1) * f a) := by ring
        _ ≤ (∑ x ∈ A, f x) * (B.card : ℝ) := by rw [← hBc']; linarith
    obtain ⟨A', hA'B, hA'c, hA'sum⟩ := ih B k (by omega) (by omega)
    refine ⟨A', hA'B.trans (Finset.erase_subset a A), hA'c, ?_⟩
    by_cases hB0 : B.card = 0
    · have hk0 : k = 0 := by omega
      have hA'0 : A' = ∅ := Finset.card_eq_zero.mp (hA'c.trans hk0)
      simp [hA'0, hk0]
    have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)
    have hmul : (∑ x ∈ A', f x) * (A.card : ℝ) * (B.card : ℝ) ≤
        (∑ x ∈ A, f x) * (k : ℝ) * (B.card : ℝ) := by
      calc (∑ x ∈ A', f x) * (A.card : ℝ) * (B.card : ℝ)
          = ((∑ x ∈ A', f x) * (B.card : ℝ)) * (A.card : ℝ) := by ring
        _ ≤ ((∑ x ∈ B, f x) * (k : ℝ)) * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right hA'sum (Nat.cast_nonneg _)
        _ = ((∑ x ∈ B, f x) * (A.card : ℝ)) * (k : ℝ) := by ring
        _ ≤ ((∑ x ∈ A, f x) * (B.card : ℝ)) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg _)
        _ = (∑ x ∈ A, f x) * (k : ℝ) * (B.card : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul hBpos

/-- Explicit universal constant `C_main > 0` in Lemma 5.3 (`lemma:main`). -/
noncomputable def mainDecrementConst : ℝ :=
  64 * sparsifyingConst + 6

/-- Positivity of `mainDecrementConst`. -/
theorem mainDecrementConst_pos : 0 < mainDecrementConst := by
  unfold mainDecrementConst; linarith [sparsifyingConst_pos]

/-- Helper comparing `(1 / 10) ^ (16 * C_sp * γ) / (8 * γ ^ 2)` with
`2 ^ (-(mainDecrementConst * γ))` for `γ ≥ 1`. -/
private theorem pow_mainDecrementConst_le {γ : ℝ} (hγ1 : 1 ≤ γ) :
    (2 : ℝ) ^ (-(mainDecrementConst * γ)) ≤
      (1 / 10 : ℝ) ^ (16 * sparsifyingConst * γ) / (8 * γ ^ 2) := by
  have hγ0 : 0 < γ := by linarith
  have hC : 0 < sparsifyingConst := sparsifyingConst_pos
  have h1 : (2 : ℝ) ^ (-(64 * sparsifyingConst * γ)) ≤
      (1 / 10 : ℝ) ^ (16 * sparsifyingConst * γ) := by
    have hpow : (2 : ℝ) ^ (-(64 * sparsifyingConst * γ)) =
        ((2 : ℝ) ^ (-(4 : ℝ))) ^ (16 * sparsifyingConst * γ) := by
      rw [← Real.rpow_mul two_pos.le]; congr 1; ring
    rw [hpow]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [show (-(4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg two_pos.le, Real.rpow_natCast]
    norm_num
  have h2 : (2 : ℝ) ^ (-(6 * γ)) ≤ 1 / (8 * γ ^ 2) := by
    rw [le_div_iff₀ (by positivity), mul_comm, ← le_div_iff₀ (by positivity),
      one_div, ← Real.rpow_neg two_pos.le, neg_neg]
    have hsplit : (2 : ℝ) ^ (6 * γ) = (2 : ℝ) ^ (3 * γ) * (2 : ℝ) ^ (3 * γ) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (3 * γ) := by
      calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (3 * γ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hγsq : γ ^ 2 ≤ (2 : ℝ) ^ (3 * γ) := by
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
        rw [one_div, Real.log_inv] at this; linarith
      have hexp : γ ≤ Real.exp ((3 / 2) * Real.log 2 * γ) := by
        have h34 : (3 / 4 : ℝ) * γ ≤ (3 / 2) * Real.log 2 * γ := by nlinarith
        have h1 : γ ≤ Real.exp ((3 / 4) * γ) := by
          have := Real.add_one_le_exp ((3 / 4) * γ - 1)
          have h2' : (3 / 4) * γ ≤ Real.exp ((3 / 4) * γ - 1) := by linarith
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hmul : (3 / 4) * γ * 2 ≤ Real.exp ((3 / 4) * γ - 1) * Real.exp 1 :=
            mul_le_mul h2' he two_pos.le (Real.exp_pos _).le
          rw [← Real.exp_add, sub_add_cancel] at hmul
          linarith
        exact h1.trans (Real.exp_le_exp.mpr h34)
      have hsq := pow_le_pow_left₀ hγ0.le hexp 2
      rw [← Real.exp_nat_mul] at hsq
      refine hsq.trans (le_of_eq ?_)
      rw [Real.rpow_def_of_pos two_pos]; congr 1; push_cast; ring
    rw [hsplit]
    exact mul_le_mul h8 hγsq (sq_nonneg γ) (by positivity)
  have hprod : (2 : ℝ) ^ (-(mainDecrementConst * γ)) =
      (2 : ℝ) ^ (-(64 * sparsifyingConst * γ)) * (2 : ℝ) ^ (-(6 * γ)) := by
    rw [← Real.rpow_add two_pos]; congr 1; unfold mainDecrementConst; ring
  rw [hprod, div_eq_mul_one_div]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- Markov lower bound on low-norm vectors: if `∑ i, f i ≤ |ι| * α * (γ - 1 / (2 γ))` with
`f i ≥ 0`, `α > 0`, `γ ≥ 1`, then at least `|ι| / (4 γ ^ 2)` indices satisfy
`f i ≤ α * (γ - 1 / (4 γ))`. -/
private theorem card_filter_le_of_sum_decrement {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) {α γ : ℝ} (hα : 0 < α) (hγ1 : 1 ≤ γ)
    (hsum : (∑ i : ι, f i) ≤ (Fintype.card ι : ℝ) * α * (γ - 1 / (2 * γ)))
    [DecidablePred fun i : ι ↦ f i ≤ α * (γ - 1 / (4 * γ))] :
    (Fintype.card ι : ℝ) / (4 * γ ^ 2) ≤
      ((Finset.univ.filter fun i : ι ↦ f i ≤ α * (γ - 1 / (4 * γ))).card : ℝ) := by
  classical
  have hγ0 : 0 < γ := by linarith
  let good : Finset ι := Finset.univ.filter fun i : ι ↦ f i ≤ α * (γ - 1 / (4 * γ))
  let bad : Finset ι := Finset.univ \ good
  have hpart : (bad.card : ℝ) + (good.card : ℝ) = Fintype.card ι := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ good)).trans
      Finset.card_univ
  have hbad : (bad.card : ℝ) * (α * (γ - 1 / (4 * γ))) ≤ ∑ i : ι, f i := by
    have h1 : (bad.card : ℝ) * (α * (γ - 1 / (4 * γ))) ≤ ∑ i ∈ bad, f i := by
      simpa using Finset.card_nsmul_le_sum bad f (α * (γ - 1 / (4 * γ))) fun i hi ↦
        le_of_not_ge fun hle ↦
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad)
      fun i _ _ ↦ hf i)
  have hcanc : (bad.card : ℝ) * (γ - 1 / (4 * γ)) ≤ (Fintype.card ι : ℝ) * (γ - 1 / (2 * γ)) :=
    le_of_mul_le_mul_left (by linarith : α * ((bad.card : ℝ) * (γ - 1 / (4 * γ))) ≤
      α * ((Fintype.card ι : ℝ) * (γ - 1 / (2 * γ)))) hα
  have hsub' : (Fintype.card ι : ℝ) / (4 * γ) ≤ (good.card : ℝ) * γ := by
    calc (Fintype.card ι : ℝ) / (4 * γ)
        = (Fintype.card ι : ℝ) * (γ - 1 / (4 * γ)) -
            (Fintype.card ι : ℝ) * (γ - 1 / (2 * γ)) := by field_simp [hγ0.ne']; ring
      _ ≤ (Fintype.card ι : ℝ) * (γ - 1 / (4 * γ)) - (bad.card : ℝ) * (γ - 1 / (4 * γ)) := by
          linarith [hcanc]
      _ = (good.card : ℝ) * (γ - 1 / (4 * γ)) := by rw [← hpart]; ring
      _ ≤ (good.card : ℝ) * γ := mul_le_mul_of_nonneg_left
          (by linarith [show 0 < 1 / (4 * γ) by positivity]) (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  have hmul : (Fintype.card ι : ℝ) ≤ (good.card : ℝ) * γ * (4 * γ) :=
    (div_le_iff₀ (by positivity)).mp hsub'
  have hgood_eq : (Finset.univ.filter fun i : ι ↦ f i ≤ α * (γ - 1 / (4 * γ))).card = good.card :=
    congrArg Finset.card (by ext i; simp [good])
  rw [hgood_eq]; linarith

/-- Rectangular form of **Lemma 5.3 (`lemma:main`)**: every nonzero Boolean matrix
`M ∈ {0, 1}^{m × n}` with `gamma2 M ≤ γ` and `matrixDensity M ≤ 1 / 2` contains a submatrix
`M[A × B]` with `|A| ≥ 2^{-C γ} |m|`, `|B| ≥ 2^{-C γ} |n|`, `gamma2 (M[A × B]) ≤ γ - 1 / (16 γ)`,
and `matrixDensity (M[A × B]) ≤ 1 / 2`. -/
theorem lemma_main_rect [Fintype m] [Fintype n] {M : Matrix m n ℝ} (hM : IsBooleanMatrix M)
    (hM0 : M ≠ 0) {γ : ℝ} (hγ : gamma2 M ≤ γ) (hp : matrixDensity M ≤ 1 / 2) :
    ∃ (A : Finset m) (B : Finset n),
      (2 : ℝ) ^ (-(mainDecrementConst * γ)) * (Fintype.card m : ℝ) ≤ (A.card : ℝ) ∧
      (2 : ℝ) ^ (-(mainDecrementConst * γ)) * (Fintype.card n : ℝ) ≤ (B.card : ℝ) ∧
      gamma2 (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) ≤ γ - 1 / (16 * γ) ∧
      matrixDensity (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) ≤ 1 / 2 := by
  classical
  have : Nonempty m := by
    by_contra hm; rw [not_nonempty_iff] at hm; exact hM0 (by ext i; exact hm.elim i)
  have : Nonempty n := by
    by_contra hn; rw [not_nonempty_iff] at hn; exact hM0 (by ext _ j; exact hn.elim j)
  have hγ1 : 1 ≤ γ := (one_le_gamma2_of_boolean_ne_zero hM hM0).trans hγ
  have hγ0 : 0 < γ := by linarith
  have hγ_dec_nn : 0 ≤ γ - 1 / (16 * γ) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]; nlinarith
  -- Step 1: Sparsify `M` with `ε = 1 / 4`, `δ = 1 / 10`.
  obtain ⟨S, T, hSc, hTc, hrow_deg, hcol_deg⟩ :=
    lemma_sparsifying hM hγ0 (ε := 1 / 4) (δ := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ (by linarith)
  rw [show sparsifyingConst * γ / (1 / 4 : ℝ) ^ 2 = 16 * sparsifyingConst * γ by ring] at hSc hTc
  have hpow := pow_mainDecrementConst_le hγ1
  have hcard_S : ∀ {Y : Finset m}, (S.card : ℝ) / (8 * γ ^ 2) ≤ (Y.card : ℝ) →
      (2 : ℝ) ^ (-(mainDecrementConst * γ)) * (Fintype.card m : ℝ) ≤ (Y.card : ℝ) := by
    intro Y hY
    calc (2 : ℝ) ^ (-(mainDecrementConst * γ)) * (Fintype.card m : ℝ)
        ≤ ((1 / 10 : ℝ) ^ (16 * sparsifyingConst * γ) / (8 * γ ^ 2)) * (Fintype.card m : ℝ) :=
          mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
      _ = ((1 / 10 : ℝ) ^ (16 * sparsifyingConst * γ) * (Fintype.card m : ℝ)) / (8 * γ ^ 2) :=
          div_mul_eq_mul_div _ _ _
      _ ≤ (S.card : ℝ) / (8 * γ ^ 2) := div_le_div_of_nonneg_right hSc (by positivity)
      _ ≤ (Y.card : ℝ) := hY
  have hcard_T : ∀ {Y : Finset n}, (T.card : ℝ) / (8 * γ ^ 2) ≤ (Y.card : ℝ) →
      (2 : ℝ) ^ (-(mainDecrementConst * γ)) * (Fintype.card n : ℝ) ≤ (Y.card : ℝ) := by
    intro Y hY
    calc (2 : ℝ) ^ (-(mainDecrementConst * γ)) * (Fintype.card n : ℝ)
        ≤ ((1 / 10 : ℝ) ^ (16 * sparsifyingConst * γ) / (8 * γ ^ 2)) * (Fintype.card n : ℝ) :=
          mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
      _ = ((1 / 10 : ℝ) ^ (16 * sparsifyingConst * γ) * (Fintype.card n : ℝ)) / (8 * γ ^ 2) :=
          div_mul_eq_mul_div _ _ _
      _ ≤ (T.card : ℝ) / (8 * γ ^ 2) := div_le_div_of_nonneg_right hTc (by positivity)
      _ ≤ (Y.card : ℝ) := hY
  have hm₀ : (0 : ℝ) < S.card :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Nat.cast_pos.mpr Fintype.card_pos)) hSc
  have hn₀ : (0 : ℝ) < T.card :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Nat.cast_pos.mpr Fintype.card_pos)) hTc
  -- Step 2: Factor `M[S × T] = U₀ * V₀` balanced by aspect ratio `α = √(T.card / S.card)`.
  let M₀ := M.submatrix (fun i : S ↦ i.1) (fun j : T ↦ j.1)
  have hM₀γ : gamma2 M₀ ≤ γ := (gamma2_submatrix_le M _ _).trans hγ
  obtain ⟨d, Uraw, Vraw, hUVraw, hUraw, hVraw, _⟩ := exists_factorization_eq_gamma2 M₀
  set α : ℝ := √((T.card : ℝ) / (S.card : ℝ))
  have hα : 0 < α := Real.sqrt_pos.mpr (div_pos hn₀ hm₀)
  have hα_sq : α ^ 2 = (T.card : ℝ) / (S.card : ℝ) := Real.sq_sqrt (div_pos hn₀ hm₀).le
  have hmα : (S.card : ℝ) * α ^ 2 = T.card := by rw [hα_sq, mul_div_cancel₀ _ hm₀.ne']
  let U₀ : S → Fin d → ℝ := fun i a ↦ √α * Uraw i a
  let V₀ : n → Fin d → ℝ := fun j a ↦ if hj : j ∈ T then (√α)⁻¹ * Vraw a ⟨j, hj⟩ else 0
  have hfac₀ : ∀ i : S, ∀ j ∈ T, dotProduct (U₀ i) (V₀ j) = M i.1 j := fun i j hj ↦ by
    have h1 : dotProduct (U₀ i) (V₀ j) = (Uraw * Vraw) i ⟨j, hj⟩ := by
      simp only [U₀, V₀, hj, ↓reduceDIte, dotProduct, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsα : √α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
      field_simp [hsα]
    exact h1.trans (congrFun (congrFun hUVraw.symm i) ⟨j, hj⟩)
  have hUnorm₀ : ∀ i : S, dotProduct (U₀ i) (U₀ i) ≤ α * γ := fun i ↦ by
    have h1 : dotProduct (U₀ i) (U₀ i) = α * ∑ a : Fin d, Uraw i a ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [U₀]
      calc √α * Uraw i a * (√α * Uraw i a) = (√α ^ 2) * Uraw i a ^ 2 := by ring
        _ = α * Uraw i a ^ 2 := by rw [Real.sq_sqrt hα.le]
    have hri : √(∑ a : Fin d, Uraw i a ^ 2) ≤ √γ :=
      (sqrt_sum_row_sq_le_rowL2Norm Uraw i).trans (hUraw.trans (Real.sqrt_le_sqrt hM₀γ))
    have hri2 : ∑ a : Fin d, Uraw i a ^ 2 ≤ γ := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hri 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sq_sqrt hγ0.le] at this
    rw [h1]; exact mul_le_mul_of_nonneg_left hri2 hα.le
  have hVnorm₀ : ∀ j ∈ T, dotProduct (V₀ j) (V₀ j) ≤ α⁻¹ * γ := fun j hj ↦ by
    have h1 : dotProduct (V₀ j) (V₀ j) = α⁻¹ * ∑ a : Fin d, Vraw a ⟨j, hj⟩ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [V₀, hj, ↓reduceDIte]
      calc (√α)⁻¹ * Vraw a ⟨j, hj⟩ * ((√α)⁻¹ * Vraw a ⟨j, hj⟩)
          = (√α ^ 2)⁻¹ * Vraw a ⟨j, hj⟩ ^ 2 := by ring
        _ = α⁻¹ * Vraw a ⟨j, hj⟩ ^ 2 := by rw [Real.sq_sqrt hα.le]
    have hcj : √(∑ a : Fin d, Vraw a ⟨j, hj⟩ ^ 2) ≤ √γ :=
      (sqrt_sum_col_sq_le_colL2Norm Vraw ⟨j, hj⟩).trans (hVraw.trans (Real.sqrt_le_sqrt hM₀γ))
    have hcj2 : ∑ a : Fin d, Vraw a ⟨j, hj⟩ ^ 2 ≤ γ := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcj 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sq_sqrt hγ0.le] at this
    rw [h1]; exact mul_le_mul_of_nonneg_left hcj2 (inv_pos.mpr hα).le
  have hUsum₀ : (∑ i : S, dotProduct (U₀ i) (U₀ i)) ≤
      (S.card : ℝ) * (α * γ) - ((T.card - T.card : ℕ) : ℝ) / (α * γ) := by
    simpa using (Finset.sum_le_card_nsmul Finset.univ _ (α * γ) fun i _ ↦ hUnorm₀ i)
  -- Step 3: Run Phase 1.
  obtain ⟨T₁, U₁, hT₁sub, hT₁4, hfac₁, hUnorm₁, hUsum₁, hcase₁⟩ :=
    phase1_elim_rows hM (S := S) (T := T) (V := V₀) (mul_pos hα hγ0) hrow_deg
      S.card T U₀ ((Finset.card_le_univ _).trans (by simp))
      Finset.Subset.rfl (by linarith) hfac₀ hUnorm₀ hUsum₀
  have hγ2_ge1 : (1 : ℝ) ≤ γ ^ 2 := one_le_pow₀ hγ1
  have h4_le_8γ : (4 : ℝ) ≤ 8 * γ ^ 2 := by linarith
  have h2_le_8γ : (2 : ℝ) ≤ 8 * γ ^ 2 := by linarith
  have h4γ_le_8γ : 4 * γ ^ 2 ≤ 8 * γ ^ 2 := by linarith
  have hγ4_nn : 0 ≤ γ - 1 / (4 * γ) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith
  have hcard_ratio : ∀ {X Y K : ℝ}, 0 ≤ X → 0 < K → K ≤ 8 * γ ^ 2 →
      X / K ≤ Y → X / (8 * γ ^ 2) ≤ Y := fun hX hK hKle hXY ↦
    (div_le_div_of_nonneg_left hX hK hKle).trans hXY
  rcases hcase₁ with hT₁lt | ⟨hT₁ge, hno_row⟩
  · -- Case (b): `T₁.card < T.card / 2`. Filter low-norm rows of `U₁`.
    let A'sub : Finset S :=
      Finset.univ.filter fun i : S ↦ dotProduct (U₁ i) (U₁ i) ≤ α * (γ - 1 / (4 * γ))
    let A' : Finset m := A'sub.image Subtype.val
    have hA'c : A'.card = A'sub.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hrem : (T.card : ℝ) / 2 ≤ ((T.card - T₁.card : ℕ) : ℝ) := by
      have hcast : (T₁.card : ℝ) + ((T.card - T₁.card : ℕ) : ℝ) = T.card := by
        exact_mod_cast Nat.add_sub_of_le (Finset.card_le_card hT₁sub)
      linarith
    have hUsum_bound : (∑ i : S, dotProduct (U₁ i) (U₁ i)) ≤
        (S.card : ℝ) * α * (γ - 1 / (2 * γ)) := by
      have hdiv : (S.card : ℝ) * α / (2 * γ) ≤ ((T.card - T₁.card : ℕ) : ℝ) / (α * γ) := by
        have heq : (S.card : ℝ) * α / (2 * γ) = ((T.card : ℝ) / 2) / (α * γ) := by
          rw [← hmα]; field_simp [hα.ne', hγ0.ne']
        rw [heq]; exact div_le_div_of_nonneg_right hrem (by positivity)
      have hrw : (S.card : ℝ) * (α * γ) - (S.card : ℝ) * α / (2 * γ) =
          (S.card : ℝ) * α * (γ - 1 / (2 * γ)) := by ring
      linarith
    have hA'card : (S.card : ℝ) / (4 * γ ^ 2) ≤ (A'.card : ℝ) := by
      rw [hA'c, ← Fintype.card_coe S]
      exact card_filter_le_of_sum_decrement
        (fun i ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) hα hγ1
        (by rwa [Fintype.card_coe])
    have hA'subS : ∀ x : A', x.1 ∈ S := fun x ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.2; exact hi ▸ i.2
    have hA'norm : ∀ x : A',
        dotProduct (U₁ ⟨x.1, hA'subS x⟩) (U₁ ⟨x.1, hA'subS x⟩) ≤ α * (γ - 1 / (4 * γ)) := by
      intro x
      obtain ⟨i, hi, hval⟩ := Finset.mem_image.mp x.2
      have hieq : (⟨x.1, hA'subS x⟩ : S) = i := Subtype.ext hval.symm
      rw [hieq]; exact (Finset.mem_filter.mp hi).2
    have hA'_size := hcard_S (hcard_ratio hm₀.le (by positivity) h4γ_le_8γ hA'card)
    have hT₁_size := hcard_T (hcard_ratio hn₀.le (by norm_num) h4_le_8γ hT₁4)
    refine ⟨A', T₁, hA'_size, hT₁_size, ?_, ?_⟩
    · -- Bound `gamma2 (M[A' × T₁]) ≤ √((γ - 1/(4γ)) * γ) ≤ γ - 1/(16γ)`.
      let Uf : Matrix A' (Fin d) ℝ := Matrix.of fun x ↦ U₁ ⟨x.1, hA'subS x⟩
      let Vf : Matrix (Fin d) T₁ ℝ := Matrix.of fun a y ↦ V₀ y.1 a
      have hUVf : Uf * Vf = M.submatrix (fun x : A' ↦ x.1) (fun y : T₁ ↦ y.1) := by
        ext x y; simpa [Uf, Vf, Matrix.mul_apply, dotProduct] using hfac₁ ⟨x.1, hA'subS x⟩ y.1 y.2
      have hUf : rowL2Norm Uf ≤ √(α * (γ - 1 / (4 * γ))) :=
        (rowL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun x ↦
          Real.sqrt_le_sqrt (by simpa [Uf, dotProduct, sq] using hA'norm x)
      have hVf : colL2Norm Vf ≤ √(α⁻¹ * γ) :=
        (colL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun y ↦
          Real.sqrt_le_sqrt (by simpa [Vf, dotProduct, sq] using hVnorm₀ y.1 (hT₁sub y.2))
      have hprod : √(α * (γ - 1 / (4 * γ))) * √(α⁻¹ * γ) = √((γ - 1 / (4 * γ)) * γ) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [hα.ne']
      calc gamma2 (M.submatrix (fun x : A' ↦ x.1) (fun y : T₁ ↦ y.1))
          ≤ rowL2Norm Uf * colL2Norm Vf := gamma2_le_of_factorization Uf Vf hUVf.symm
        _ ≤ √(α * (γ - 1 / (4 * γ))) * √(α⁻¹ * γ) :=
            mul_le_mul hUf hVf (colL2Norm_nonneg Vf) (Real.sqrt_nonneg _)
        _ = √((γ - 1 / (4 * γ)) * γ) := hprod
        _ ≤ γ - 1 / (16 * γ) := sqrt_decrement_le hγ1
    · -- Density `≤ 1 / 2`: every row `x ∈ A'` has `≤ 0.1 * T.card ≤ 0.4 * T₁.card ≤ 0.5 * T₁.card`.
      have hA'pos : (0 : ℝ) < A'.card := lt_of_lt_of_le (by positivity) hA'card
      have hT₁pos : (0 : ℝ) < T₁.card := lt_of_lt_of_le (by positivity) hT₁4
      rw [matrixDensity_eq_div, oneCount_submatrix, Fintype.card_coe, Fintype.card_coe,
        div_le_iff₀ (mul_pos hA'pos hT₁pos)]
      have hrow' : ∀ i ∈ A', ∑ j ∈ T₁, M i j ≤ (1 / 2 : ℝ) * (T₁.card : ℝ) := fun i hi ↦ by
        have hiS : i ∈ S := hA'subS ⟨i, hi⟩
        have h1 : ∑ j ∈ T₁, M i j ≤ (1 / 10 : ℝ) * T.card :=
          (Finset.sum_le_sum_of_subset_of_nonneg hT₁sub fun j _ _ ↦ hM.nonneg i j).trans
            (hrow_deg i hiS)
        linarith
      calc rectSum M A' T₁ ≤ (A'.card : ℝ) * ((1 / 2 : ℝ) * (T₁.card : ℝ)) := by
            simpa [rectSum_eq_sum] using Finset.sum_le_card_nsmul A' (fun i ↦ ∑ j ∈ T₁,
              M i j) _ hrow'
        _ = 1 / 2 * ((A'.card : ℝ) * (T₁.card : ℝ)) := by ring
  · -- Step 4: Phase 1 ended with `T₁.card ≥ T.card / 2` and no brilliant rows. Run Phase 2!
    let W₀ : T₁ → Fin d → ℝ := fun j ↦ V₀ j.1
    have hWsum₀ : (∑ j : T₁, dotProduct (W₀ j) (W₀ j)) ≤
        (T₁.card : ℝ) * (α⁻¹ * γ) - ((S.card - S.card : ℕ) : ℝ) / (α⁻¹ * γ) := by
      simpa using (Finset.sum_le_card_nsmul Finset.univ (fun j : T₁ ↦ dotProduct (W₀ j) (W₀ j))
        (α⁻¹ * γ) fun j _ ↦ hVnorm₀ j.1 (hT₁sub j.2))
    obtain ⟨S₂, hs₂, W₂, hS₂4, hfac₂, hWnorm₂, hWsum₂, hcase₂⟩ :=
      phase2_elim_cols hM (S := S) (T₁ := T₁) (U₁ := U₁)
        (mul_pos (inv_pos.mpr hα) hγ0)
        (fun j hj ↦ hcol_deg j (hT₁sub hj)) hno_row
        T₁.card S Finset.Subset.rfl W₀ ((Finset.card_le_univ _).trans (by simp))
        (by linarith) (fun i j ↦ hfac₁ i j.1 j.2)
        (fun j ↦ hVnorm₀ j.1 (hT₁sub j.2)) hWsum₀
    rcases hcase₂ with hzero | hS₂lt
    · -- Case (a): `M[S₂ × T₁] = 0`!
      have hMsub0 : M.submatrix (fun i : S₂ ↦ i.1) (fun j : T₁ ↦ j.1) = 0 := by
        ext i j; exact hzero i.1 i.2 j.1 j.2
      refine ⟨S₂, T₁,
        hcard_S (hcard_ratio hm₀.le (by norm_num) h4_le_8γ hS₂4),
        hcard_T (hcard_ratio hn₀.le (by norm_num) h2_le_8γ hT₁ge),
        by rw [hMsub0, gamma2_zero]; exact hγ_dec_nn,
        by rw [hMsub0]; simp [matrixDensity_eq_div, oneCount_eq_sum]⟩
    · -- Case (c): `S₂.card < S.card / 2`. Filter low-norm columns of `W₂`!
      let B'sub : Finset T₁ :=
        Finset.univ.filter fun j : T₁ ↦ dotProduct (W₂ j) (W₂ j) ≤ α⁻¹ * (γ - 1 / (4 * γ))
      let B' : Finset n := B'sub.image Subtype.val
      have hB'c : B'.card = B'sub.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hrem : (S.card : ℝ) / 2 ≤ ((S.card - S₂.card : ℕ) : ℝ) := by
        have hcast : (S₂.card : ℝ) + ((S.card - S₂.card : ℕ) : ℝ) = S.card := by
          exact_mod_cast Nat.add_sub_of_le (Finset.card_le_card hs₂)
        linarith
      have hT₁le : (T₁.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card hT₁sub
      have hWsum_bound : (∑ j : T₁, dotProduct (W₂ j) (W₂ j)) ≤
          (T₁.card : ℝ) * α⁻¹ * (γ - 1 / (2 * γ)) := by
        have hdiv : (T₁.card : ℝ) * α⁻¹ / (2 * γ) ≤ ((S.card - S₂.card : ℕ) : ℝ) / (α⁻¹ * γ) := by
          have h1 : (T₁.card : ℝ) * α⁻¹ / (2 * γ) ≤ (T.card : ℝ) * α⁻¹ / (2 * γ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hT₁le (inv_pos.mpr hα).le) (by positivity)
          have h2 : (T.card : ℝ) * α⁻¹ / (2 * γ) = ((S.card : ℝ) / 2) / (α⁻¹ * γ) := by
            rw [← hmα]; field_simp [hα.ne', hγ0.ne']
          exact h1.trans (h2 ▸ div_le_div_of_nonneg_right hrem (by positivity))
        have hrw : (T₁.card : ℝ) * (α⁻¹ * γ) - (T₁.card : ℝ) * α⁻¹ / (2 * γ) =
            (T₁.card : ℝ) * α⁻¹ * (γ - 1 / (2 * γ)) := by ring
        linarith
      have hB'card : (T₁.card : ℝ) / (4 * γ ^ 2) ≤ (B'.card : ℝ) := by
        rw [hB'c, ← Fintype.card_coe T₁]
        exact card_filter_le_of_sum_decrement
          (fun j ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (inv_pos.mpr hα) hγ1
          (by rwa [Fintype.card_coe])
      have hB'card_T : (T.card : ℝ) / (8 * γ ^ 2) ≤ (B'.card : ℝ) := by
        calc (T.card : ℝ) / (8 * γ ^ 2) = ((T.card : ℝ) / 2) / (4 * γ ^ 2) := by ring
          _ ≤ (T₁.card : ℝ) / (4 * γ ^ 2) := div_le_div_of_nonneg_right hT₁ge (by positivity)
          _ ≤ (B'.card : ℝ) := hB'card
      have hB'subT₁ : ∀ y : B', y.1 ∈ T₁ := fun y ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp y.2; exact hj ▸ j.2
      have hB'norm : ∀ y : B',
          dotProduct (W₂ ⟨y.1, hB'subT₁ y⟩) (W₂ ⟨y.1, hB'subT₁ y⟩) ≤
            α⁻¹ * (γ - 1 / (4 * γ)) := fun y ↦ by
        obtain ⟨j, hj, hval⟩ := Finset.mem_image.mp y.2
        have hjeq : (⟨y.1, hB'subT₁ y⟩ : T₁) = j := Subtype.ext hval.symm
        rw [hjeq]; exact (Finset.mem_filter.mp hj).2
      refine ⟨S₂, B',
        hcard_S (hcard_ratio hm₀.le (by norm_num) h4_le_8γ hS₂4),
        hcard_T hB'card_T, ?_, ?_⟩
      · -- Bound `gamma2 (M[S₂ × B']) ≤ γ - 1 / (16 * γ)`.
        let Uf : Matrix S₂ (Fin d) ℝ := Matrix.of fun x ↦ U₁ ⟨x.1, hs₂ x.2⟩
        let Vf : Matrix (Fin d) B' ℝ := Matrix.of fun a y ↦ W₂ ⟨y.1, hB'subT₁ y⟩ a
        have hUVf : Uf * Vf = M.submatrix (fun x : S₂ ↦ x.1) (fun y : B' ↦ y.1) := by
          ext x y; simpa [Uf, Vf, Matrix.mul_apply, dotProduct] using hfac₂ x ⟨y.1, hB'subT₁ y⟩
        have hUf : rowL2Norm Uf ≤ √(α * γ) :=
          (rowL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun x ↦
            Real.sqrt_le_sqrt (by simpa [Uf, dotProduct, sq] using hUnorm₁ ⟨x.1, hs₂ x.2⟩)
        have hVf : colL2Norm Vf ≤ √(α⁻¹ * (γ - 1 / (4 * γ))) :=
          (colL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun y ↦
            Real.sqrt_le_sqrt (by simpa [Vf, dotProduct, sq] using hB'norm y)
        have hprod : √(α * γ) * √(α⁻¹ * (γ - 1 / (4 * γ))) = √((γ - 1 / (4 * γ)) * γ) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hα.ne']
        calc gamma2 (M.submatrix (fun x : S₂ ↦ x.1) (fun y : B' ↦ y.1))
            ≤ rowL2Norm Uf * colL2Norm Vf := gamma2_le_of_factorization Uf Vf hUVf.symm
          _ ≤ √(α * γ) * √(α⁻¹ * (γ - 1 / (4 * γ))) :=
              mul_le_mul hUf hVf (colL2Norm_nonneg Vf) (Real.sqrt_nonneg _)
          _ = √((γ - 1 / (4 * γ)) * γ) := hprod
          _ ≤ γ - 1 / (16 * γ) := sqrt_decrement_le hγ1
      · -- Density `≤ 1 / 2`: every column in `B'` has `≤ 0.1 * S.card ≤ 0.5 * S₂.card` ones.
        have hS₂pos : (0 : ℝ) < S₂.card := lt_of_lt_of_le (by positivity) hS₂4
        have hB'pos : (0 : ℝ) < B'.card := lt_of_lt_of_le (by positivity) hB'card_T
        rw [matrixDensity_eq_div, oneCount_submatrix, Fintype.card_coe, Fintype.card_coe,
          div_le_iff₀ (mul_pos hS₂pos hB'pos)]
        have hsw : rectSum M S₂ B' = ∑ j ∈ B', ∑ i ∈ S₂, M i j := Finset.sum_comm
        rw [hsw]
        have hcol' : ∀ j ∈ B', ∑ i ∈ S₂, M i j ≤ (1 / 2 : ℝ) * (S₂.card : ℝ) := fun j hj ↦ by
          have hjT : j ∈ T := hT₁sub (hB'subT₁ ⟨j, hj⟩)
          have h1 : ∑ i ∈ S₂, M i j ≤ (1 / 10 : ℝ) * S.card :=
            (Finset.sum_le_sum_of_subset_of_nonneg hs₂ fun i _ _ ↦ hM.nonneg i j).trans
              (hcol_deg j hjT)
          linarith
        calc ∑ j ∈ B', ∑ i ∈ S₂, M i j
            ≤ (B'.card : ℝ) * ((1 / 2 : ℝ) * (S₂.card : ℝ)) := by
              simpa using Finset.sum_le_card_nsmul B' (fun j ↦ ∑ i ∈ S₂, M i j) _ hcol'
          _ = 1 / 2 * ((S₂.card : ℝ) * (B'.card : ℝ)) := by ring

/-- **Lemma 5.3 (`lemma:main`)**: every `n × n` nonzero Boolean matrix `M` with `gamma2 M ≤ γ` and
`matrixDensity M ≤ 1 / 2` contains an `m' × m'` submatrix `N = M[A × B]` (`A.card = B.card = m'`)
such that `gamma2 N ≤ γ - 1 / (16 * γ)`, `2^{-C γ} * n ≤ m'`, and `matrixDensity N ≤ 1 / 2`. -/
theorem lemma_main [Fintype V] {M : Matrix V V ℝ} (hM : IsBooleanMatrix M) (hM0 : M ≠ 0)
    {γ : ℝ} (hγ : gamma2 M ≤ γ) (hp : matrixDensity M ≤ 1 / 2) :
    ∃ (A B : Finset V),
      A.card = B.card ∧
      (2 : ℝ) ^ (-(mainDecrementConst * γ)) * (Fintype.card V : ℝ) ≤ (A.card : ℝ) ∧
      gamma2 (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) ≤ γ - 1 / (16 * γ) ∧
      matrixDensity (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) ≤ 1 / 2 := by
  classical
  obtain ⟨A₀, B₀, hA₀, hB₀, hγ₀, hp₀⟩ := lemma_main_rect hM hM0 hγ hp
  let k := min A₀.card B₀.card
  obtain ⟨A, hAA₀, hAc, hAsum⟩ :=
    exists_subset_card_sum_le (fun i ↦ ∑ j ∈ B₀, M i j) (A₀.card - k) A₀ k rfl (min_le_left _ _)
  obtain ⟨B, hBB₀, hBc, hBsum⟩ :=
    exists_subset_card_sum_le (fun j ↦ ∑ i ∈ A, M i j) (B₀.card - k) B₀ k rfl (min_le_right _ _)
  have hk_ge : (2 : ℝ) ^ (-(mainDecrementConst * γ)) * (Fintype.card V : ℝ) ≤ (k : ℝ) := by
    simp only [k, Nat.cast_min]; exact le_min hA₀ hB₀
  refine ⟨A, B, hAc.trans hBc.symm, hAc ▸ hk_ge, ?_, ?_⟩
  · have hsub : M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1) =
        (M.submatrix (fun i : A₀ ↦ i.1) (fun j : B₀ ↦ j.1)).submatrix
          (fun i : A ↦ ⟨i.1, hAA₀ i.2⟩) (fun j : B ↦ ⟨j.1, hBB₀ j.2⟩) := rfl
    rw [hsub]; exact (gamma2_submatrix_le _ _ _).trans hγ₀
  · by_cases hk0 : k = 0
    · simp [matrixDensity_eq_div, Fintype.card_coe, hAc, hk0]
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hA₀pos : (0 : ℝ) < A₀.card := lt_of_lt_of_le hkpos (by exact_mod_cast min_le_left _ _)
    have hB₀pos : (0 : ℝ) < B₀.card := lt_of_lt_of_le hkpos (by exact_mod_cast min_le_right _ _)
    rw [matrixDensity_eq_div, oneCount_submatrix, Fintype.card_coe, Fintype.card_coe, hAc, hBc,
      div_le_iff₀ (mul_pos hkpos hkpos)]
    rw [matrixDensity_eq_div, oneCount_submatrix, Fintype.card_coe, Fintype.card_coe,
      div_le_iff₀ (mul_pos hA₀pos hB₀pos)] at hp₀
    have h1 : rectSum M A B * (B₀.card : ℝ) ≤ rectSum M A B₀ * (k : ℝ) := by
      have hsw : ∀ X : Finset V, (∑ j ∈ X, ∑ i ∈ A, M i j) = rectSum M A X :=
        fun _ ↦ Finset.sum_comm
      rwa [hsw B, hsw B₀] at hBsum
    have h2 : rectSum M A B₀ * (A₀.card : ℝ) ≤ rectSum M A₀ B₀ * (k : ℝ) := hAsum
    have hmul : rectSum M A B * ((A₀.card : ℝ) * B₀.card) ≤
        (1 / 2 * ((k : ℝ) * k)) * ((A₀.card : ℝ) * B₀.card) := by
      calc rectSum M A B * ((A₀.card : ℝ) * B₀.card)
          = (rectSum M A B * B₀.card) * A₀.card := by ring
        _ ≤ (rectSum M A B₀ * k) * A₀.card := mul_le_mul_of_nonneg_right h1 hA₀pos.le
        _ = (rectSum M A B₀ * A₀.card) * k := by ring
        _ ≤ (rectSum M A₀ B₀ * k) * k := mul_le_mul_of_nonneg_right h2 hkpos.le
        _ ≤ (1 / 2 * ((A₀.card : ℝ) * B₀.card) * k) * k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp₀ hkpos.le) hkpos.le
        _ = (1 / 2 * ((k : ℝ) * k)) * ((A₀.card : ℝ) * B₀.card) := by ring
    exact le_of_mul_le_mul_right hmul (mul_pos hA₀pos hB₀pos)

/-! ### Theorem 5.2, Theorem 1.1, Corollary 1.2, Corollary 1.3, and Theorem 2.4 -/

/-- Explicit universal constant `C_az > 0` in Theorem 5.2 (`thm:all_zero`). -/
noncomputable def allZeroConst : ℝ :=
  17 * mainDecrementConst

/-- Positivity of `allZeroConst`. -/
theorem allZeroConst_pos : 0 < allZeroConst := by
  unfold allZeroConst; linarith [mainDecrementConst_pos]

/-- Inductive iteration of `lemma_main_rect` decrementing `γ_cur ≤ γ` by at least `1 / (16 γ)` per
step until an all-zeros submatrix is reached. -/
private theorem iterate_lemma_main_rect (steps : ℕ) :
    ∀ {m n : Type*} [Fintype m] [Fintype n] {M : Matrix m n ℝ}, IsBooleanMatrix M →
      ∀ {γ γc : ℝ}, 0 < γ → γc ≤ γ → γc ≤ (steps : ℝ) / (16 * γ) →
        gamma2 M ≤ γc → matrixDensity M ≤ 1 / 2 →
        ∃ (A : Finset m) (B : Finset n),
          (2 : ℝ) ^ (-((steps : ℝ) * mainDecrementConst * γ)) *
            (Fintype.card m : ℝ) ≤ (A.card : ℝ) ∧
          (2 : ℝ) ^ (-((steps : ℝ) * mainDecrementConst * γ)) *
            (Fintype.card n : ℝ) ≤ (B.card : ℝ) ∧
          IsConstantRect M A B 0 := by
  induction steps with
  | zero =>
    intro m n _ _ M _ γ γc _ _ hsteps hγM _
    simp only [Nat.cast_zero, zero_div] at hsteps
    have hM0 : M = 0 := gamma2_eq_zero_iff.mp (le_antisymm (hγM.trans hsteps) (gamma2_nonneg M))
    exact ⟨Finset.univ, Finset.univ, by simp, by simp, fun i _ j _ ↦ by simp [hM0]⟩
  | succ s ih =>
    intro m n _ _ M hM γ γc hγ0 hγc_le hsteps hγM hp
    classical
    have hCm : 0 < mainDecrementConst := mainDecrementConst_pos
    by_cases hM0 : M = 0
    · have hnn : 0 ≤ ((s + 1 : ℕ) : ℝ) * mainDecrementConst * γ := by positivity
      have hpow_le : (2 : ℝ) ^ (-(((s + 1 : ℕ) : ℝ) * mainDecrementConst * γ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr hnn)
      exact ⟨Finset.univ, Finset.univ,
        by simpa using mul_le_of_le_one_left (Nat.cast_nonneg _) hpow_le,
        by simpa using mul_le_of_le_one_left (Nat.cast_nonneg _) hpow_le,
        fun i _ j _ ↦ by simp [hM0]⟩
    have hγc0 : 0 < γc := lt_of_lt_of_le zero_lt_one
      ((one_le_gamma2_of_boolean_ne_zero hM hM0).trans hγM)
    obtain ⟨A₁, B₁, hA₁, hB₁, hγ₁, hp₁⟩ := lemma_main_rect hM hM0 hγM hp
    have hdec : γc - 1 / (16 * γc) ≤ γc - 1 / (16 * γ) := by
      have : 1 / (16 * γ) ≤ 1 / (16 * γc) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      linarith
    have hsteps' : γc - 1 / (16 * γ) ≤ (s : ℝ) / (16 * γ) := by
      rw [Nat.cast_add, Nat.cast_one, add_div] at hsteps; linarith
    obtain ⟨A₂, B₂, hA₂, hB₂, hzero⟩ :=
      ih (hM.submatrix (fun i : A₁ ↦ i.1) (fun j : B₁ ↦ j.1)) hγ0
        (by linarith [show 0 < 1 / (16 * γ) by positivity] : γc - 1 / (16 * γ) ≤ γ)
        hsteps' (hγ₁.trans hdec) hp₁
    let A : Finset m := A₂.image Subtype.val
    let B : Finset n := B₂.image Subtype.val
    have hAc : A.card = A₂.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hBc : B.card = B₂.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hpow_step : (2 : ℝ) ^ (-(((s + 1 : ℕ) : ℝ) * mainDecrementConst * γ)) ≤
        (2 : ℝ) ^ (-((s : ℝ) * mainDecrementConst * γ)) *
          (2 : ℝ) ^ (-(mainDecrementConst * γc)) := by
      rw [← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      push_cast
      have : mainDecrementConst * γc ≤ mainDecrementConst * γ :=
        mul_le_mul_of_nonneg_left hγc_le hCm.le
      linarith
    refine ⟨A, B, ?_, ?_, ?_⟩
    · rw [hAc]; simp only [Fintype.card_coe] at hA₂
      calc (2 : ℝ) ^ (-(((s + 1 : ℕ) : ℝ) * mainDecrementConst * γ)) * (Fintype.card m : ℝ)
          ≤ (2 : ℝ) ^ (-((s : ℝ) * mainDecrementConst * γ)) *
              ((2 : ℝ) ^ (-(mainDecrementConst * γc)) * (Fintype.card m : ℝ)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hpow_step (Nat.cast_nonneg _)
        _ ≤ (2 : ℝ) ^ (-((s : ℝ) * mainDecrementConst * γ)) * (A₁.card : ℝ) :=
            mul_le_mul_of_nonneg_left hA₁ (by positivity)
        _ ≤ (A₂.card : ℝ) := hA₂
    · rw [hBc]; simp only [Fintype.card_coe] at hB₂
      calc (2 : ℝ) ^ (-(((s + 1 : ℕ) : ℝ) * mainDecrementConst * γ)) * (Fintype.card n : ℝ)
          ≤ (2 : ℝ) ^ (-((s : ℝ) * mainDecrementConst * γ)) *
              ((2 : ℝ) ^ (-(mainDecrementConst * γc)) * (Fintype.card n : ℝ)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hpow_step (Nat.cast_nonneg _)
        _ ≤ (2 : ℝ) ^ (-((s : ℝ) * mainDecrementConst * γ)) * (B₁.card : ℝ) :=
            mul_le_mul_of_nonneg_left hB₁ (by positivity)
        _ ≤ (B₂.card : ℝ) := hB₂
    · intro i hi j hj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
      exact hzero x hx y hy

/-- Rectangular form of **Theorem 5.2 (`thm:all_zero`)**: every `m × n` Boolean matrix `M` with
`gamma2 M ≤ γ` and `matrixDensity M ≤ 1 / 2` contains an all-zeros submatrix `M[A × B]` with
`|A| ≥ 2^{-C γ^3} |m|` and `|B| ≥ 2^{-C γ^3} |n|`. -/
theorem thm_all_zero_rect [Fintype m] [Fintype n] {M : Matrix m n ℝ} (hM : IsBooleanMatrix M)
    {γ : ℝ} (hγ : gamma2 M ≤ γ) (hp : matrixDensity M ≤ 1 / 2) :
    ∃ (A : Finset m) (B : Finset n),
      (2 : ℝ) ^ (-(allZeroConst * γ ^ 3)) * (Fintype.card m : ℝ) ≤ (A.card : ℝ) ∧
      (2 : ℝ) ^ (-(allZeroConst * γ ^ 3)) * (Fintype.card n : ℝ) ≤ (B.card : ℝ) ∧
      IsConstantRect M A B 0 := by
  have hγ_nn : 0 ≤ γ := (gamma2_nonneg M).trans hγ
  have hC : 0 < allZeroConst := allZeroConst_pos
  have hCm : 0 < mainDecrementConst := mainDecrementConst_pos
  by_cases hM0 : M = 0
  · have hpow_le : (2 : ℝ) ^ (-(allZeroConst * γ ^ 3)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by nlinarith [pow_nonneg hγ_nn 3])
    exact ⟨Finset.univ, Finset.univ,
      by simpa using mul_le_of_le_one_left (Nat.cast_nonneg _) hpow_le,
      by simpa using mul_le_of_le_one_left (Nat.cast_nonneg _) hpow_le,
      fun i _ j _ ↦ by simp [hM0]⟩
  have hγ1 : 1 ≤ γ := (one_le_gamma2_of_boolean_ne_zero hM hM0).trans hγ
  have hγ0 : 0 < γ := by linarith
  let steps : ℕ := Nat.ceil (16 * γ ^ 2)
  have hsteps : γ ≤ (steps : ℝ) / (16 * γ) := by
    rw [le_div_iff₀ (by positivity)]
    exact (show γ * (16 * γ) = 16 * γ ^ 2 by ring) ▸ Nat.le_ceil _
  obtain ⟨A, B, hA, hB, hzero⟩ := iterate_lemma_main_rect steps hM hγ0 le_rfl hsteps hγ hp
  have hsteps_le : (steps : ℝ) ≤ 17 * γ ^ 2 := by
    have h1 : (steps : ℝ) < 16 * γ ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ γ ^ 2 := by nlinarith
    linarith
  have hpow : (2 : ℝ) ^ (-(allZeroConst * γ ^ 3)) ≤
      (2 : ℝ) ^ (-((steps : ℝ) * mainDecrementConst * γ)) := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hmul : (steps : ℝ) * (mainDecrementConst * γ) ≤
        (17 * γ ^ 2) * (mainDecrementConst * γ) :=
      mul_le_mul_of_nonneg_right hsteps_le (by positivity)
    unfold allZeroConst; linarith [show (17 * γ ^ 2) * (mainDecrementConst * γ) =
      17 * mainDecrementConst * γ ^ 3 by ring]
  exact ⟨A, B,
    (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans hA,
    (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans hB, hzero⟩

/-- **Theorem 5.2 (`thm:all_zero`)**: every `n × n` Boolean matrix `M` with `gamma2 M ≤ γ` and
`matrixDensity M ≤ 1 / 2` contains a `t × t` all-zeros submatrix `M[A × B]` (`A.card = B.card = t`)
with `t ≥ 2^{-C γ^3} * n`. -/
theorem thm_all_zero [Fintype V] {M : Matrix V V ℝ} (hM : IsBooleanMatrix M)
    {γ : ℝ} (hγ : gamma2 M ≤ γ) (hp : matrixDensity M ≤ 1 / 2) :
    ∃ (A B : Finset V),
      A.card = B.card ∧
      (2 : ℝ) ^ (-(allZeroConst * γ ^ 3)) * (Fintype.card V : ℝ) ≤ (A.card : ℝ) ∧
      IsConstantRect M A B 0 := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hzero⟩ := thm_all_zero_rect hM hγ hp
  let t := min A₀.card B₀.card
  obtain ⟨A, hAA₀, hAc⟩ := Finset.exists_subset_card_eq (min_le_left A₀.card B₀.card)
  obtain ⟨B, hBB₀, hBc⟩ := Finset.exists_subset_card_eq (min_le_right A₀.card B₀.card)
  refine ⟨A, B, hAc.trans hBc.symm, ?_, fun i hi j hj ↦ hzero i (hAA₀ hi) j (hBB₀ hj)⟩
  rw [hAc, Nat.cast_min]; exact le_min hA₀ hB₀

/-- Explicit universal constant `C_mr > 0` in Theorem 1.1 (`thm:mono_rectangle`). -/
noncomputable def monoRectConst : ℝ :=
  8 * allZeroConst

/-- Positivity of `monoRectConst`. -/
theorem monoRectConst_pos : 0 < monoRectConst := by
  unfold monoRectConst; linarith [allZeroConst_pos]

/-- **Theorem 1.1 (`thm:mono_rectangle`, Main Theorem)**: there exists an absolute constant `C > 0`
(`monoRectConst`) such that every `m × n` Boolean matrix `M` with `gamma2 M ≤ γ` contains an
all-zeros or all-ones submatrix `M[A × B]` with `|A| ≥ 2^{-C γ^3} |m|` and
`|B| ≥ 2^{-C γ^3} |n|`. -/
theorem thm_mono_rectangle [Fintype m] [Fintype n] {M : Matrix m n ℝ} (hM : IsBooleanMatrix M)
    {γ : ℝ} (hγ : gamma2 M ≤ γ) :
    ∃ (A : Finset m) (B : Finset n),
      (2 : ℝ) ^ (-(monoRectConst * γ ^ 3)) * (Fintype.card m : ℝ) ≤ (A.card : ℝ) ∧
      (2 : ℝ) ^ (-(monoRectConst * γ ^ 3)) * (Fintype.card n : ℝ) ≤ (B.card : ℝ) ∧
      (IsConstantRect M A B 0 ∨ IsConstantRect M A B 1) := by
  have hγ_nn : 0 ≤ γ := (gamma2_nonneg M).trans hγ
  have hC : 0 < allZeroConst := allZeroConst_pos
  by_cases hp : matrixDensity M ≤ 1 / 2
  · obtain ⟨A, B, hA, hB, hzero⟩ := thm_all_zero_rect hM hγ hp
    have hpow : (2 : ℝ) ^ (-(monoRectConst * γ ^ 3)) ≤ (2 : ℝ) ^ (-(allZeroConst * γ ^ 3)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (by unfold monoRectConst; nlinarith [pow_nonneg hγ_nn 3])
    exact ⟨A, B,
      (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans hA,
      (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans hB, Or.inl hzero⟩
  · push Not at hp
    have hM0 : M ≠ 0 := fun h0 ↦ by simp [matrixDensity_eq_div, oneCount_eq_sum, h0] at hp; linarith
    have : Nonempty m := by
      by_contra hm; rw [not_nonempty_iff] at hm; exact hM0 (by ext i; exact hm.elim i)
    have : Nonempty n := by
      by_contra hn; rw [not_nonempty_iff] at hn; exact hM0 (by ext _ j; exact hn.elim j)
    have hγ1 : 1 ≤ γ := (one_le_gamma2_of_boolean_ne_zero hM hM0).trans hγ
    let M' : Matrix m n ℝ := onesMatrix m n - M
    have hM' : IsBooleanMatrix M' := fun i j ↦ by
      rcases hM i j with h | h <;> simp [M', h]
    have hγ' : gamma2 M' ≤ 2 * γ := by
      have heqJ : onesMatrix m n = Matrix.of fun _ _ ↦ (1 : ℝ) := by ext; simp
      have h1 : gamma2 (onesMatrix m n) ≤ 1 := heqJ ▸ gamma2_ones_le_one
      linarith [gamma2_sub_le (onesMatrix m n) M]
    have hp' : matrixDensity M' ≤ 1 / 2 := by
      have hsum : oneCount M' = (Fintype.card m : ℝ) * Fintype.card n - oneCount M := by
        simp [oneCount_eq_sum, M', Finset.sum_sub_distrib]
      have hpos : 0 < (Fintype.card m : ℝ) * Fintype.card n :=
        mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
      rw [matrixDensity_eq_div, hsum, sub_div, div_self hpos.ne']
      change 1 - matrixDensity M ≤ 1 / 2
      linarith
    obtain ⟨A, B, hA, hB, hzero⟩ := thm_all_zero_rect hM' hγ' hp'
    have heq : allZeroConst * (2 * γ) ^ 3 = monoRectConst * γ ^ 3 := by
      unfold monoRectConst; ring
    rw [heq] at hA hB
    refine ⟨A, B, hA, hB, Or.inr fun i hi j hj ↦ ?_⟩
    have h0 := hzero i hi j hj
    simp only [M', Matrix.sub_apply, onesMatrix_apply] at h0
    linarith

end Papers.arxiv_2506_23989
