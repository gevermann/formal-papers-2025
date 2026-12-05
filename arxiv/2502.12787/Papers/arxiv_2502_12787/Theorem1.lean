module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingzeng Wu, Xiangshuai Dong, Huazhong Lü,
   "Brualdi-Goldwasser-Michael problem for maximum permanents of {\rm(0,1)}-matrices",
   arXiv:2502.12787, https://arxiv.org/abs/2502.12787. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatchingEnumeration.BregmanEquality
public import Papers.arxiv_2502_12787.Defs

/-!
# Brégman–Minc Bound, Lemma 2.1, Theorem 1.8, Ryser's Conjecture, and Case (I)(i)

This module formalizes the Brégman–Minc inequality and equality characterizations on `Fin n`
(`bregman_minc_theorem`, `bregman_minc_eq_iff`, and the permutation-matrix direct-sum form
`bregman_minc_eq_directSum_iff`), the strict discrete log-concavity of the Brégman weight function
(`lemma2_1`), the extremal theorem for divisibility-compatible `(0, 1)`-matrix classes
(`theorem1_8`, proved for all `n : ℕ`) together with a concrete non-vacuity instantiation
(`theorem1_8_nonvacuity`), Ryser's conjecture for `k`-regular `(0, 1)`-matrices with `k ∣ v`
(`ryser_conjecture`), and Case `(I)(i)` of the `2n + 1 ≤ σ ≤ 3n` classification
(`theorem1_9_I_i`). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_12787

open Equiv Finset Matrix

/-! ### Private auxiliary lemmas -/

private theorem permanent_submatrix_equiv {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R] (e : α ≃ β) (M : Matrix β β R) :
    (M.submatrix e e).permanent = M.permanent := by
  change ∑ σ : Equiv.Perm α, ∏ i : α, M (e (σ i)) (e i) =
    ∑ τ : Equiv.Perm β, ∏ j : β, M (τ j) j
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ ↦ ?_
  refine Fintype.prod_equiv e _ _ fun i ↦ ?_
  simp [Equiv.permCongr_apply]

private theorem bregmanWeight_pow_of_dvd {d m : ℕ} (hd : 0 < d) (hdvd : d ∣ m) :
    Real.bregmanWeight d ^ m = ((d.factorial ^ (m / d) : ℕ) : ℝ) := by
  rw [Real.bregmanWeight_of_pos hd, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg _)]
  conv_lhs => rw [← Nat.div_mul_cancel hdvd]
  push_cast
  rw [mul_left_comm, one_div_mul_cancel (Nat.cast_ne_zero.mpr hd.ne'), mul_one, Real.rpow_natCast]

private theorem bregmanWeight_pow_mul_eq_natCast {n σ k : ℕ}
    (hk : 1 ≤ k) (hdvd1 : (k + 1) ∣ (σ - k * n)) (hdvd2 : k ∣ ((k + 1) * n - σ)) :
    Real.bregmanWeight (k + 1) ^ (σ - k * n) * Real.bregmanWeight k ^ ((k + 1) * n - σ) =
      (((k + 1).factorial ^ ((σ - k * n) / (k + 1)) *
        k.factorial ^ (((k + 1) * n - σ) / k) : ℕ) : ℝ) := by
  rw [bregmanWeight_pow_of_dvd (Nat.succ_pos k) hdvd1, bregmanWeight_pow_of_dvd hk hdvd2]
  push_cast
  rfl

private theorem permanent_eq_zero_of_rowSupportCard_eq_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsZeroOneMatrix A) {i : Fin n}
    (hi : A.rowSupportCard i = 0) : A.permanent = 0 := by
  have hle := Matrix.nat_permanent_le_prod_bregmanWeight_rowSupportCard
    ((isZeroOneMatrix_iff A).mp hA)
  have hzero : ∏ r : Fin n, Real.bregmanWeight (A.rowSupportCard r) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, Real.bregmanWeight_zero])
  rw [hzero] at hle
  have hnat : A.permanent ≤ 0 := by exact_mod_cast hle
  omega

private theorem rowSupportCard_pos_of_permanent_pos {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsZeroOneMatrix A) (hpos : 0 < A.permanent)
    (i : Fin n) : 0 < A.rowSupportCard i := by
  by_contra h0
  have hi : A.rowSupportCard i = 0 := by omega
  have hp := permanent_eq_zero_of_rowSupportCard_eq_zero hA hi
  omega

private theorem rowSupportCard_eq_one_of_sum_eq_card {n : ℕ} (r : Fin n → ℕ)
    (hr : ∀ i, 0 < r i) (hsum : ∑ i : Fin n, r i = n) : ∀ i, r i = 1 := by
  intro i₀
  by_contra hne
  have hge2 : 2 ≤ r i₀ := by have := hr i₀; omega
  have hlt : ∑ _i : Fin n, 1 < ∑ i : Fin n, r i :=
    Finset.sum_lt_sum (fun i _ ↦ hr i) ⟨i₀, Finset.mem_univ i₀, by omega⟩
  simp at hlt
  omega

private theorem card_filter_balanced_eq {n σ k : ℕ} (r : Fin n → ℕ)
    (hsum : ∑ i : Fin n, r i = σ) (hbal : ∀ i, r i = k ∨ r i = k + 1) :
    (Finset.univ.filter fun i : Fin n ↦ r i = k + 1).card = σ - k * n ∧
      (Finset.univ.filter fun i : Fin n ↦ r i = k).card = (k + 1) * n - σ := by
  let S₁ := Finset.univ.filter fun i : Fin n ↦ r i = k + 1
  let S₀ := Finset.univ.filter fun i : Fin n ↦ r i = k
  have hdisj : Disjoint S₁ S₀ := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h0
    omega
  have hunion : S₁ ∪ S₀ = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S₁, S₀]
    exact (hbal i).symm
  have hcard : S₁.card + S₀.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hσ : σ = S₁.card * (k + 1) + S₀.card * k := by
    rw [← hsum, ← hunion, Finset.sum_union hdisj]
    have h1 : ∑ i ∈ S₁, r i = S₁.card * (k + 1) := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        smul_eq_mul]
    have h0 : ∑ i ∈ S₀, r i = S₀.card * k := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        smul_eq_mul]
    rw [h1, h0]
  have hmul1 : S₁.card * (k + 1) + S₀.card * k = k * n + S₁.card := by
    calc S₁.card * (k + 1) + S₀.card * k
        = (S₁.card + S₀.card) * k + S₁.card := by rw [Nat.mul_add_one, Nat.add_mul]; omega
      _ = k * n + S₁.card := by rw [hcard, Nat.mul_comm]
  have hkn : (k + 1) * n = k * n + n := Nat.add_one_mul k n
  change S₁.card = σ - k * n ∧ S₀.card = (k + 1) * n - σ
  constructor <;> omega

private theorem rowSupportCard_matrixK_mem {n σ k : ℕ}
    (hsum : ((σ - k * n) / (k + 1)) * (k + 1) + (((k + 1) * n - σ) / k) * k = n)
    (i : Fin n) :
    (matrixK hsum).rowSupportCard i = k + 1 ∨ (matrixK hsum).rowSupportCard i = k := by
  rw [matrixK_def, Matrix.rowSupportCard_submatrix_equiv]
  exact rowSupportCard_blockDiagAllOnes_mem _ _ _ _

private theorem rowSupportCard_dist_eq_matrixK {n σ k : ℕ}
    (hdvd1 : (k + 1) ∣ (σ - k * n)) (hdvd2 : k ∣ ((k + 1) * n - σ))
    (hsum : ((σ - k * n) / (k + 1)) * (k + 1) + (((k + 1) * n - σ) / k) * k = n)
    {A : Matrix (Fin n) (Fin n) ℕ} (hAsum : ∑ i : Fin n, A.rowSupportCard i = σ)
    (hbal : ∀ i : Fin n, A.rowSupportCard i = k ∨ A.rowSupportCard i = k + 1) :
    ∀ d : ℕ,
      (Finset.univ.filter fun i : Fin n ↦ A.rowSupportCard i = d).card =
        (Finset.univ.filter fun i : Fin n ↦ (matrixK hsum).rowSupportCard i = d).card := by
  have ⟨hc1, hc0⟩ := card_filter_balanced_eq A.rowSupportCard hAsum hbal
  have hk1 : (Finset.univ.filter fun i : Fin n ↦ (matrixK hsum).rowSupportCard i = k + 1).card =
      σ - k * n := by
    rw [card_rowSupportCard_matrixK_succ hsum, Nat.div_mul_cancel hdvd1]
  have hk0 : (Finset.univ.filter fun i : Fin n ↦ (matrixK hsum).rowSupportCard i = k).card =
      (k + 1) * n - σ := by
    rw [card_rowSupportCard_matrixK_eq hsum, Nat.div_mul_cancel hdvd2]
  intro d
  by_cases hd1 : d = k + 1
  · subst hd1
    rw [hc1, hk1]
  · by_cases hd0 : d = k
    · subst hd0
      rw [hc0, hk0]
    · have hA0 : (Finset.univ.filter fun i : Fin n ↦ A.rowSupportCard i = d).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hi
        rcases hbal i with h | h <;> omega
      have hK0 : (Finset.univ.filter fun i : Fin n ↦
          (matrixK hsum).rowSupportCard i = d).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hi
        rcases rowSupportCard_matrixK_mem hsum i with h | h <;> omega
      rw [hA0, hK0]

private theorem transpose_repeatAllOnes (a k : ℕ) :
    (repeatAllOnes a k)ᵀ = repeatAllOnes a k := by
  ext i j
  simp only [Matrix.transpose_apply, repeatAllOnes_apply, eq_comm]

private theorem colSupportCard_repeatAllOnes (a k : ℕ) (j : Fin (a * k)) :
    (repeatAllOnes a k).colSupportCard j = k := by
  rw [← Matrix.rowSupportCard_transpose, transpose_repeatAllOnes, rowSupportCard_repeatAllOnes]

private theorem rectangular_repeatAllOnes (a k : ℕ) (i₁ i₂ j₁ j₂ : Fin (a * k))
    (h11 : repeatAllOnes a k i₁ j₁ = 1) (h21 : repeatAllOnes a k i₂ j₁ = 1)
    (h12 : repeatAllOnes a k i₁ j₂ = 1) :
    repeatAllOnes a k i₂ j₂ = 1 := by
  rw [repeatAllOnes_apply] at h11 h21 h12 ⊢
  split_ifs at h11 h21 h12 ⊢ <;> omega

/-! ### Lemma 2.1: Strict discrete log-concavity of the Brégman weight -/

/-- Strict discrete log-concavity of the Brégman weight function: for integers `m ≥ 2` and
`t ≥ 1`, `bregmanWeight (m + t) * bregmanWeight (m - 1) < bregmanWeight (m + t - 1) *
bregmanWeight m`. -/
theorem lemma2_1 {m t : ℕ} (hm : 2 ≤ m) (ht : 1 ≤ t) :
    Real.bregmanWeight (m + t) * Real.bregmanWeight (m - 1) <
      Real.bregmanWeight (m + t - 1) * Real.bregmanWeight m :=
  Real.bregmanWeight_strict_log_concave hm ht

/-- Explicit factorial-root form of `lemma2_1`: for integers `m ≥ 2` and `t ≥ 1`,
`((m + t - 1)!)^(1 / (m + t - 1)) * (m!)^(1 / m) > ((m + t)!)^(1 / (m + t)) *
((m - 1)!)^(1 / (m - 1))`. -/
theorem lemma2_1_rpow {m t : ℕ} (hm : 2 ≤ m) (ht : 1 ≤ t) :
    (((m + t - 1).factorial : ℝ) ^ (1 / ((m + t - 1 : ℕ) : ℝ))) *
        ((m.factorial : ℝ) ^ (1 / (m : ℝ))) >
      (((m + t).factorial : ℝ) ^ (1 / ((m + t : ℕ) : ℝ))) *
        (((m - 1).factorial : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ))) := by
  have h := lemma2_1 hm ht
  rw [Real.bregmanWeight_of_pos (by omega : 0 < m + t),
    Real.bregmanWeight_of_pos (by omega : 0 < m - 1),
    Real.bregmanWeight_of_pos (by omega : 0 < m + t - 1),
    Real.bregmanWeight_of_pos (by omega : 0 < m)] at h
  exact h

/-! ### Brégman–Minc theorem on `Fin n` -/

/-- Brégman–Minc upper bound for the permanent of an `n × n` `(0, 1)`-matrix. -/
theorem bregman_minc_theorem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) :
    (A.permanent : ℝ) ≤ ∏ i : Fin n, Real.bregmanWeight (A.rowSupportCard i) :=
  Matrix.nat_permanent_le_prod_bregmanWeight_rowSupportCard ((isZeroOneMatrix_iff A).mp hA)

/-- Equality characterization in the Brégman–Minc bound for `(0, 1)`-matrices with positive
permanent: equality holds iff `A` is rectangular (closed under `2 × 2` completions of `1`s). -/
theorem bregman_minc_eq_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) (hpos : 0 < A.permanent) :
    (A.permanent : ℝ) = ∏ i : Fin n, Real.bregmanWeight (A.rowSupportCard i) ↔
      ∀ i₁ i₂ j₁ j₂, A i₁ j₁ = 1 → A i₂ j₁ = 1 → A i₁ j₂ = 1 → A i₂ j₂ = 1 :=
  Matrix.nat_permanent_eq_prod_bregmanWeight_iff ((isZeroOneMatrix_iff A).mp hA) hpos

/-- Direct sum `J_{d₁} ⊕ J_{d₂} ⊕ ⋯ ⊕ J_{d_m}` of square all-ones matrices whose block orders are
listed in `ds : List ℕ`, indexed by `Fin ds.sum`. -/
def directSumAllOnes : (ds : List ℕ) → Matrix (Fin ds.sum) (Fin ds.sum) ℕ
  | [] => Matrix.of fun i _ ↦ i.elim0
  | d :: ds => blockDiagSum (allOnesMatrix d) (directSumAllOnes ds)

@[simp]
theorem directSumAllOnes_nil : directSumAllOnes [] = Matrix.of fun i _ ↦ i.elim0 := by
  rfl

@[simp]
theorem directSumAllOnes_cons (d : ℕ) (ds : List ℕ) :
    directSumAllOnes (d :: ds) = blockDiagSum (allOnesMatrix d) (directSumAllOnes ds) := by
  rfl

private theorem isZeroOneMatrix_directSumAllOnes :
    ∀ ds : List ℕ, IsZeroOneMatrix (directSumAllOnes ds)
  | [] => (isZeroOneMatrix_iff _).mpr fun i _ ↦ i.elim0
  | d :: ds => by
    change IsZeroOneMatrix (blockDiagSum (allOnesMatrix d) (directSumAllOnes ds))
    exact isZeroOneMatrix_blockDiagSum (isZeroOneMatrix_allOnesMatrix d)
      (isZeroOneMatrix_directSumAllOnes ds)

private theorem permanent_directSumAllOnes :
    ∀ ds : List ℕ, (directSumAllOnes ds).permanent = (ds.map Nat.factorial).prod
  | [] => by decide
  | d :: ds => by
    change (blockDiagSum (allOnesMatrix d) (directSumAllOnes ds)).permanent =
      (List.map Nat.factorial (d :: ds)).prod
    rw [permanent_blockDiagSum, permanent_allOnesMatrix,
      permanent_directSumAllOnes ds, List.map_cons, List.prod_cons]

private theorem rectangular_directSumAllOnes :
    ∀ (ds : List ℕ) (i₁ i₂ j₁ j₂ : Fin ds.sum),
      directSumAllOnes ds i₁ j₁ = 1 → directSumAllOnes ds i₂ j₁ = 1 →
      directSumAllOnes ds i₁ j₂ = 1 → directSumAllOnes ds i₂ j₂ = 1
  | [], i₁, _, _, _ => i₁.elim0
  | d :: ds, i₁, i₂, j₁, j₂ => by
    rw [directSumAllOnes_cons]
    refine Fin.addCases (m := d) (n := ds.sum) (fun a₁ ↦ ?_) (fun b₁ ↦ ?_) i₁
    · refine Fin.addCases (m := d) (n := ds.sum) (fun c₁ ↦ ?_) (fun d₁ ↦ ?_) j₁
      · refine Fin.addCases (m := d) (n := ds.sum) (fun a₂ ↦ ?_) (fun b₂ ↦ ?_) i₂
        · refine Fin.addCases (m := d) (n := ds.sum) (fun c₂ ↦ ?_) (fun d₂ ↦ ?_) j₂
          · intro _ _ _
            rw [blockDiagSum_apply_castAdd_castAdd, allOnesMatrix_apply]
          · intro _ _ h12
            rw [blockDiagSum_apply_castAdd_natAdd] at h12; omega
        · intro _ h21 _
          rw [blockDiagSum_apply_natAdd_castAdd] at h21; omega
      · intro h11 _ _
        rw [blockDiagSum_apply_castAdd_natAdd] at h11; omega
    · refine Fin.addCases (m := d) (n := ds.sum) (fun c₁ ↦ ?_) (fun d₁ ↦ ?_) j₁
      · intro h11 _ _
        rw [blockDiagSum_apply_natAdd_castAdd] at h11; omega
      · refine Fin.addCases (m := d) (n := ds.sum) (fun a₂ ↦ ?_) (fun b₂ ↦ ?_) i₂
        · intro _ h21 _
          rw [blockDiagSum_apply_castAdd_natAdd] at h21; omega
        · refine Fin.addCases (m := d) (n := ds.sum) (fun c₂ ↦ ?_) (fun d₂ ↦ ?_) j₂
          · intro _ _ h12
            rw [blockDiagSum_apply_natAdd_castAdd] at h12; omega
          · intro h11 h21 h12
            rw [blockDiagSum_apply_natAdd_natAdd] at h11 h21 h12 ⊢
            exact rectangular_directSumAllOnes ds b₁ b₂ d₁ d₂ h11 h21 h12

private theorem card_rowSupportCard_directSumAllOnes :
    ∀ (ds : List ℕ) (k : ℕ),
      (Finset.univ.filter fun i : Fin ds.sum ↦ (directSumAllOnes ds).rowSupportCard i = k).card =
        ds.count k * k
  | [], k => by simp
  | d :: ds, k => by
    change (Finset.univ.filter fun i : Fin (d + ds.sum) ↦
      (blockDiagSum (allOnesMatrix d) (directSumAllOnes ds)).rowSupportCard i = k).card =
        (d :: ds).count k * k
    have hsplit :
        (Finset.univ.filter fun i : Fin (d + ds.sum) ↦
          (blockDiagSum (allOnesMatrix d) (directSumAllOnes ds)).rowSupportCard i = k).card =
        (Finset.univ.filter fun i : Fin d ↦ d = k).card +
        (Finset.univ.filter fun i : Fin ds.sum ↦
          (directSumAllOnes ds).rowSupportCard i = k).card := by
      have hcard_sum :
          (Finset.univ.filter fun x : Fin d ⊕ Fin ds.sum ↦
            (blockDiagSum (allOnesMatrix d) (directSumAllOnes ds)).rowSupportCard
              (finSumFinEquiv x) = k).card =
          (Finset.univ.filter fun i : Fin (d + ds.sum) ↦
            (blockDiagSum (allOnesMatrix d) (directSumAllOnes ds)).rowSupportCard i = k).card :=
        Finset.card_bij (fun x _ ↦ finSumFinEquiv x)
          (fun x hx ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx)
          (fun _ _ _ _ h ↦ finSumFinEquiv.injective h)
          (fun i hi ↦ ⟨finSumFinEquiv.symm i, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.apply_symm_apply] at hi ⊢
            exact hi, Equiv.apply_symm_apply _ _⟩)
      rw [← hcard_sum]
      rw [show (Finset.univ.filter fun x : Fin d ⊕ Fin ds.sum ↦
            (blockDiagSum (allOnesMatrix d) (directSumAllOnes ds)).rowSupportCard
              (finSumFinEquiv x) = k) =
          (Finset.univ.filter fun i : Fin d ↦ d = k).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (Finset.univ.filter fun i : Fin ds.sum ↦
            (directSumAllOnes ds).rowSupportCard i = k).map ⟨Sum.inr, Sum.inr_injective⟩ by
        ext x
        rcases x with i | i
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right,
            reduceCtorEq, and_false, exists_false, or_false, finSumFinEquiv_apply_left,
            rowSupportCard_blockDiagSum_left, rowSupportCard_allOnesMatrix]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
            Sum.inr.injEq, exists_eq_right, false_or, finSumFinEquiv_apply_right,
            rowSupportCard_blockDiagSum_right]]
      rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx₁ hx₂
      rcases hx₁ with ⟨_, _, rfl⟩
      rcases hx₂ with ⟨_, _, h⟩
      cases h
    rw [hsplit, card_rowSupportCard_directSumAllOnes ds k, List.count_cons]
    by_cases hdk : d = k
    · subst hdk
      simp [Nat.add_mul, Nat.add_comm]
    · simp [hdk]

/-- Conjecture 1.2 (Minc–Brégman equality characterization, `main.tex:89-96`): for an `n × n`
`(0, 1)`-matrix `A` with positive permanent, equality holds in the Brégman–Minc bound if and only
if there exist permutation matrices `P = e₁.permMatrix ℕ` and `Q = e₂.permMatrix ℕ` such that
`P * A * Q` is a direct sum of square all-ones matrices `J_{d₁} ⊕ ⋯ ⊕ J_{d_m}`. -/
theorem bregman_minc_eq_directSum_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) (hpos : 0 < A.permanent) :
    (A.permanent : ℝ) = ∏ i : Fin n, Real.bregmanWeight (A.rowSupportCard i) ↔
      ∃ (ds : List ℕ) (hsum : ds.sum = n) (e₁ e₂ : Equiv.Perm (Fin n)),
        e₁.permMatrix ℕ * A * e₂.permMatrix ℕ =
          (directSumAllOnes ds).submatrix (finCongr hsum.symm) (finCongr hsum.symm) := by
  rw [bregman_minc_eq_iff hA hpos]
  constructor
  · intro hrect
    let c : ℕ → ℕ := fun d ↦ (Finset.univ.filter fun i : Fin n ↦ A.rowSupportCard i = d).card
    have hdvd : ∀ d : ℕ, d ∣ c d := fun d ↦
      Matrix.dvd_card_filter_rowSupportCard_of_rectangular ((isZeroOneMatrix_iff A).mp hA)
        hpos hrect d
    have hrpos : ∀ i : Fin n, 0 < A.rowSupportCard i :=
      rowSupportCard_pos_of_permanent_pos hA hpos
    have hrle : ∀ i : Fin n, A.rowSupportCard i ≤ n := fun i ↦ by
      rw [Matrix.rowSupportCard_eq_card_filter]
      exact (Finset.card_filter_le _ _).trans (by simp)
    let L : List ℕ := List.range (n + 1)
    let ds : List ℕ := L.flatMap fun d ↦ List.replicate (c d / d) d
    have hlist_range_sum : ∀ f : ℕ → ℕ,
        ((List.range (n + 1)).map f).sum = ∑ d ∈ Finset.range (n + 1), f d := by
      intro f
      have h : ∀ m : ℕ, ((List.range m).map f).sum = ∑ d ∈ Finset.range m, f d := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
          simp
      exact h (n + 1)
    have hds_count : ∀ k : ℕ, ds.count k * k = c k := by
      intro k
      by_cases hk0 : k = 0
      · subst hk0
        have hc0 : c 0 = 0 := by
          dsimp only [c]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ hi; have := hrpos i; omega
        simp [hc0]
      · by_cases hkn : k ≤ n
        · have hcnt : ds.count k = c k / k := by
            dsimp only [ds, L]
            rw [List.count_flatMap]
            have hmap :
                (List.range (n + 1)).map (List.count k ∘ fun d ↦ List.replicate (c d / d) d) =
                (List.range (n + 1)).map (fun d ↦ if d = k then c k / k else 0) := by
              refine List.map_congr_left fun d _ ↦ ?_
              dsimp only [Function.comp_def]
              rw [List.count_replicate]
              by_cases hdk : d = k
              · subst hdk; simp
              · simp [hdk]
            rw [hmap, hlist_range_sum, Finset.sum_ite_eq' (Finset.range (n + 1)) k]
            simp [Finset.mem_range, Nat.lt_succ_of_le hkn]
          rw [hcnt, Nat.div_mul_cancel (hdvd k)]
        · have hck : c k = 0 := by
            dsimp only [c]
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _ hi; have := hrle i; omega
          have hcnt : ds.count k = 0 := by
            dsimp only [ds, L]
            rw [List.count_eq_zero]
            intro hmem
            rw [List.mem_flatMap] at hmem
            obtain ⟨d, hd, hrep⟩ := hmem
            rw [List.mem_replicate] at hrep
            rw [List.mem_range] at hd
            omega
          rw [hcnt, hck, zero_mul]
    have hsum : ds.sum = n := by
      have hds_sum : ds.sum = ∑ d ∈ Finset.range (n + 1), c d := by
        dsimp only [ds, L]
        rw [List.flatMap, List.sum_flatten, List.map_map]
        have hmap :
            (List.range (n + 1)).map (List.sum ∘ fun d ↦ List.replicate (c d / d) d) =
            (List.range (n + 1)).map c := by
          refine List.map_congr_left fun d _ ↦ ?_
          dsimp only [Function.comp_def]
          rw [List.sum_replicate, smul_eq_mul]
          by_cases hd0 : d = 0
          · subst hd0
            have hc0 : c 0 = 0 := by
              dsimp only [c]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro i _ hi; have := hrpos i; omega
            simp [hc0]
          · exact Nat.div_mul_cancel (hdvd d)
        rw [hmap, hlist_range_sum]
      rw [hds_sum]
      have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin n)))
        (t := Finset.range (n + 1)) (g := fun i ↦ A.rowSupportCard i)
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ A.rowSupportCard i ∈ Finset.range (n + 1)) =
          Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Finset.mem_range]
        exact Nat.lt_succ_of_le (hrle i)
      rw [hfilt] at hfib
      simpa [c] using hfib
    let M : Matrix (Fin n) (Fin n) ℕ :=
      (directSumAllOnes ds).submatrix (finCongr hsum.symm) (finCongr hsum.symm)
    have hM01 : IsZeroOneMatrix M := (isZeroOneMatrix_directSumAllOnes ds).submatrix_equiv _ _
    have hMpos : 0 < M.permanent := by
      dsimp only [M]
      rw [permanent_submatrix_equiv, permanent_directSumAllOnes]
      exact List.prod_pos fun x hx ↦ by
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
        exact Nat.factorial_pos d
    have hMrect : ∀ i₁ i₂ j₁ j₂ : Fin n,
        M i₁ j₁ = 1 → M i₂ j₁ = 1 → M i₁ j₂ = 1 → M i₂ j₂ = 1 :=
      fun i₁ i₂ j₁ j₂ h11 h21 h12 ↦ rectangular_directSumAllOnes ds _ _ _ _ h11 h21 h12
    have hdist : ∀ d : ℕ,
        (Finset.univ.filter fun i : Fin n ↦ A.rowSupportCard i = d).card =
          (Finset.univ.filter fun i : Fin n ↦ M.rowSupportCard i = d).card := fun d ↦ by
      have hMcard :
          (Finset.univ.filter fun i : Fin n ↦ M.rowSupportCard i = d).card =
            (Finset.univ.filter fun i : Fin ds.sum ↦
              (directSumAllOnes ds).rowSupportCard i = d).card := by
        dsimp only [M]
        simp_rw [Matrix.rowSupportCard_submatrix_equiv]
        exact Finset.card_bij (fun i _ ↦ finCongr hsum.symm i)
          (fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
          (fun _ _ _ _ h ↦ (finCongr hsum.symm).injective h)
          (fun j hj ↦ ⟨(finCongr hsum.symm).symm j, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.apply_symm_apply] at hj ⊢; exact hj, Equiv.apply_symm_apply _ _⟩)
      rw [hMcard, card_rowSupportCard_directSumAllOnes ds d, hds_count d]
    have hcomb : CombEquiv A M := by
      rw [combEquiv_def]
      exact Matrix.exists_submatrix_eq_of_rectangular_of_rowSupportCard_eq
        ((isZeroOneMatrix_iff A).mp hA) ((isZeroOneMatrix_iff M).mp hM01)
        hpos hMpos hrect hMrect hdist
    obtain ⟨e₁, e₂, heq⟩ := (combEquiv_iff_permMatrix_mul A M).mp hcomb
    exact ⟨ds, hsum, e₁, e₂, heq.symm⟩
  · rintro ⟨ds, hsum, e₁, e₂, heq⟩
    have hcomb : CombEquiv A
        ((directSumAllOnes ds).submatrix (finCongr hsum.symm) (finCongr hsum.symm)) :=
      (combEquiv_iff_permMatrix_mul _ _).mpr ⟨e₁, e₂, heq.symm⟩
    obtain ⟨p, q, hsub⟩ := (combEquiv_def _ _).mp (combEquiv_symm hcomb)
    intro i₁ i₂ j₁ j₂ h11 h21 h12
    rw [hsub] at h11 h21 h12 ⊢
    exact rectangular_directSumAllOnes ds _ _ _ _ h11 h21 h12

/-! ### Theorem 1.8: Maximum permanent and unique extremal matrix `K_{n, σ}` -/

/-- Block-dimension sum identity for the extremal matrix `K_{n, σ}`. Works uniformly for all
`k : ℕ`, including `k = 0` where `0 ∣ (n - σ)` forces `σ = n`. -/
theorem theorem1_8_block_sum {n σ k : ℕ}
    (hlo : k * n ≤ σ) (hhi : σ ≤ (k + 1) * n)
    (hdvd1 : (k + 1) ∣ (σ - k * n)) (hdvd2 : k ∣ ((k + 1) * n - σ)) :
    ((σ - k * n) / (k + 1)) * (k + 1) + (((k + 1) * n - σ) / k) * k = n := by
  rw [Nat.div_mul_cancel hdvd1, Nat.div_mul_cancel hdvd2]
  have hkn : (k + 1) * n = k * n + n := Nat.add_one_mul k n
  omega

private theorem permanent_le_theorem1_8_rhs {n τ σ k : ℕ}
    (hτσ : τ + σ = n ^ 2) (hlo : k * n ≤ σ) (hhi : σ ≤ (k + 1) * n)
    (hdvd1 : (k + 1) ∣ (σ - k * n)) (hdvd2 : k ∣ ((k + 1) * n - σ))
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : A ∈ classU n τ) :
    A.permanent ≤
      (k + 1).factorial ^ ((σ - k * n) / (k + 1)) *
        k.factorial ^ (((k + 1) * n - σ) / k) := by
  obtain ⟨hA01, hAτ⟩ := mem_classU_iff.mp hA
  by_cases hpos : 0 < A.permanent
  · have hr : ∀ i : Fin n, 0 < A.rowSupportCard i :=
      rowSupportCard_pos_of_permanent_pos hA01 hpos
    have hAsum : ∑ i : Fin n, A.rowSupportCard i = σ := by
      have htot := zeroCount_add_oneCount_eq hA01
      rw [← oneCount_eq_sum_rowSupportCard hA01]
      omega
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hσn : σ = n := by
        have h0 : (0 + 1) * n - σ = 0 := zero_dvd_iff.mp hdvd2
        omega
      have hrow1 : ∀ i : Fin n, A.rowSupportCard i = 1 :=
        rowSupportCard_eq_one_of_sum_eq_card A.rowSupportCard hr (hAsum.trans hσn)
      have hbreg := bregman_minc_theorem hA01
      have hprod : (∏ i : Fin n, Real.bregmanWeight (A.rowSupportCard i)) = 1 := by
        simp [hrow1, Real.bregmanWeight_one]
      rw [hprod] at hbreg
      have hle1 : A.permanent ≤ 1 := by exact_mod_cast hbreg
      simpa using hle1
    · have hbreg := bregman_minc_theorem hA01
      have hbal := Real.prod_bregmanWeight_le_balanced A.rowSupportCard hk hr
        (by simpa [hAsum] using hlo) (by simpa [hAsum] using hhi)
      simp only [Fintype.card_fin, hAsum] at hbal
      have hle : (A.permanent : ℝ) ≤
          (((k + 1).factorial ^ ((σ - k * n) / (k + 1)) *
            k.factorial ^ (((k + 1) * n - σ) / k) : ℕ) : ℝ) := by
        calc (A.permanent : ℝ)
            ≤ ∏ i : Fin n, Real.bregmanWeight (A.rowSupportCard i) := hbreg
          _ ≤ Real.bregmanWeight (k + 1) ^ (σ - k * n) *
                Real.bregmanWeight k ^ ((k + 1) * n - σ) := hbal
          _ = (((k + 1).factorial ^ ((σ - k * n) / (k + 1)) *
                k.factorial ^ (((k + 1) * n - σ) / k) : ℕ) : ℝ) :=
              bregmanWeight_pow_mul_eq_natCast hk hdvd1 hdvd2
      exact_mod_cast hle
  · omega

/-- Value of the maximum permanent `μ(n, τ)` when `k * n ≤ σ ≤ (k + 1) * n`,
`(k + 1) ∣ (σ - k * n)`, and `k ∣ ((k + 1) * n - σ)` (generalizes Theorem 1.8 to all `n : ℕ`). -/
theorem theorem1_8_maxPerm {n τ σ k : ℕ} (hτσ : τ + σ = n ^ 2)
    (hlo : k * n ≤ σ) (hhi : σ ≤ (k + 1) * n)
    (hdvd1 : (k + 1) ∣ (σ - k * n)) (hdvd2 : k ∣ ((k + 1) * n - σ)) :
    maxPerm n τ =
      (k + 1).factorial ^ ((σ - k * n) / (k + 1)) *
        k.factorial ^ (((k + 1) * n - σ) / k) := by
  have hsum := theorem1_8_block_sum hlo hhi hdvd1 hdvd2
  exact maxPerm_eq_iff
    ⟨matrixK hsum, mem_classU_matrixK hτσ hlo hhi hdvd1 hdvd2 hsum, permanent_matrixK hsum⟩
    fun _ hA ↦ permanent_le_theorem1_8_rhs hτσ hlo hhi hdvd1 hdvd2 hA

/-- Uniqueness of the extremal matrix in `U(n, τ)`: a matrix `A ∈ U(n, τ)` attains `μ(n, τ)` if
and only if `A` is combinatorially equivalent to `K_{n, σ}` (generalizes Theorem 1.8 to all
`n : ℕ`). -/
theorem theorem1_8_eq_iff {n τ σ k : ℕ} (hτσ : τ + σ = n ^ 2)
    (hlo : k * n ≤ σ) (hhi : σ ≤ (k + 1) * n)
    (hdvd1 : (k + 1) ∣ (σ - k * n)) (hdvd2 : k ∣ ((k + 1) * n - σ))
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : A ∈ classU n τ) :
    A.permanent = maxPerm n τ ↔
      CombEquiv A (matrixK (theorem1_8_block_sum hlo hhi hdvd1 hdvd2)) := by
  have hsum := theorem1_8_block_sum hlo hhi hdvd1 hdvd2
  have hmax := theorem1_8_maxPerm hτσ hlo hhi hdvd1 hdvd2
  obtain ⟨hA01, hAτ⟩ := mem_classU_iff.mp hA
  constructor
  · intro heq
    rw [hmax] at heq
    have hMpos : 0 < (k + 1).factorial ^ ((σ - k * n) / (k + 1)) *
        k.factorial ^ (((k + 1) * n - σ) / k) :=
      Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos _)) (Nat.pow_pos (Nat.factorial_pos _))
    have hposA : 0 < A.permanent := heq ▸ hMpos
    have hposK : 0 < (matrixK hsum).permanent := by rw [permanent_matrixK hsum]; exact hMpos
    have hr : ∀ i : Fin n, 0 < A.rowSupportCard i :=
      rowSupportCard_pos_of_permanent_pos hA01 hposA
    have hAsum : ∑ i : Fin n, A.rowSupportCard i = σ := by
      have htot := zeroCount_add_oneCount_eq hA01
      rw [← oneCount_eq_sum_rowSupportCard hA01]
      omega
    have hrect_and_bal :
        (∀ i₁ i₂ j₁ j₂, A i₁ j₁ = 1 → A i₂ j₁ = 1 → A i₁ j₂ = 1 → A i₂ j₂ = 1) ∧
          (∀ i : Fin n, A.rowSupportCard i = k ∨ A.rowSupportCard i = k + 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hσn : σ = n := by
          have h0 : (0 + 1) * n - σ = 0 := zero_dvd_iff.mp hdvd2
          omega
        have hrow1 : ∀ i : Fin n, A.rowSupportCard i = 1 :=
          rowSupportCard_eq_one_of_sum_eq_card A.rowSupportCard hr (hAsum.trans hσn)
        have hbreg_eq : (A.permanent : ℝ) =
            ∏ i : Fin n, Real.bregmanWeight (A.rowSupportCard i) := by
          simp [heq, hrow1, Real.bregmanWeight_one]
        exact ⟨(bregman_minc_eq_iff hA01 hposA).mp hbreg_eq, fun i ↦ Or.inr (hrow1 i)⟩
      · have hbreg := bregman_minc_theorem hA01
        have hbal := Real.prod_bregmanWeight_le_balanced A.rowSupportCard hk hr
          (by simpa [hAsum] using hlo) (by simpa [hAsum] using hhi)
        simp only [Fintype.card_fin, hAsum] at hbal
        have hconv := bregmanWeight_pow_mul_eq_natCast hk hdvd1 hdvd2
        have hAreal : (A.permanent : ℝ) =
            Real.bregmanWeight (k + 1) ^ (σ - k * n) *
              Real.bregmanWeight k ^ ((k + 1) * n - σ) := by
          rw [hconv]
          exact_mod_cast heq
        have hbreg_eq : (A.permanent : ℝ) =
            ∏ i : Fin n, Real.bregmanWeight (A.rowSupportCard i) :=
          le_antisymm hbreg (hAreal ▸ hbal)
        have hbal_eq : (∏ i : Fin n, Real.bregmanWeight (A.rowSupportCard i)) =
            Real.bregmanWeight (k + 1) ^ (σ - k * n) *
              Real.bregmanWeight k ^ ((k + 1) * n - σ) :=
          hbreg_eq.symm.trans hAreal
        have hbal_rows : ∀ i : Fin n, A.rowSupportCard i = k ∨ A.rowSupportCard i = k + 1 := by
          have hiff := Real.prod_bregmanWeight_eq_balanced_iff A.rowSupportCard hk hr
            (by simpa [hAsum] using hlo) (by simpa [hAsum] using hhi)
          simp only [Fintype.card_fin, hAsum] at hiff
          exact hiff.mp hbal_eq
        exact ⟨(bregman_minc_eq_iff hA01 hposA).mp hbreg_eq, hbal_rows⟩
    have hdist := rowSupportCard_dist_eq_matrixK hdvd1 hdvd2 hsum hAsum hrect_and_bal.2
    rw [combEquiv_def]
    exact Matrix.exists_submatrix_eq_of_rectangular_of_rowSupportCard_eq
      ((isZeroOneMatrix_iff A).mp hA01)
      ((isZeroOneMatrix_iff _).mp (isZeroOneMatrix_matrixK hsum))
      hposA hposK hrect_and_bal.1 (rectangular_matrixK hsum) hdist
  · intro hequiv
    rw [hequiv.permanent_eq, permanent_matrixK hsum, hmax]

/-- Combined statement of the main divisibility-compatible maximum permanent theorem: the value
of `μ(n, τ)` and the characterization of extremal matrices up to combinatorial equivalence
(generalizes Theorem 1.8 to all `n : ℕ`). -/
theorem theorem1_8 {n τ σ k : ℕ} (hτσ : τ + σ = n ^ 2)
    (hlo : k * n ≤ σ) (hhi : σ ≤ (k + 1) * n)
    (hdvd1 : (k + 1) ∣ (σ - k * n)) (hdvd2 : k ∣ ((k + 1) * n - σ)) :
    maxPerm n τ =
        (k + 1).factorial ^ ((σ - k * n) / (k + 1)) *
          k.factorial ^ (((k + 1) * n - σ) / k) ∧
      ∀ A ∈ classU n τ,
        A.permanent = maxPerm n τ ↔
          CombEquiv A (matrixK (theorem1_8_block_sum hlo hhi hdvd1 hdvd2)) :=
  ⟨theorem1_8_maxPerm hτσ hlo hhi hdvd1 hdvd2,
    fun _ hA ↦ theorem1_8_eq_iff hτσ hlo hhi hdvd1 hdvd2 hA⟩

/-- Non-vacuity witness for `theorem1_8`: at `n = 5`, `τ = 12`, `σ = 13`, `k = 2`, we have
`maxPerm 5 12 = 12`, attained uniquely up to combinatorial equivalence by `J_3 ⊕ J_2`. -/
theorem theorem1_8_nonvacuity :
    maxPerm 5 12 = 12 ∧
      ∃ A ∈ classU 5 12,
        A.permanent = 12 ∧ ∀ B ∈ classU 5 12, B.permanent = 12 ↔ CombEquiv B A := by
  have h18 := theorem1_8 (n := 5) (τ := 12) (σ := 13) (k := 2)
    (by omega) (by omega) (by omega) ⟨1, by omega⟩ ⟨1, by omega⟩
  have hmax : maxPerm 5 12 = 12 := by
    have hval : (2 + 1).factorial ^ ((13 - 2 * 5) / (2 + 1)) *
        (2 : ℕ).factorial ^ (((2 + 1) * 5 - 13) / 2) = 12 := by decide
    exact h18.1.trans hval
  have hsum := theorem1_8_block_sum (n := 5) (σ := 13) (k := 2)
    (by omega) (by omega) ⟨1, by omega⟩ ⟨1, by omega⟩
  refine ⟨hmax, matrixK hsum,
    mem_classU_matrixK (by omega) (by omega) (by omega) ⟨1, by omega⟩ ⟨1, by omega⟩ hsum, ?_, ?_⟩
  · rw [permanent_matrixK hsum]
    decide
  · intro B hB
    simpa [hmax] using h18.2 B hB

/-! ### Ryser's Conjecture for `k`-regular `(0, 1)`-matrices -/

/-- The class `U(v, k)` of `v × v` `(0, 1)`-matrices with exactly `k` ones in every row and
every column. -/
def classRegular (v k : ℕ) : Set (Matrix (Fin v) (Fin v) ℕ) :=
  {A | IsZeroOneMatrix A ∧ (∀ i, A.rowSupportCard i = k) ∧ (∀ j, A.colSupportCard j = k)}

theorem classRegular_def (v k : ℕ) :
    classRegular v k =
      {A | IsZeroOneMatrix A ∧ (∀ i, A.rowSupportCard i = k) ∧ (∀ j, A.colSupportCard j = k)} := by
  rfl

@[simp]
theorem mem_classRegular_iff {v k : ℕ} {A : Matrix (Fin v) (Fin v) ℕ} :
    A ∈ classRegular v k ↔
      IsZeroOneMatrix A ∧ (∀ i, A.rowSupportCard i = k) ∧ (∀ j, A.colSupportCard j = k) := by
  rfl

/-- Ryser's conjecture (proved via Brégman's theorem): for `1 ≤ k` with `k ∣ v`, the block-diagonal
direct sum `J*` of `v / k` copies of `J_k` belongs to `classRegular v k`, has permanent
`(k!)^(v / k)`, maximizes the permanent over `classRegular v k`, and is the unique maximizer up to
combinatorial equivalence. -/
theorem ryser_conjecture {v k : ℕ} (hk : 1 ≤ k) (hdiv : k ∣ v) :
    let hsum : (v / k) * k = v := Nat.div_mul_cancel hdiv
    let Jstar : Matrix (Fin v) (Fin v) ℕ :=
      (repeatAllOnes (v / k) k).submatrix (finCongr hsum.symm) (finCongr hsum.symm)
    Jstar ∈ classRegular v k ∧
      Jstar.permanent = k.factorial ^ (v / k) ∧
      (∀ A ∈ classRegular v k, A.permanent ≤ Jstar.permanent) ∧
      (∀ A ∈ classRegular v k, A.permanent = Jstar.permanent ↔ CombEquiv A Jstar) := by
  intro hsum Jstar
  have hJ01 : IsZeroOneMatrix Jstar :=
    (isZeroOneMatrix_repeatAllOnes (v / k) k).submatrix_equiv _ _
  have hJrow : ∀ i : Fin v, Jstar.rowSupportCard i = k := fun i ↦ by
    dsimp only [Jstar]
    rw [Matrix.rowSupportCard_submatrix_equiv, rowSupportCard_repeatAllOnes]
  have hJcol : ∀ j : Fin v, Jstar.colSupportCard j = k := fun j ↦ by
    dsimp only [Jstar]
    rw [Matrix.colSupportCard_submatrix_equiv, colSupportCard_repeatAllOnes]
  have hJmem : Jstar ∈ classRegular v k := ⟨hJ01, hJrow, hJcol⟩
  have hJperm : Jstar.permanent = k.factorial ^ (v / k) := by
    dsimp only [Jstar]
    rw [permanent_submatrix_equiv, permanent_repeatAllOnes]
  have hJrect : ∀ i₁ i₂ j₁ j₂ : Fin v,
      Jstar i₁ j₁ = 1 → Jstar i₂ j₁ = 1 → Jstar i₁ j₂ = 1 → Jstar i₂ j₂ = 1 :=
    fun i₁ i₂ j₁ j₂ h11 h21 h12 ↦
      rectangular_repeatAllOnes (v / k) k _ _ _ _ h11 h21 h12
  have hJpos : 0 < Jstar.permanent := by
    rw [hJperm]
    exact Nat.pow_pos (Nat.factorial_pos k)
  have hmax : ∀ A ∈ classRegular v k, A.permanent ≤ Jstar.permanent := by
    intro A hA
    have hbreg := bregman_minc_theorem hA.1
    have hprod : (∏ i : Fin v, Real.bregmanWeight (A.rowSupportCard i)) =
        ((k.factorial ^ (v / k) : ℕ) : ℝ) := by
      simp only [hA.2.1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact bregmanWeight_pow_of_dvd hk hdiv
    rw [hprod] at hbreg
    rw [hJperm]
    exact_mod_cast hbreg
  have heq_iff : ∀ A ∈ classRegular v k, A.permanent = Jstar.permanent ↔ CombEquiv A Jstar := by
    intro A hA
    constructor
    · intro hEq
      have hposA : 0 < A.permanent := hEq ▸ hJpos
      have hbreg_eq : (A.permanent : ℝ) =
          ∏ i : Fin v, Real.bregmanWeight (A.rowSupportCard i) := by
        simp only [hA.2.1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [bregmanWeight_pow_of_dvd hk hdiv, ← hJperm]
        exact_mod_cast hEq
      have hArect := (bregman_minc_eq_iff hA.1 hposA).mp hbreg_eq
      have hdist : ∀ d : ℕ,
          (Finset.univ.filter fun i : Fin v ↦ A.rowSupportCard i = d).card =
            (Finset.univ.filter fun i : Fin v ↦ Jstar.rowSupportCard i = d).card := fun d ↦ by
        simp [hA.2.1, hJrow]
      rw [combEquiv_def]
      exact Matrix.exists_submatrix_eq_of_rectangular_of_rowSupportCard_eq
        ((isZeroOneMatrix_iff A).mp hA.1) ((isZeroOneMatrix_iff Jstar).mp hJ01)
        hposA hJpos hArect hJrect hdist
    · intro hequiv
      exact hequiv.permanent_eq
  exact ⟨hJmem, hJperm, hmax, heq_iff⟩

/-! ### Case `(I)(i)` of the `2n + 1 ≤ σ ≤ 3n` classification -/

/-- Case `(I)(i)` of the `2n + 1 ≤ σ ≤ 3n` classification: when `n ≥ 8`,
`n ^ 2 - 3 * n ≤ τ ≤ n ^ 2 - 2 * n - 1`, `τ + σ = n ^ 2`, `3 ∣ (σ - 2n)`, and `3n - σ` is even,
`μ(n, τ) = 6 ^ ((σ - 2n) / 3) * 2 ^ ((3n - σ) / 2)` and the extremal matrices are precisely those
combinatorially equivalent to `J_3 ⊕ ⋯ ⊕ J_3 ⊕ J_2 ⊕ ⋯ ⊕ J_2`. -/
theorem theorem1_9_I_i {n τ σ : ℕ} (hn : 8 ≤ n)
    (hτlo : n ^ 2 - 3 * n ≤ τ) (hτhi : τ ≤ n ^ 2 - 2 * n - 1)
    (hτσ : τ + σ = n ^ 2) (hdvd3 : 3 ∣ (σ - 2 * n)) (heven : Even (3 * n - σ)) :
    maxPerm n τ = 6 ^ ((σ - 2 * n) / 3) * 2 ^ ((3 * n - σ) / 2) ∧
      ∀ A ∈ classU n τ,
        A.permanent = maxPerm n τ ↔
          CombEquiv A
            (matrixK (k := 2)
              (theorem1_8_block_sum (k := 2)
                (by have : 2 * n + 1 ≤ n ^ 2 := by nlinarith
                    omega)
                (by have : 3 * n ≤ n ^ 2 := by nlinarith
                    omega)
                hdvd3 (even_iff_two_dvd.mp heven))) := by
  have h3n : 3 * n ≤ n ^ 2 := by nlinarith
  have h18 := theorem1_8 (k := 2) hτσ (by omega) (by omega) hdvd3 (even_iff_two_dvd.mp heven)
  simpa [Nat.factorial] using h18

end Papers.arxiv_2502_12787
