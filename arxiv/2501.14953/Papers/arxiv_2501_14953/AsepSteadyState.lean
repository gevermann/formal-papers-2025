module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Desmond A. Johnston,
   "Partition Function Zeros of Paths and Normalization Zeros of ASEPS", arXiv:2501.14953 (v1),
   https://arxiv.org/abs/2501.14953v1, DOI: https://doi.org/10.3390/e27020183. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14953.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Open-Boundary TASEP Steady States and Exact DEHP Normalization

Formalization of Section 6 (Equations (55)--(57) and Figure `fig3`) of `arXiv:2501.14953v1`:

1. **DEHP matrix-product representation**: `dehpDOp`, `dehpEOp`, `dehpRightVec`, `dehpTail`,
   `dehpWeight`, and algebraic identities `D E = D + E`, `D |V⟩ = β⁻¹ |V⟩`,
   and `⟨W| E = α⁻¹ ⟨W|`.
2. **Stationarity and probability normalization (Eqs. (55)--(56))**:
   `dehpWeight_isAsepSteadyState`, `dehpWeight_pos`, `dehpNormalizationSum_pos`, and
   `dehpProb_sum_one`.
3. **Ballot triangle API and exact normalization `Z_N(α, β)` (Eq. (57))**:
   `ballotTriangle_eq_choose_sub`, `ballotTriangle_diag`, `ballotTriangle_one_eq_catalan`,
   `ballotTriangle_pos`, `ballotTriangle_succ_ratio`, `ballotTriangle_two_term`,
   `dehpWeight_sum_eq`, and `dehpInfiniteInner_sum_eq`.

## Source correspondence

- `arxiv-final.tex` (`arXiv:2501.14953v1`), Section 6,
  Equations (55)--(57) and Figure `fig3`.
-/

public section

namespace Papers.arxiv_2501_14953

open scoped BigOperators

/-! ### 1. DEHP Matrix-Product Representation and Operator Identities -/

/-- Occupied-site DEHP matrix action `(D v)_n = v_n + v_{n+1}` on semi-infinite vectors. -/
def dehpDOp (v : ℕ → ℝ) (n : ℕ) : ℝ := v n + v (n + 1)

@[simp]
theorem dehpDOp_apply (v : ℕ → ℝ) (n : ℕ) : dehpDOp v n = v n + v (n + 1) := by rfl

/-- Empty-site DEHP matrix action `(E v)_n = v_n + 1_{n ≥ 1} v_{n-1}` on semi-infinite vectors. -/
def dehpEOp (v : ℕ → ℝ) (n : ℕ) : ℝ := v n + if n = 0 then 0 else v (n - 1)

@[simp]
theorem dehpEOp_apply (v : ℕ → ℝ) (n : ℕ) :
    dehpEOp v n = v n + if n = 0 then 0 else v (n - 1) := by rfl

/-- Right boundary vector `|V⟩_n = (β⁻¹ - 1)^n` in the DEHP representation. -/
noncomputable def dehpRightVec (β : ℝ) (n : ℕ) : ℝ := (β⁻¹ - 1) ^ n

@[simp]
theorem dehpRightVec_apply (β : ℝ) (n : ℕ) : dehpRightVec β n = (β⁻¹ - 1) ^ n := by rfl

/-- Action of a configuration word `c : Fin k → Bool` (`true` = `D`, `false` = `E`) on the
right boundary vector `|V⟩` in the DEHP matrix-product ansatz. -/
noncomputable def dehpTail (β : ℝ) : ∀ {k : ℕ}, (Fin k → Bool) → ℕ → ℝ
  | 0, _ => dehpRightVec β
  | _ + 1, c =>
    if c 0 then dehpDOp (dehpTail β (Fin.tail c)) else dehpEOp (dehpTail β (Fin.tail c))

@[simp]
theorem dehpTail_zero (β : ℝ) (c : Fin 0 → Bool) : dehpTail β c = dehpRightVec β := by rfl

@[simp]
theorem dehpTail_succ (β : ℝ) {k : ℕ} (c : Fin (k + 1) → Bool) :
    dehpTail β c =
      if c 0 then dehpDOp (dehpTail β (Fin.tail c)) else dehpEOp (dehpTail β (Fin.tail c)) := by
  rfl

/-- Exact polynomial DEHP steady-state weight `(1 - (α⁻¹ - 1)(β⁻¹ - 1)) ⟨W|X(c)|V⟩`, obtained by
summing the geometric tail `∑_{m ≥ 0} ((α⁻¹ - 1)(β⁻¹ - 1))^m` past index `N`. -/
noncomputable def dehpWeight (α β : ℝ) {N : ℕ} (c : AsepConfig N) : ℝ :=
  (1 - (α⁻¹ - 1) * (β⁻¹ - 1)) *
    (∑ n ∈ Finset.range N, (α⁻¹ - 1) ^ n * dehpTail β c n) +
    (α⁻¹ - 1) ^ N * dehpTail β c N

@[simp]
theorem dehpWeight_apply (α β : ℝ) {N : ℕ} (c : AsepConfig N) :
    dehpWeight α β c =
      (1 - (α⁻¹ - 1) * (β⁻¹ - 1)) *
        (∑ n ∈ Finset.range N, (α⁻¹ - 1) ^ n * dehpTail β c n) +
        (α⁻¹ - 1) ^ N * dehpTail β c N := by rfl

/-- Bulk DEHP quadratic operator identity `D E = D + E` at every coordinate `n : ℕ`. -/
theorem dehpDOp_dehpEOp_eq (v : ℕ → ℝ) (n : ℕ) :
    dehpDOp (dehpEOp v) n = dehpDOp v n + dehpEOp v n := by
  cases n <;> simp [dehpDOp_apply, dehpEOp_apply] <;> ring

/-- Right-boundary DEHP eigenvector identity `D |V⟩ = β⁻¹ |V⟩`. -/
theorem dehpDOp_dehpRightVec (β : ℝ) (n : ℕ) :
    dehpDOp (dehpRightVec β) n = β⁻¹ * dehpRightVec β n := by
  simp only [dehpDOp_apply, dehpRightVec_apply, pow_succ]; ring

/-- Left-boundary DEHP covector identity `⟨W| E = α⁻¹ ⟨W|` up to truncation index `M`. -/
theorem dehpLeftVec_dehpEOp (α : ℝ) (M : ℕ) (v : ℕ → ℝ) :
    ∑ n ∈ Finset.range (M + 1), (α⁻¹ - 1) ^ n * dehpEOp v n =
      α⁻¹ * (∑ n ∈ Finset.range M, (α⁻¹ - 1) ^ n * v n) + (α⁻¹ - 1) ^ M * v M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [dehpEOp_apply, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ]; ring

/-! ### 2. Open-Boundary TASEP Stationarity and Probability Normalization -/

private lemma dehpTail_add (β : ℝ) :
    ∀ {k : ℕ} (c : Fin k → Bool) (m : ℕ),
      dehpTail β c (k + m) = dehpTail β c k * (β⁻¹ - 1) ^ m
  | 0, _, _ => by simp
  | k + 1, c, m => by
    have ih := dehpTail_add β (Fin.tail c)
    rw [dehpTail_succ]
    split_ifs
    · simp only [dehpDOp_apply]
      rw [show k + 1 + m + 1 = k + (m + 2) by omega, show k + 1 + m = k + (m + 1) by omega,
        show k + 1 + 1 = k + 2 by omega, ih, ih, ih, ih]
      simp only [pow_succ]; ring
    · simp only [dehpEOp_apply, show k + 1 + m ≠ 0 by omega, show k + 1 ≠ 0 by omega, ↓reduceIte]
      rw [show k + 1 + m - 1 = k + m by omega, show k + 1 + m = k + (m + 1) by omega,
        show k + 1 - 1 = k by omega, ih, ih, ih]
      simp only [pow_succ]; ring

private noncomputable def dehpInner (α β : ℝ) (N : ℕ) (v : ℕ → ℝ) : ℝ :=
  (1 - (α⁻¹ - 1) * (β⁻¹ - 1)) * (∑ n ∈ Finset.range N, (α⁻¹ - 1) ^ n * v n) +
    (α⁻¹ - 1) ^ N * v N

private lemma dehpWeight_eq_dehpInner (α β : ℝ) {N : ℕ} (c : AsepConfig N) :
    dehpWeight α β c = dehpInner α β N (dehpTail β c) := by rw [dehpWeight_apply]; rfl

private lemma dehpInner_add (α β : ℝ) (N : ℕ) (u w : ℕ → ℝ) :
    dehpInner α β N (fun n ↦ u n + w n) = dehpInner α β N u + dehpInner α β N w := by
  simp only [dehpInner, mul_add, Finset.sum_add_distrib]; ring

private lemma dehpInner_smul (α β c : ℝ) (N : ℕ) (v : ℕ → ℝ) :
    dehpInner α β N (fun n ↦ c * v n) = c * dehpInner α β N v := by
  simp only [dehpInner, mul_left_comm _ c, ← Finset.mul_sum]; ring

private lemma dehpInner_sum {ι : Type*} (α β : ℝ) (N : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    dehpInner α β N (fun n ↦ ∑ i ∈ s, f i n) = ∑ i ∈ s, dehpInner α β N (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [dehpInner]
  | @insert a s ha ih => simp only [Finset.sum_insert ha, dehpInner_add, ih]

private lemma dehpInner_succ_of_tail {α β : ℝ} {N : ℕ} {v : ℕ → ℝ}
    (hv : v (N + 1) = (β⁻¹ - 1) * v N) :
    dehpInner α β (N + 1) v = dehpInner α β N v := by
  simp only [dehpInner, Finset.sum_range_succ, hv, pow_succ]; ring

private lemma dehpInner_dehpEOp {α β : ℝ} {N : ℕ} {v : ℕ → ℝ}
    (hv : v (N + 1) = (β⁻¹ - 1) * v N) :
    dehpInner α β (N + 1) (dehpEOp v) = α⁻¹ * dehpInner α β N v := by
  simp only [dehpInner]
  rw [dehpLeftVec_dehpEOp, dehpEOp_apply]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hv, pow_succ]; ring

private def delSite {M : ℕ} (c : AsepConfig (M + 1)) (i : Fin (M + 1)) : AsepConfig M :=
  fun j ↦ if j.1 < i.1 then c ⟨j.1, by omega⟩ else c ⟨j.1 + 1, by omega⟩

private lemma delSite_zero {M : ℕ} (c : AsepConfig (M + 1)) : delSite c 0 = Fin.tail c := by
  ext j; simp only [delSite, Fin.val_zero, Fin.tail]; split_ifs with h <;> [omega; rfl]

private lemma delSite_update_self {M : ℕ} (c : AsepConfig (M + 1)) (i : Fin (M + 1)) (b : Bool) :
    delSite (Function.update c i b) i = delSite c i := by
  ext j; simp only [delSite, Function.update_apply, Fin.ext_iff]
  split_ifs <;> first | omega | rfl

private lemma delSite_eq_of_eq_succ {M : ℕ} (c : AsepConfig (M + 1)) (i : Fin M)
    (h : c i.castSucc = c i.succ) : delSite c i.castSucc = delSite c i.succ := by
  ext j; simp only [delSite]
  split_ifs with h1 h2
  · rfl
  · simp only [Fin.val_castSucc, Fin.val_succ] at *; omega
  · rw [show (⟨j.1 + 1, by omega⟩ : Fin (M + 1)) = i.succ from
        Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc] at *; omega),
      show (⟨j.1, by omega⟩ : Fin (M + 1)) = i.castSucc from
        Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc] at *; omega), h]
  · rfl

private lemma finTail_delSite_succ {M : ℕ} (c : AsepConfig (M + 2)) (i : Fin (M + 1)) :
    Fin.tail (delSite c i.succ) = delSite (Fin.tail c) i := by
  ext j; simp only [Fin.tail, delSite]
  split_ifs with h1 h2 <;> simp only [Fin.val_succ] at * <;> first | omega | rfl

private lemma dehpTail_last_true (β : ℝ) :
    ∀ {M : ℕ} (c : AsepConfig (M + 1)), c (Fin.last M) = true →
      dehpTail β c = fun n ↦ β⁻¹ * dehpTail β (delSite c (Fin.last M)) n
  | 0, c, hc => by
    ext n; have h0 : c 0 = true := hc
    simp only [dehpTail_succ, h0, ↓reduceIte, dehpTail_zero, dehpDOp_dehpRightVec]
  | M + 1, c, hc => by
    have ih := dehpTail_last_true β (Fin.tail c) hc
    have h0 : (delSite c (Fin.last (M + 1))) 0 = c 0 := by simp [delSite]
    ext n; rw [dehpTail_succ β c, dehpTail_succ β (delSite c (Fin.last (M + 1))), h0]
    split_ifs
    · simp only [dehpDOp_apply, ih, show Fin.last (M + 1) = (Fin.last M).succ from rfl,
        finTail_delSite_succ]; ring
    · simp only [dehpEOp_apply, ih, show Fin.last (M + 1) = (Fin.last M).succ from rfl,
        finTail_delSite_succ]; split_ifs <;> ring

private lemma dehpTail_bulk_exchange (β : ℝ) :
    ∀ {M : ℕ} (c : AsepConfig (M + 1)) (i : Fin M),
      c i.castSucc = true → c i.succ = false →
      dehpTail β c = fun n ↦
        dehpTail β (delSite c i.castSucc) n + dehpTail β (delSite c i.succ) n
  | 0, _, i, _, _ => Fin.elim0 i
  | M + 1, c, ⟨0, _⟩, hc0, hc1 => by
    have h0 : c 0 = true := hc0
    have h1 : (Fin.tail c) 0 = false := hc1
    have hd1_0 : (delSite c (1 : Fin (M + 2))) 0 = true := by simpa [delSite] using h0
    have hd1_tail : Fin.tail (delSite c (1 : Fin (M + 2))) = Fin.tail (Fin.tail c) := by
      ext j; have := j.2; simp only [Fin.tail, delSite]
      split_ifs <;> simp only [Fin.val_one, Fin.val_succ] at * <;> first | omega | congr 1
    ext n
    rw [show (⟨0, Nat.succ_pos M⟩ : Fin (M + 1)).castSucc = (0 : Fin (M + 2)) from rfl,
      show (⟨0, Nat.succ_pos M⟩ : Fin (M + 1)).succ = (1 : Fin (M + 2)) from rfl,
      delSite_zero, dehpTail_succ β c, dehpTail_succ β (Fin.tail c),
      dehpTail_succ β (delSite c 1), hd1_tail]
    simp only [h0, h1, hd1_0, Bool.false_eq_true, ↓reduceIte, dehpDOp_dehpEOp_eq]; ring
  | M + 1, c, ⟨k + 1, hk⟩, hci, hcis => by
    have hk' : k < M := Nat.lt_of_succ_lt_succ hk
    have ih := dehpTail_bulk_exchange β (Fin.tail c) ⟨k, hk'⟩ hci hcis
    have hd_cast0 : (delSite c (⟨k, hk'⟩ : Fin M).castSucc.succ) 0 = c 0 := by simp [delSite]
    have hd_succ0 : (delSite c (⟨k, hk'⟩ : Fin M).succ.succ) 0 = c 0 := by simp [delSite]
    ext n
    rw [show (⟨k + 1, hk⟩ : Fin (M + 1)).castSucc = (⟨k, hk'⟩ : Fin M).castSucc.succ from rfl,
      show (⟨k + 1, hk⟩ : Fin (M + 1)).succ = (⟨k, hk'⟩ : Fin M).succ.succ from rfl,
      dehpTail_succ β c, dehpTail_succ β (delSite c _), dehpTail_succ β (delSite c _),
      hd_cast0, hd_succ0, finTail_delSite_succ c (⟨k, hk'⟩ : Fin M).castSucc,
      finTail_delSite_succ c (⟨k, hk'⟩ : Fin M).succ]
    split_ifs
    · simp only [dehpDOp_apply, ih]; ring
    · simp only [dehpEOp_apply, ih]; split_ifs <;> ring

private lemma asepTransitionRate_self {α β : ℝ} {N : ℕ} (c : AsepConfig N) :
    asepTransitionRate α β c c = 0 := by
  rw [asepTransitionRate_def]
  have h1 : (if h0 : 0 < N then
      if c ⟨0, h0⟩ = false ∧ c = Function.update c ⟨0, h0⟩ true then α else 0 else 0) = 0 := by
    split_ifs with h0 h <;> [exact absurd (congr_fun h.2 ⟨0, h0⟩) (by simp [h.1]); rfl; rfl]
  have h2 : (if hN : 0 < N then
      if c ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = true ∧
         c = Function.update c ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ false then β else 0
      else 0) = 0 := by
    split_ifs with hN h <;>
      [exact absurd (congr_fun h.2 ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) (by simp [h.1]); rfl; rfl]
  have h3 : (∑ i : Fin N, if hi : i.1 + 1 < N then
      if c i = true ∧ c ⟨i.1 + 1, hi⟩ = false ∧
         c = Function.update (Function.update c i false) ⟨i.1 + 1, hi⟩ true then (1 : ℝ) else 0
      else 0) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    split_ifs with hi h <;> [skip; rfl; rfl]
    have hne : i ≠ ⟨i.1 + 1, hi⟩ := fun e ↦ by simpa using congr_arg Fin.val e
    exact absurd (congr_fun h.2.2 i) (by simp [hne, h.1])
  rw [h1, h2, h3, add_zero, add_zero]

private lemma update_iff {α β : Type*} [DecidableEq α] (c c' : α → β) (i : α) (a b : β) :
    (c i = a ∧ c' = Function.update c i b) ↔ (c' i = b ∧ c = Function.update c' i a) := by
  constructor <;> rintro ⟨h1, rfl⟩ <;> refine ⟨by simp, funext fun j ↦ ?_⟩ <;>
    by_cases hj : j = i <;> simp [hj, h1]

private lemma update2_iff {α β : Type*} [DecidableEq α] (c c' : α → β) {i j : α} (hij : i ≠ j)
    (a₁ a₂ b₁ b₂ : β) :
    (c i = a₁ ∧ c j = a₂ ∧ c' = Function.update (Function.update c i b₁) j b₂) ↔
      (c' i = b₁ ∧ c' j = b₂ ∧ c = Function.update (Function.update c' i a₁) j a₂) := by
  constructor <;> rintro ⟨h1, h2, rfl⟩ <;>
    refine ⟨by simp [hij], by simp, funext fun k ↦ ?_⟩ <;>
    by_cases hkj : k = j <;> by_cases hki : k = i <;> simp [hkj, hki, hij, h1, h2]

private lemma sum_asepTransitionRate_out {α β : ℝ} {M : ℕ} (w : AsepConfig (M + 1) → ℝ)
    (c : AsepConfig (M + 1)) :
    ∑ c' : AsepConfig (M + 1), w c * asepTransitionRate α β c c' =
      (if c 0 = false then α * w c else 0) + (if c (Fin.last M) = true then β * w c else 0) +
      ∑ i : Fin M, if c i.castSucc = true ∧ c i.succ = false then w c else 0 := by
  simp_rw [asepTransitionRate_def]
  simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, mul_add, Finset.sum_add_distrib,
    show (⟨0, Nat.succ_pos M⟩ : Fin (M + 1)) = 0 from rfl,
    show (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) = Fin.last M from rfl]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
  · by_cases hc0 : c 0 = false <;> simp [hc0, mul_ite, Finset.sum_ite_eq', mul_comm (w c) α]
  · by_cases hcN : c (Fin.last M) = true <;>
      simp [hcN, mul_ite, Finset.sum_ite_eq', mul_comm (w c) β]
  · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero, Finset.sum_const_zero,
      add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.castSucc.1 + 1 < M + 1 := Nat.succ_lt_succ i.2
    simp only [hi, ↓reduceDIte, show (⟨i.castSucc.1 + 1, hi⟩ : Fin (M + 1)) = i.succ from rfl]
    by_cases hc1 : c i.castSucc = true <;> by_cases hc2 : c i.succ = false <;>
      simp [hc1, hc2, mul_ite, Finset.sum_ite_eq']

private lemma sum_asepTransitionRate_in {α β : ℝ} {M : ℕ} (w : AsepConfig (M + 1) → ℝ)
    (c : AsepConfig (M + 1)) :
    ∑ c' : AsepConfig (M + 1), w c' * asepTransitionRate α β c' c =
      (if c 0 = true then α * w (Function.update c 0 false) else 0) +
      (if c (Fin.last M) = false then β * w (Function.update c (Fin.last M) true) else 0) +
      ∑ i : Fin M,
        if c i.castSucc = false ∧ c i.succ = true then
          w (Function.update (Function.update c i.castSucc true) i.succ false)
        else 0 := by
  simp_rw [asepTransitionRate_def]
  simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, mul_add, Finset.sum_add_distrib,
    show (⟨0, Nat.succ_pos M⟩ : Fin (M + 1)) = 0 from rfl,
    show (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) = Fin.last M from rfl]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
  · simp_rw [update_iff _ c 0 false true]
    by_cases hc0 : c 0 = true <;> simp [hc0, mul_ite, Finset.sum_ite_eq', mul_comm _ α]
  · simp_rw [update_iff _ c (Fin.last M) true false]
    by_cases hcN : c (Fin.last M) = false <;> simp [hcN, mul_ite, Finset.sum_ite_eq', mul_comm _ β]
  · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero, Finset.sum_const_zero,
      add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.castSucc.1 + 1 < M + 1 := Nat.succ_lt_succ i.2
    simp only [hi, ↓reduceDIte, show (⟨i.castSucc.1 + 1, hi⟩ : Fin (M + 1)) = i.succ from rfl,
      update2_iff _ c (Fin.ne_of_lt i.castSucc_lt_succ) true false false true]
    by_cases hc1 : c i.castSucc = false <;> by_cases hc2 : c i.succ = true <;>
      simp [hc1, hc2, mul_ite, Finset.sum_ite_eq']

private lemma dehpWeight_left_false (α β : ℝ) (hα : α ≠ 0) {M : ℕ} (d : AsepConfig (M + 1))
    (hd0 : d 0 = false) :
    α * dehpWeight α β d = dehpWeight α β (delSite d 0) := by
  rw [dehpWeight_eq_dehpInner, dehpWeight_eq_dehpInner, dehpTail_succ β d,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [hd0])), delSite_zero,
    dehpInner_dehpEOp (by rw [dehpTail_add β (Fin.tail d) 1, pow_one, mul_comm])]
  field_simp [hα]

private lemma dehpWeight_right_true (α β : ℝ) (hβ : β ≠ 0) {M : ℕ} (d : AsepConfig (M + 1))
    (hdN : d (Fin.last M) = true) :
    β * dehpWeight α β d = dehpWeight α β (delSite d (Fin.last M)) := by
  rw [dehpWeight_eq_dehpInner, dehpWeight_eq_dehpInner, dehpTail_last_true β d hdN, dehpInner_smul,
    dehpInner_succ_of_tail (by rw [dehpTail_add β (delSite d (Fin.last M)) 1, pow_one, mul_comm])]
  field_simp [hβ]

private lemma dehpWeight_bulk_split {α β : ℝ} {M : ℕ} (d : AsepConfig (M + 1)) (i : Fin M)
    (hd1 : d i.castSucc = true) (hd2 : d i.succ = false) :
    dehpWeight α β d =
      dehpWeight α β (delSite d i.castSucc) + dehpWeight α β (delSite d i.succ) := by
  have htail : ∀ j : Fin (M + 1),
      dehpTail β (delSite d j) (M + 1) = (β⁻¹ - 1) * dehpTail β (delSite d j) M := fun j ↦ by
    rw [dehpTail_add β (delSite d j) 1, pow_one, mul_comm]
  rw [dehpWeight_eq_dehpInner, dehpWeight_eq_dehpInner, dehpWeight_eq_dehpInner,
    dehpTail_bulk_exchange β d i hd1 hd2, dehpInner_add,
    dehpInner_succ_of_tail (htail i.castSucc), dehpInner_succ_of_tail (htail i.succ)]

/-- Exact non-equilibrium steady-state stationarity `IsAsepSteadyState α β (dehpWeight α β)` for
the open-boundary 1D TASEP (Equation (56) `\label{steadystate}`). -/
theorem dehpWeight_isAsepSteadyState {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (N : ℕ) :
    IsAsepSteadyState α β (dehpWeight (N := N) α β) := by
  rw [isAsepSteadyState_iff]
  cases N with
  | zero =>
    intro c
    exact Finset.sum_eq_zero fun x hx ↦ absurd (Subsingleton.elim x c) (Finset.mem_erase.mp hx).1
  | succ M =>
    intro c
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ c), asepTransitionRate_self, mul_zero, sub_self,
      sub_zero, Finset.sum_sub_distrib, sum_asepTransitionRate_in, sum_asepTransitionRate_out]
    let sgn (i : Fin (M + 1)) : ℝ := if c i then 1 else -1
    let hat (i : Fin (M + 1)) : ℝ := dehpWeight α β (delSite c i)
    have hleft_eq :
        (if c 0 = true then α * dehpWeight α β (Function.update c 0 false) else 0) -
          (if c 0 = false then α * dehpWeight α β c else 0) = sgn 0 * hat 0 := by
      cases hc0 : c 0 with
      | false =>
        simp only [sgn, hat, hc0, Bool.false_eq_true, ↓reduceIte, zero_sub, neg_one_mul,
          dehpWeight_left_false α β hα.ne' c hc0]
      | true =>
        simp only [sgn, hat, hc0, Bool.true_eq_false, ↓reduceIte, sub_zero, one_mul,
          dehpWeight_left_false α β hα.ne' (Function.update c 0 false) (by simp),
          delSite_update_self]
    have hright_eq :
        (if c (Fin.last M) = false then
          β * dehpWeight α β (Function.update c (Fin.last M) true) else 0) -
          (if c (Fin.last M) = true then β * dehpWeight α β c else 0) =
        -(sgn (Fin.last M) * hat (Fin.last M)) := by
      cases hcN : c (Fin.last M) with
      | false =>
        simp only [sgn, hat, hcN, Bool.false_eq_true, ↓reduceIte, sub_zero, neg_one_mul, neg_neg,
          dehpWeight_right_true α β hβ.ne' (Function.update c (Fin.last M) true) (by simp),
          delSite_update_self]
      | true =>
        simp only [sgn, hat, hcN, Bool.true_eq_false, ↓reduceIte, zero_sub, one_mul,
          dehpWeight_right_true α β hβ.ne' c hcN]
    have hbulk_eq : ∀ i : Fin M,
        (if c i.castSucc = false ∧ c i.succ = true then
          dehpWeight α β (Function.update (Function.update c i.castSucc true) i.succ false)
        else 0) -
        (if c i.castSucc = true ∧ c i.succ = false then dehpWeight α β c else 0) =
        sgn i.succ * hat i.succ - sgn i.castSucc * hat i.castSucc := by
      intro i
      have hne : i.castSucc ≠ i.succ := Fin.ne_of_lt i.castSucc_lt_succ
      cases h1 : c i.castSucc <;> cases h2 : c i.succ
      · simp only [sgn, hat, h1, h2, delSite_eq_of_eq_succ c i (h1.trans h2.symm),
          ↓reduceIte, Bool.false_eq_true, and_false, false_and, sub_self]
      · simp only [sgn, hat, h1, h2, Bool.false_eq_true, Bool.true_eq_false, and_true, and_false,
          ↓reduceIte, sub_zero, one_mul, neg_one_mul, sub_neg_eq_add]
        let c' := Function.update (Function.update c i.castSucc true) i.succ false
        have hdel1 : delSite c' i.castSucc = delSite c i.succ := by
          ext j; have := j.2; have := i.2
          simp only [delSite, c', Function.update_apply, Fin.ext_iff]
          split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;>
            first | omega | rw [show (⟨j.1, by omega⟩ : Fin (M + 1)) = i.castSucc from
              Fin.ext (by simp only [Fin.val_castSucc]; omega), h1]
        have hdel2 : delSite c' i.succ = delSite c i.castSucc := by
          ext j; have := j.2; have := i.2
          simp only [delSite, c', Function.update_apply, Fin.ext_iff]
          split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;>
            first | omega | rw [show (⟨j.1 + 1, by omega⟩ : Fin (M + 1)) = i.succ from
              Fin.ext (by simp only [Fin.val_succ]; omega), h2]
        rw [dehpWeight_bulk_split c' i (by simp [c', hne]) (by simp [c']), hdel1, hdel2]
      · simp only [sgn, hat, h1, h2, Bool.true_eq_false, Bool.false_eq_true, and_true, and_false,
          ↓reduceIte, zero_sub, one_mul, neg_one_mul, dehpWeight_bulk_split c i h1 h2]; ring
      · simp only [sgn, hat, h1, h2, delSite_eq_of_eq_succ c i (h1.trans h2.symm),
          ↓reduceIte, Bool.true_eq_false, and_false, false_and, sub_self]
    let f : ℕ → ℝ := fun k ↦ if hk : k < M + 1 then sgn ⟨k, hk⟩ * hat ⟨k, hk⟩ else 0
    have hsum :
        (∑ i : Fin M,
          if c i.castSucc = false ∧ c i.succ = true then
            dehpWeight α β (Function.update (Function.update c i.castSucc true) i.succ false)
          else 0) -
        (∑ i : Fin M, if c i.castSucc = true ∧ c i.succ = false then dehpWeight α β c else 0) =
        sgn (Fin.last M) * hat (Fin.last M) - sgn 0 * hat 0 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ hbulk_eq i,
        show (∑ i : Fin M, (sgn i.succ * hat i.succ - sgn i.castSucc * hat i.castSucc)) =
          ∑ k ∈ Finset.range M, (f (k + 1) - f k) by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [f, Nat.succ_lt_succ i.2, Nat.lt_succ_of_lt i.2, ↓reduceDIte]; rfl,
        Finset.sum_range_sub]
      simp only [f, Nat.lt_succ_self M, Nat.succ_pos M, ↓reduceDIte]; rfl
    linarith [hleft_eq, hright_eq, hsum]

private lemma exists_true_false_pair :
    ∀ {M : ℕ} (c : AsepConfig (M + 1)), c 0 = true → c (Fin.last M) = false →
      ∃ i : Fin M, c i.castSucc = true ∧ c i.succ = false
  | 0, c, h0, hlast => by have hlast' : c 0 = false := hlast; rw [h0] at hlast'; cases hlast'
  | M + 1, c, h0, hlast => by
    by_cases hc1 : c (0 : Fin (M + 1)).succ = false
    · exact ⟨0, h0, hc1⟩
    · have hc1' : (Fin.tail c) 0 = true := by
        simpa [Fin.tail] using Bool.eq_true_of_not_eq_false hc1
      obtain ⟨j, hj1, hj2⟩ := exists_true_false_pair (Fin.tail c) hc1' hlast
      exact ⟨j.succ, hj1, hj2⟩

/-- Strict positivity `0 < dehpWeight α β c` of every DEHP configuration weight for `α, β > 0`
(Equation (55) `\label{Zgen}`). -/
theorem dehpWeight_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ {N : ℕ} (c : AsepConfig N), 0 < dehpWeight α β c
  | 0, c => by simp [dehpWeight_apply]
  | M + 1, c => by
    by_cases hc0 : c 0 = false
    · have hpos := dehpWeight_pos hα hβ (delSite c 0)
      rw [← dehpWeight_left_false α β hα.ne' c hc0] at hpos
      exact (mul_pos_iff_of_pos_left hα).mp hpos
    · have hc0' : c 0 = true := Bool.eq_true_of_not_eq_false hc0
      by_cases hcN : c (Fin.last M) = true
      · have hpos := dehpWeight_pos hα hβ (delSite c (Fin.last M))
        rw [← dehpWeight_right_true α β hβ.ne' c hcN] at hpos
        exact (mul_pos_iff_of_pos_left hβ).mp hpos
      · have hcN' : c (Fin.last M) = false := Bool.eq_false_of_not_eq_true hcN
        obtain ⟨i, hi1, hi2⟩ := exists_true_false_pair c hc0' hcN'
        rw [dehpWeight_bulk_split c i hi1 hi2]
        exact add_pos (dehpWeight_pos hα hβ _) (dehpWeight_pos hα hβ _)

/-- Strict positivity of the DEHP steady-state normalization `Z = ∑_c w(c)` for `α, β > 0`
(Equation (55) `\label{Zgen}`). -/
theorem dehpNormalizationSum_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (N : ℕ) :
    0 < asepNormalizationSum (dehpWeight (N := N) α β) := by
  rw [asepNormalizationSum_apply]
  exact Finset.sum_pos (fun c _ ↦ dehpWeight_pos hα hβ c) Finset.univ_nonempty

/-- The normalized steady-state weights `P(c) = w(c) / Z` form a probability distribution summing
to `1` (Equation (55) `\label{Zgen}`). -/
theorem dehpProb_sum_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (N : ℕ) :
    ∑ c : AsepConfig N,
        dehpWeight α β c / asepNormalizationSum (dehpWeight (N := N) α β) = 1 := by
  rw [← Finset.sum_div, ← asepNormalizationSum_apply]
  exact div_self (dehpNormalizationSum_pos hα hβ N).ne'

/-! ### 3. Ballot Triangle Identities -/

private lemma choose_succ_succ_pred {n k : ℕ} (hk : 1 ≤ k) :
    Nat.choose (n + 1) k = Nat.choose n (k - 1) + Nat.choose n k := by
  cases k with | zero => omega | succ k => exact Nat.choose_succ_succ n k

private lemma ballotTriangle_choose_mul {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N) :
    Nat.choose (2 * N - 1 - p) (N - 1) * (Nat.factorial N * Nat.factorial (N - p)) =
      N * Nat.factorial (2 * N - 1 - p) ∧
    Nat.choose (2 * N - 1 - p) N * (Nat.factorial N * Nat.factorial (N - p)) =
      (N - p) * Nat.factorial (2 * N - 1 - p) := by
  refine ⟨?_, ?_⟩
  · have hc := Nat.choose_mul_factorial_mul_factorial (show N - 1 ≤ 2 * N - 1 - p by omega)
    have hfacN : Nat.factorial N = N * Nat.factorial (N - 1) := by
      cases N with | zero => omega | succ M => simp [Nat.factorial_succ]
    rw [show 2 * N - 1 - p - (N - 1) = N - p by omega] at hc
    rw [hfacN]
    calc Nat.choose (2 * N - 1 - p) (N - 1) * (N * Nat.factorial (N - 1) * Nat.factorial (N - p))
        = N * (Nat.choose (2 * N - 1 - p) (N - 1) *
            Nat.factorial (N - 1) * Nat.factorial (N - p)) := by ring
      _ = N * Nat.factorial (2 * N - 1 - p) := by rw [hc]
  · by_cases hp_eq : p = N
    · subst hp_eq; simp [Nat.choose_eq_zero_of_lt (show 2 * p - 1 - p < p by omega)]
    · have hc := Nat.choose_mul_factorial_mul_factorial (show N ≤ 2 * N - 1 - p by omega)
      have hfacNp : Nat.factorial (N - p) = (N - p) * Nat.factorial (N - 1 - p) := by
        rw [show N - p = (N - 1 - p) + 1 by omega, Nat.factorial_succ]
      rw [show 2 * N - 1 - p - N = N - 1 - p by omega] at hc
      rw [hfacNp]
      calc Nat.choose (2 * N - 1 - p) N * (Nat.factorial N * ((N - p) * Nat.factorial (N - 1 - p)))
          = (N - p) * (Nat.choose (2 * N - 1 - p) N *
              Nat.factorial N * Nat.factorial (N - 1 - p)) := by ring
        _ = (N - p) * Nat.factorial (2 * N - 1 - p) := by rw [hc]

private lemma ballotTriangle_choose_le {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N) :
    Nat.choose (2 * N - 1 - p) N ≤ Nat.choose (2 * N - 1 - p) (N - 1) := by
  obtain ⟨h1, h2⟩ := ballotTriangle_choose_mul hp1 hpN
  have hD : 0 < Nat.factorial N * Nat.factorial (N - p) :=
    Nat.mul_pos (Nat.factorial_pos N) (Nat.factorial_pos (N - p))
  exact Nat.le_of_mul_le_mul_right (by rw [h1, h2]; exact Nat.mul_le_mul_right _ (by omega)) hD

/-- Binomial-difference expression for the ballot triangle coefficient `T(N, p)` for `1 ≤ p ≤ N`. -/
theorem ballotTriangle_eq_choose_sub {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N) :
    ballotTriangle N p = Nat.choose (2 * N - 1 - p) (N - 1) - Nat.choose (2 * N - 1 - p) N := by
  rw [ballotTriangle_def]
  obtain ⟨h1, h2⟩ := ballotTriangle_choose_mul hp1 hpN
  have hdiff : (Nat.choose (2 * N - 1 - p) (N - 1) - Nat.choose (2 * N - 1 - p) N) *
      (Nat.factorial N * Nat.factorial (N - p)) = p * Nat.factorial (2 * N - 1 - p) := by
    rw [Nat.sub_mul, h1, h2, ← Nat.sub_mul]; congr 1; omega
  rw [← hdiff, Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos N) (Nat.factorial_pos _))]

private lemma ballotTriangle_mul_denom {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N) :
    ballotTriangle N p * (Nat.factorial N * Nat.factorial (N - p)) =
      p * Nat.factorial (2 * N - 1 - p) := by
  obtain ⟨h1, h2⟩ := ballotTriangle_choose_mul hp1 hpN
  rw [ballotTriangle_eq_choose_sub hp1 hpN, Nat.sub_mul, h1, h2, ← Nat.sub_mul]; congr 1; omega

/-- Diagonal value `ballotTriangle N N = 1` for `N ≥ 1`. -/
theorem ballotTriangle_diag {N : ℕ} (hN : 1 ≤ N) : ballotTriangle N N = 1 := by
  rw [ballotTriangle_eq_choose_sub hN le_rfl, show 2 * N - 1 - N = N - 1 by omega,
    Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega)]

/-- First column of the ballot triangle equals the Catalan numbers:
`ballotTriangle (K + 1) 1 = catalan K`. -/
theorem ballotTriangle_one_eq_catalan (K : ℕ) : ballotTriangle (K + 1) 1 = catalan K := by
  rw [ballotTriangle_def, show K + 1 - 1 = K by omega, show 2 * (K + 1) - 1 - 1 = 2 * K by omega]
  have hcat : (K + 1) * catalan K = Nat.choose (2 * K) K := by
    rw [catalan_eq_centralBinom_div, Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom K),
      Nat.centralBinom_eq_two_mul_choose]
  have hc := Nat.choose_mul_factorial_mul_factorial (show K ≤ 2 * K by omega)
  rw [show 2 * K - K = K by omega] at hc
  have hmul :
      catalan K * (Nat.factorial (K + 1) * Nat.factorial K) = 1 * Nat.factorial (2 * K) := by
    rw [Nat.factorial_succ K,
      show catalan K * ((K + 1) * Nat.factorial K * Nat.factorial K) =
        ((K + 1) * catalan K) * Nat.factorial K * Nat.factorial K by ring,
      hcat, hc, one_mul]
  rw [← hmul, Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))]

/-- Strict positivity of the ballot triangle coefficient `ballotTriangle N p` for `1 ≤ p ≤ N`. -/
theorem ballotTriangle_pos {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N) :
    0 < ballotTriangle N p := by
  obtain ⟨h1, h2⟩ := ballotTriangle_choose_mul hp1 hpN
  have hlt : Nat.choose (2 * N - 1 - p) N < Nat.choose (2 * N - 1 - p) (N - 1) := by
    refine Nat.lt_of_mul_lt_mul_right (a := Nat.factorial N * Nat.factorial (N - p)) ?_
    rw [h1, h2]; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)
  rw [ballotTriangle_eq_choose_sub hp1 hpN]; omega

/-- Ratio recurrence relating consecutive ballot triangle entries along row `N`. -/
theorem ballotTriangle_succ_ratio {N p : ℕ} (hpN : p < N) :
    (p + 1) * (N - p) * ballotTriangle N p =
      p * (2 * N - 1 - p) * ballotTriangle N (p + 1) := by
  by_cases hp0 : p = 0
  · subst hp0; simp [ballotTriangle_def]
  · have hm1 := ballotTriangle_mul_denom (Nat.pos_of_ne_zero hp0) hpN.le
    have hm2 := ballotTriangle_mul_denom (show 1 ≤ p + 1 by omega) hpN
    have hD : 0 < Nat.factorial N * Nat.factorial (N - 1 - p) :=
      Nat.mul_pos (Nat.factorial_pos N) (Nat.factorial_pos (N - 1 - p))
    refine Nat.eq_of_mul_eq_mul_right hD ?_
    have hfac1 : Nat.factorial (N - p) = (N - p) * Nat.factorial (N - 1 - p) := by
      rw [show N - p = (N - 1 - p) + 1 by omega, Nat.factorial_succ]
    have hfac2 : Nat.factorial (2 * N - 1 - p) =
        (2 * N - 1 - p) * Nat.factorial (2 * N - 1 - (p + 1)) := by
      rw [show 2 * N - 1 - p = (2 * N - 1 - (p + 1)) + 1 by omega, Nat.factorial_succ]
    have hNp : N - (p + 1) = N - 1 - p := by omega
    calc (p + 1) * (N - p) * ballotTriangle N p * (Nat.factorial N * Nat.factorial (N - 1 - p))
        = (p + 1) * (ballotTriangle N p *
            (Nat.factorial N * ((N - p) * Nat.factorial (N - 1 - p)))) := by ring
      _ = (p + 1) * (p * Nat.factorial (2 * N - 1 - p)) := by rw [← hfac1, hm1]
      _ = p * (2 * N - 1 - p) *
            (ballotTriangle N (p + 1) * (Nat.factorial N * Nat.factorial (N - (p + 1)))) := by
            rw [hm2, hfac2]; ring
      _ = p * (2 * N - 1 - p) * ballotTriangle N (p + 1) *
            (Nat.factorial N * Nat.factorial (N - 1 - p)) := by rw [hNp]; ring

/-- Two-term Pascal-like recurrence for `ballotTriangle (N + 1) m` when `1 ≤ m ≤ N`. -/
theorem ballotTriangle_two_term {N m : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ballotTriangle (N + 1) m =
      (if m = 1 then 0 else ballotTriangle N (m - 1)) + ballotTriangle (N + 1) (m + 1) := by
  rw [ballotTriangle_eq_choose_sub hm1 (by omega),
    ballotTriangle_eq_choose_sub (Nat.succ_pos m) (by omega)]
  have hN1 : N + 1 - 1 = N := by omega
  by_cases hm_eq : m = 1
  · subst hm_eq; simp only [↓reduceIte, zero_add]
    have hidx : 2 * (N + 1) - 1 - 1 = (2 * N - 1) + 1 := by omega
    have hidx2 : 2 * (N + 1) - 1 - 2 = 2 * N - 1 := by omega
    rw [hidx, hidx2, hN1, choose_succ_succ_pred hN, choose_succ_succ_pred (by omega), hN1]
    have hle : Nat.choose (2 * N - 1) (N + 1) ≤ Nat.choose (2 * N - 1) N := by
      simpa [hidx2, hN1] using ballotTriangle_choose_le (N := N + 1) (p := 2) (by omega) (by omega)
    have hsym : Nat.choose (2 * N - 1) (N - 1) = Nat.choose (2 * N - 1) N := by
      rw [← Nat.choose_symm (by omega)]; congr 1; omega
    omega
  · simp only [hm_eq, ↓reduceIte,
      ballotTriangle_eq_choose_sub (show 1 ≤ m - 1 by omega) (show m - 1 ≤ N by omega)]
    have hidx1 : 2 * (N + 1) - 1 - m = (2 * N - 1 - (m - 1)) + 1 := by omega
    have hidx2 : 2 * (N + 1) - 1 - (m + 1) = 2 * N - 1 - (m - 1) := by omega
    rw [hidx1, hidx2, hN1, choose_succ_succ_pred hN, choose_succ_succ_pred (by omega), hN1]
    have hle1 := ballotTriangle_choose_le (show 1 ≤ m - 1 by omega) (show m - 1 ≤ N by omega)
    have hle2 : Nat.choose (2 * N - 1 - (m - 1)) (N + 1) ≤
        Nat.choose (2 * N - 1 - (m - 1)) N := by
      simpa [hidx2, hN1] using
        ballotTriangle_choose_le (show 1 ≤ m + 1 by omega) (show m + 1 ≤ N + 1 by omega)
    omega

private lemma ballotTriangle_succ_eq {N m : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N + 1) :
    ballotTriangle (N + 1) m = ∑ p ∈ Finset.Icc (max 1 (m - 1)) N, ballotTriangle N p := by
  have hdiag : ballotTriangle (N + 1) (N + 1) = ballotTriangle N N := by
    rw [ballotTriangle_diag (by omega), ballotTriangle_diag hN]
  obtain ⟨d, hd⟩ : ∃ d : ℕ, m + d = N + 1 := ⟨N + 1 - m, by omega⟩
  induction d generalizing m with
  | zero =>
    have hm_eq : m = N + 1 := by omega
    subst hm_eq
    rw [show max 1 (N + 1 - 1) = N by omega, Finset.Icc_self, Finset.sum_singleton, hdiag]
  | succ d ih =>
    rw [ballotTriangle_two_term hN hm1 (by omega), ih (by omega) (by omega) (by omega)]
    by_cases hm_eq : m = 1
    · subst hm_eq; simp
    · simp only [hm_eq, ↓reduceIte, show max 1 (m - 1) = m - 1 by omega,
        show max 1 (m + 1 - 1) = (m - 1) + 1 by omega]
      rw [← Finset.sum_insert (by simp), Finset.insert_Icc_add_one_left_eq_Icc (by omega)]

/-! ### 4. Exact DEHP Steady-State Normalization `Z_N(α, β)` -/

private def dehpAddOp (v : ℕ → ℝ) (n : ℕ) : ℝ := dehpDOp v n + dehpEOp v n

private noncomputable def dehpSumVec (β : ℝ) (N : ℕ) : ℕ → ℝ := dehpAddOp^[N] (dehpRightVec β)

private lemma sum_dehpTail_eq_dehpSumVec (β : ℝ) (N n : ℕ) :
    ∑ c : AsepConfig N, dehpTail β c n = dehpSumVec β N n := by
  induction N generalizing n with
  | zero => rw [Fintype.sum_unique]; rfl
  | succ N ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    have htrue : ∑ c' : AsepConfig N, dehpTail β (Fin.cons true c') n =
        dehpDOp (dehpSumVec β N) n := by
      simp only [dehpTail_succ, Fin.cons_zero, ↓reduceIte, Fin.tail_cons, dehpDOp_apply,
        Finset.sum_add_distrib, ih]
    have hfalse : ∑ c' : AsepConfig N, dehpTail β (Fin.cons false c') n =
        dehpEOp (dehpSumVec β N) n := by
      simp only [dehpTail_succ, Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, Fin.tail_cons,
        dehpEOp_apply, Finset.sum_add_distrib, ih]
      split_ifs <;> simp [ih]
    change (∑ c' : AsepConfig N, dehpTail β (Fin.cons true c') n) +
      (∑ c' : AsepConfig N, dehpTail β (Fin.cons false c') n) = dehpSumVec β (N + 1) n
    rw [htrue, hfalse]; simp only [dehpSumVec, Function.iterate_succ_apply']; rfl

private noncomputable def dehpSymBasis (p : ℕ) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (p + 1), (dehpEOp^[k] (dehpDOp^[p - k] v)) n

private lemma iter_add {T : (ℕ → ℝ) → (ℕ → ℝ)}
    (hT : ∀ u w k, T (fun j ↦ u j + w j) k = T u k + T w k) :
    ∀ (m : ℕ) (u w : ℕ → ℝ) (n : ℕ),
      (T^[m] (fun k ↦ u k + w k)) n = (T^[m] u) n + (T^[m] w) n
  | 0, _, _, _ => rfl
  | m + 1, u, w, n => by
    simp only [Function.iterate_succ_apply]
    rw [show T (fun k ↦ u k + w k) = fun k ↦ T u k + T w k from funext (hT u w), iter_add hT]

private lemma dehpDOp_add (u w : ℕ → ℝ) (k : ℕ) :
    dehpDOp (fun j ↦ u j + w j) k = dehpDOp u k + dehpDOp w k := by
  simp only [dehpDOp_apply]; ring

private lemma dehpEOp_add (u w : ℕ → ℝ) (k : ℕ) :
    dehpEOp (fun j ↦ u j + w j) k = dehpEOp u k + dehpEOp w k := by
  simp only [dehpEOp_apply]; split_ifs <;> ring

private lemma dehpEOp_iter_sum {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) (n : ℕ) :
    (dehpEOp^[m] (fun k ↦ ∑ i ∈ s, f i k)) n = ∑ i ∈ s, (dehpEOp^[m] (f i)) n := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    induction m generalizing n with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply,
        show dehpEOp (fun _ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by simp, ih]
  | @insert a s ha ih => simp only [Finset.sum_insert ha, iter_add dehpEOp_add, ih]

private lemma dehpDOp_iter_dehpEOp (m : ℕ) (v : ℕ → ℝ) (n : ℕ) :
    (dehpDOp^[m] (dehpEOp v)) n = dehpEOp v n + ∑ j ∈ Finset.Icc 1 m, (dehpDOp^[j] v) n := by
  induction m generalizing v n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply,
      show dehpDOp (dehpEOp v) = fun k ↦ dehpDOp v k + dehpEOp v k from
        funext (dehpDOp_dehpEOp_eq v), iter_add dehpDOp_add, ih, ← Function.iterate_succ_apply,
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m))]; ring

private lemma sum_range_Icc_reind (p : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.range (p + 1), ∑ j ∈ Finset.Icc 1 (p - k), f k (k + j) =
      ∑ m ∈ Finset.Icc 1 p, ∑ k ∈ Finset.range m, f k m := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega),
      Finset.sum_empty, add_zero]
    have hsplit : ∀ k ∈ Finset.range (p + 1),
        (∑ j ∈ Finset.Icc 1 (p + 1 - k), f k (k + j)) =
          f k (p + 1) + ∑ j ∈ Finset.Icc 1 (p - k), f k (k + j) := fun k hk ↦ by
      have hk' : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show p + 1 - k = (p - k) + 1 by omega,
        Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le _)), add_comm,
        show k + (p - k + 1) = p + 1 by omega]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih,
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le p)), add_comm]

private lemma dehpSymBasis_step {p : ℕ} (hp : 1 ≤ p) (v : ℕ → ℝ) (n : ℕ) :
    dehpSymBasis p (dehpAddOp v) n = ∑ m ∈ Finset.Icc 1 (p + 1), dehpSymBasis m v n := by
  change ∑ k ∈ Finset.range (p + 1),
      (dehpEOp^[k] (dehpDOp^[p - k] (fun j ↦ dehpDOp v j + dehpEOp v j))) n =
    ∑ m ∈ Finset.Icc 1 (p + 1), dehpSymBasis m v n
  have h1 : ∀ k ∈ Finset.range (p + 1),
      (dehpEOp^[k] (dehpDOp^[p - k] (fun j ↦ dehpDOp v j + dehpEOp v j))) n =
        (dehpEOp^[k] (dehpDOp^[p + 1 - k] v)) n + ((dehpEOp^[k + 1] v) n +
          ∑ j ∈ Finset.Icc 1 (p - k), (dehpEOp^[k] (dehpDOp^[j] v)) n) := fun k hk ↦ by
    have hk' : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show dehpDOp^[p - k] (fun j ↦ dehpDOp v j + dehpEOp v j) =
        fun r ↦ (dehpDOp^[p - k] (dehpDOp v)) r + (dehpDOp^[p - k] (dehpEOp v)) r from
        funext (iter_add dehpDOp_add (p - k) (dehpDOp v) (dehpEOp v)), iter_add dehpEOp_add]
    congr 1
    · rw [show p + 1 - k = (p - k) + 1 by omega, Function.iterate_succ_apply]
    · rw [show dehpDOp^[p - k] (dehpEOp v) =
          fun r ↦ dehpEOp v r + ∑ j ∈ Finset.Icc 1 (p - k), (dehpDOp^[j] v) r from
          funext (dehpDOp_iter_dehpEOp (p - k) v),
        iter_add dehpEOp_add, dehpEOp_iter_sum, Function.iterate_succ_apply]
  have hreind :
      (∑ k ∈ Finset.range (p + 1), ∑ j ∈ Finset.Icc 1 (p - k),
        (dehpEOp^[k] (dehpDOp^[j] v)) n) =
      ∑ m ∈ Finset.Icc 1 p, ∑ k ∈ Finset.range m, (dehpEOp^[k] (dehpDOp^[m - k] v)) n := by
    simpa [Nat.add_sub_cancel_left] using
      sum_range_Icc_reind p (fun k m ↦ (dehpEOp^[k] (dehpDOp^[m - k] v)) n)
  have hshift :
      (∑ k ∈ Finset.range (p + 1), (dehpEOp^[k + 1] v) n) =
        ∑ m ∈ Finset.Icc 1 (p + 1), (dehpEOp^[m] v) n := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun m ↦ (dehpEOp^[m] v) n) 0 (p + 1) 1,
      zero_add, ← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, hshift, hreind,
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  have hmerge :
      (∑ m ∈ Finset.Icc 1 p, ∑ k ∈ Finset.range m, (dehpEOp^[k] (dehpDOp^[m - k] v)) n) +
        ∑ m ∈ Finset.Icc 1 p, (dehpEOp^[m] v) n =
      ∑ m ∈ Finset.Icc 1 p, ∑ k ∈ Finset.range (m + 1), (dehpEOp^[k] (dehpDOp^[m - k] v)) n := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Finset.sum_range_succ, Nat.sub_self]; rfl
  have htop :
      (∑ k ∈ Finset.range (p + 1), (dehpEOp^[k] (dehpDOp^[p + 1 - k] v)) n) +
        (dehpEOp^[p + 1] v) n =
      ∑ k ∈ Finset.range (p + 2), (dehpEOp^[k] (dehpDOp^[p + 1 - k] v)) n := by
    symm; rw [Finset.sum_range_succ, Nat.sub_self]; rfl
  simp only [dehpSymBasis]; linarith [hp]

private lemma dehpAddOp_iter_eq_ballot_sum {N : ℕ} (hN : 1 ≤ N) (v : ℕ → ℝ) (n : ℕ) :
    (dehpAddOp^[N] v) n =
      ∑ p ∈ Finset.Icc 1 N, (ballotTriangle N p : ℝ) * dehpSymBasis p v n := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
  induction M generalizing v n with
  | zero =>
    rw [Finset.Icc_self, Finset.sum_singleton, ballotTriangle_diag le_rfl]
    simp [dehpSymBasis, Finset.sum_range_succ, dehpAddOp]
  | succ M ih =>
    have hM1 : 1 ≤ M + 1 := Nat.succ_pos M
    rw [Function.iterate_succ_apply, ih (dehpAddOp v) n hM1,
      Finset.sum_congr rfl fun p hp ↦ by
        rw [dehpSymBasis_step (Finset.mem_Icc.mp hp).1 v n, Finset.mul_sum],
      Finset.sum_sigma']
    have hswap :
        (∑ x ∈ (Finset.Icc 1 (M + 1)).sigma fun p ↦ Finset.Icc 1 (p + 1),
          (ballotTriangle (M + 1) x.1 : ℝ) * dehpSymBasis x.2 v n) =
        ∑ y ∈ (Finset.Icc 1 (M + 2)).sigma fun m ↦ Finset.Icc (max 1 (m - 1)) (M + 1),
          (ballotTriangle (M + 1) y.2 : ℝ) * dehpSymBasis y.1 v n :=
      Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1⟩) (fun y ↦ ⟨y.2, y.1⟩)
        (fun _ hx ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hx ⊢; omega)
        (fun _ hy ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hy ⊢; omega)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [hswap, Finset.sum_sigma]; dsimp only
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    rw [← Finset.sum_mul, ← Nat.cast_sum, ← ballotTriangle_succ_eq hM1 hm1 hmN]

private lemma dehpDOp_iter_dehpRightVec (m : ℕ) (β : ℝ) (n : ℕ) :
    (dehpDOp^[m] (dehpRightVec β)) n = β⁻¹ ^ m * dehpRightVec β n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',
      show dehpDOp^[m] (dehpRightVec β) = fun k ↦ β⁻¹ ^ m * dehpRightVec β k from funext ih]
    simp only [dehpDOp_apply, dehpRightVec_apply, pow_succ']; ring

private def IsGeomTail (β : ℝ) (k : ℕ) (v : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, k ≤ m → v (m + 1) = (β⁻¹ - 1) * v m

private lemma isGeomTail_dehpEOp {β : ℝ} {k : ℕ} {v : ℕ → ℝ} (hv : IsGeomTail β k v) :
    IsGeomTail β (k + 1) (dehpEOp v) := fun m hm ↦ by
  have h2 : v m = (β⁻¹ - 1) * v (m - 1) := by
    have h' := hv (m - 1) (by omega); rwa [show m - 1 + 1 = m by omega] at h'
  simp only [dehpEOp_apply, Nat.succ_ne_zero, show m ≠ 0 by omega, ↓reduceIte,
    Nat.add_sub_cancel, hv m (by omega), h2]; ring

private lemma isGeomTail_dehpEOp_iter (k : ℕ) {β : ℝ} {v : ℕ → ℝ} (hv : IsGeomTail β 0 v) :
    IsGeomTail β k (dehpEOp^[k] v) := by
  induction k with
  | zero => exact hv
  | succ k ih => rw [Function.iterate_succ_apply']; exact isGeomTail_dehpEOp ih

private lemma dehpInner_dehpEOp_iter (α β : ℝ) :
    ∀ (k N : ℕ), k ≤ N → ∀ {v : ℕ → ℝ}, IsGeomTail β 0 v →
      dehpInner α β N (dehpEOp^[k] v) = α⁻¹ ^ k * dehpInner α β (N - k) v
  | 0, N, _, v, _ => by simp
  | k + 1, N, hkN, v, hv => by
    obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Function.iterate_succ_apply',
      dehpInner_dehpEOp (isGeomTail_dehpEOp_iter k hv M (by omega)),
      dehpInner_dehpEOp_iter α β k M (by omega) hv, pow_succ',
      show M + 1 - (k + 1) = M - k by omega]; ring

private lemma dehpInner_dehpRightVec (α β : ℝ) (M : ℕ) :
    dehpInner α β M (dehpRightVec β) = 1 := by
  induction M with
  | zero => simp [dehpInner]
  | succ M ih => rw [dehpInner_succ_of_tail (by simp only [dehpRightVec_apply, pow_succ']), ih]

private lemma dehpInner_symBasis {α β : ℝ} {N p : ℕ} (hpN : p ≤ N) :
    dehpInner α β N (dehpSymBasis p (dehpRightVec β)) =
      ∑ k ∈ Finset.range (p + 1), α⁻¹ ^ k * β⁻¹ ^ (p - k) := by
  rw [show dehpSymBasis p (dehpRightVec β) =
      fun n ↦ ∑ k ∈ Finset.range (p + 1), (dehpEOp^[k] (dehpDOp^[p - k] (dehpRightVec β))) n from
      rfl, dehpInner_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hdo : dehpDOp^[p - k] (dehpRightVec β) = fun n ↦ β⁻¹ ^ (p - k) * dehpRightVec β n :=
    funext (dehpDOp_iter_dehpRightVec (p - k) β)
  have hgeom : IsGeomTail β 0 (dehpDOp^[p - k] (dehpRightVec β)) := fun m _ ↦ by
    rw [hdo]; simp only [dehpRightVec_apply, pow_succ']; ring
  rw [dehpInner_dehpEOp_iter α β k N (by omega) hgeom, hdo, dehpInner_smul,
    dehpInner_dehpRightVec, mul_one]

/-- Exact DEHP steady-state normalization `Z_N(α, β)` (Equation (57) `\label{asepZ}` of
`arXiv:2501.14953v1`): for `N ≥ 1`, the sum of DEHP weights over all `2^N` configurations equals
the real part of `asepNormPoly N α β`. -/
theorem dehpWeight_sum_eq {N : ℕ} (hN : 1 ≤ N) (α β : ℝ) :
    asepNormalizationSum (dehpWeight (N := N) α β) = (asepNormPoly N α β).re := by
  rw [asepNormalizationSum_apply]
  have hsum_inner :
      (∑ c : AsepConfig N, dehpWeight α β c) = dehpInner α β N (dehpSumVec β N) := by
    simp_rw [dehpWeight_eq_dehpInner]
    rw [← dehpInner_sum]
    exact congr_arg _ (funext (sum_dehpTail_eq_dehpSumVec β N))
  rw [hsum_inner,
    show dehpSumVec β N = fun n ↦ ∑ p ∈ Finset.Icc 1 N, (ballotTriangle N p : ℝ) *
      dehpSymBasis p (dehpRightVec β) n from
      funext (dehpAddOp_iter_eq_ballot_sum hN (dehpRightVec β)),
    dehpInner_sum, asepNormPoly_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [dehpInner_smul, dehpInner_symBasis (Finset.mem_Icc.mp hp).2,
    show ((ballotTriangle N p : ℂ) *
      ∑ k ∈ Finset.range (p + 1), (α : ℂ)⁻¹ ^ k * (β : ℂ)⁻¹ ^ (p - k)) =
      (((ballotTriangle N p : ℝ) *
        ∑ k ∈ Finset.range (p + 1), α⁻¹ ^ k * β⁻¹ ^ (p - k) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

/-- Infinite-series DEHP inner-product normalization (Equation (57) `\label{asepZ}` of
`arXiv:2501.14953v1`): when `|(α⁻¹ - 1)(β⁻¹ - 1)| < 1` and `N ≥ 1`, summing
`(1 - (α⁻¹ - 1)(β⁻¹ - 1)) ⟨W|X(c)|V⟩` over all `2^N` configurations yields `Z_N(α, β)`. -/
theorem dehpInfiniteInner_sum_eq {N : ℕ} (hN : 1 ≤ N) {α β : ℝ}
    (hq : ‖(α⁻¹ - 1) * (β⁻¹ - 1)‖ < 1) :
    (1 - (α⁻¹ - 1) * (β⁻¹ - 1)) *
        ∑ c : AsepConfig N, ∑' n : ℕ, (α⁻¹ - 1) ^ n * dehpTail β c n =
      (asepNormPoly N α β).re := by
  rw [← dehpWeight_sum_eq hN α β, asepNormalizationSum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have htail : ∀ m : ℕ, (α⁻¹ - 1) ^ (m + N) * dehpTail β c (m + N) =
      ((α⁻¹ - 1) ^ N * dehpTail β c N) * ((α⁻¹ - 1) * (β⁻¹ - 1)) ^ m := fun m ↦ by
    rw [Nat.add_comm m N, dehpTail_add, pow_add, mul_pow]; ring
  have hsumm : Summable fun n : ℕ ↦ (α⁻¹ - 1) ^ n * dehpTail β c n :=
    (summable_nat_add_iff N).mp (by
      simp_rw [htail]; exact (summable_geometric_of_norm_lt_one hq).mul_left _)
  rw [← hsumm.sum_add_tsum_nat_add N]
  simp_rw [htail]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hq, dehpWeight_apply]
  have hne : 1 - (α⁻¹ - 1) * (β⁻¹ - 1) ≠ 0 := by
    have := lt_of_le_of_lt (le_abs_self _) hq; linarith
  field_simp [hne]

end Papers.arxiv_2501_14953
