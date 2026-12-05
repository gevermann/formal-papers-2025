module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, T. Kucherenko, A. Quas,
   "Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts",
   arXiv:2504.20881, https://arxiv.org/abs/2504.20881v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20881.OneDimSFT

/-!
# One-Step SFT Transition Matrices and Perron–Frobenius Word-Count Bounds

This module develops the transition-matrix and Perron–Frobenius counting machinery for one-sided
one-step subshifts of finite type (`arXiv:2504.20881`, Section 5):

1. **One-step SFTs and essential transition matrix** (`IsOneStepSFT`, `essentialMatrix`):
   exact word-count identity `oneSidedLanguageCard X0p (k + 1) = ∑ a, ∑ b, (M ^ k) a b`.
2. **Perron–Frobenius entry bound and topological entropy**:
   for every nonnegative finite matrix `M` and `r ≥ M.perronRoot`,
   `(M ^ k) i j ≤ C * (k + 1) ^ (Fintype.card ι - 1) * r ^ k`; consequently
   `oneSidedTopEntropy X0p = Real.log (essentialMatrix X0p).perronRoot` and
   `oneSidedLanguageCard X0p j ≤ K * (j + 1) ^ |A| * exp (j * oneSidedTopEntropy X0p)`.

## Source correspondence

* Section 5, word-counting and Perron–Frobenius bounds entering the proof of Theorem 5.1
  (`thm:one_sided_SFT`) of `arXiv:2504.20881`.
-/

public section

noncomputable section

open Filter Function Set SymbolicDynamics.FullShift Dynamics
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2504_20881

/-! ### 1. One-Step SFTs and Essential Transition Matrix -/

section OneStepSFT

variable {A : Type*}

/-- A one-sided subshift `X0p ⊆ A^ℕ` is a one-step subshift of finite type if it is defined by a
nearest-neighbor transition matrix (`oneSidedMarkovShift`). -/
def IsOneStepSFT [TopologicalSpace A] [DiscreteTopology A] (X0p : Subshift A ℕ) : Prop :=
  ∃ M : Matrix A A ℕ, X0p = oneSidedMarkovShift M

lemma isOneStepSFT_def [TopologicalSpace A] [DiscreteTopology A] (X0p : Subshift A ℕ) :
    IsOneStepSFT X0p = ∃ M : Matrix A A ℕ, X0p = oneSidedMarkovShift M := by rfl

lemma isOneStepSFT_iff [TopologicalSpace A] [DiscreteTopology A] {X0p : Subshift A ℕ} :
    IsOneStepSFT X0p ↔ ∃ M : Matrix A A ℕ, X0p = oneSidedMarkovShift M := by exact Iff.rfl

/-- Essential `0`-`1` real transition matrix of a one-sided subshift `X0p`: `1` on pairs `(a, b)`
occurring at coordinates `(0, 1)` of some `x ∈ X0p`, and `0` otherwise. -/
def essentialMatrix [TopologicalSpace A] (X0p : Subshift A ℕ) : Matrix A A ℝ :=
  by classical exact Matrix.of fun a b ↦
    if ∃ x ∈ X0p.carrier, x 0 = a ∧ x 1 = b then 1 else 0

lemma essentialMatrix_nonneg [TopologicalSpace A] (X0p : Subshift A ℕ) (a b : A) :
    0 ≤ essentialMatrix X0p a b := by
  classical
  simp only [essentialMatrix, Matrix.of_apply]
  split_ifs <;> norm_num

lemma essentialMatrix_eq_one_iff [TopologicalSpace A] {X0p : Subshift A ℕ} {a b : A} :
    essentialMatrix X0p a b = 1 ↔ ∃ x ∈ X0p.carrier, x 0 = a ∧ x 1 = b := by
  classical
  simp only [essentialMatrix, Matrix.of_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h1 ↦ absurd h1 zero_ne_one, fun hex ↦ absurd hex h⟩

lemma essentialMatrix_eq_zero_iff [TopologicalSpace A] {X0p : Subshift A ℕ} {a b : A} :
    essentialMatrix X0p a b = 0 ↔ ¬ ∃ x ∈ X0p.carrier, x 0 = a ∧ x 1 = b := by
  classical
  simp only [essentialMatrix, Matrix.of_apply]
  split_ifs with h
  · exact ⟨fun h1 ↦ absurd h1 one_ne_zero, fun hnot ↦ absurd h hnot⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

lemma essentialMatrix_zero_or_one [TopologicalSpace A] (X0p : Subshift A ℕ) (a b : A) :
    essentialMatrix X0p a b = 0 ∨ essentialMatrix X0p a b = 1 := by
  classical
  simp only [essentialMatrix, Matrix.of_apply]
  split_ifs <;> simp

lemma mem_carrier_iff_essentialMatrix [TopologicalSpace A] [DiscreteTopology A]
    {X0p : Subshift A ℕ} (hSFT : IsOneStepSFT X0p) {x : ℕ → A} :
    x ∈ X0p.carrier ↔ ∀ n : ℕ, essentialMatrix X0p (x n) (x (n + 1)) = 1 := by
  refine ⟨fun hx n ↦ essentialMatrix_eq_one_iff.mpr
    ⟨shift n x, X0p.mapsTo n hx, by simp [shift_apply], by simp [shift_apply]⟩, fun hall ↦ ?_⟩
  obtain ⟨M₀, rfl⟩ := hSFT
  change x ∈ oneSidedMarkovShift M₀
  rw [mem_oneSidedMarkovShift_iff]
  intro n
  obtain ⟨y, hy, hy0, hy1⟩ := essentialMatrix_eq_one_iff.mp (hall n)
  have hy' : ∀ k : ℕ, M₀ (y k) (y (k + 1)) = 1 :=
    mem_oneSidedMarkovShift_iff.mp (show y ∈ oneSidedMarkovShift M₀ from hy)
  simpa [hy0, hy1] using hy' 0

lemma mem_oneSidedWords_succ_iff_essentialMatrix [TopologicalSpace A] [DiscreteTopology A]
    {X0p : Subshift A ℕ} (hSFT : IsOneStepSFT X0p) {k : ℕ} (hk : 1 ≤ k) {w : Fin (k + 1) → A} :
    w ∈ oneSidedWords X0p.carrier (k + 1) ↔
      ∀ i : Fin k, essentialMatrix X0p (w i.castSucc) (w i.succ) = 1 := by
  constructor
  · intro hw i
    obtain ⟨x, hx, hxw⟩ := mem_oneSidedWords.mp hw
    have hm := (mem_carrier_iff_essentialMatrix hSFT).mp hx i.1
    have h1 : x i.1 = w i.castSucc := hxw i.castSucc
    have h2 : x (i.1 + 1) = w i.succ := hxw i.succ
    rwa [h1, h2] at hm
  · intro hall
    have hlast := hall ⟨k - 1, by omega⟩
    obtain ⟨y, hy, hy0, hy1⟩ := essentialMatrix_eq_one_iff.mp hlast
    let z : ℕ → A := fun n ↦ if hn : n ≤ k then w ⟨n, by omega⟩ else y (n - (k - 1))
    have hz_eq : ∀ i : Fin (k + 1), z i.1 = w i := fun i ↦ by
      simp [z, Nat.le_of_lt_succ i.2]
    have hz_mem : z ∈ X0p.carrier := by
      rw [mem_carrier_iff_essentialMatrix hSFT]
      intro n
      by_cases hlt : n < k
      · have h1 : z n = w ⟨n, by omega⟩ := by simp [z, hlt.le]
        have h2 : z (n + 1) = w ⟨n + 1, by omega⟩ := by simp [z, hlt]
        rw [h1, h2]
        exact hall ⟨n, hlt⟩
      · by_cases heq : n = k
        · subst n
          have h1 : z k = y 1 := by
            simp only [z, le_refl, ↓reduceDIte]
            simpa [Fin.succ, show k - 1 + 1 = k by omega] using hy1.symm
          have h2 : z (k + 1) = y 2 := by
            simp only [z, show ¬ (k + 1 ≤ k) by omega, ↓reduceDIte]
            congr 1; omega
          rw [h1, h2]
          exact (mem_carrier_iff_essentialMatrix hSFT).mp hy 1
        · have h1 : z n = y (n - (k - 1)) := by simp [z, show ¬ (n ≤ k) by omega]
          have h2 : z (n + 1) = y (n - (k - 1) + 1) := by
            simp only [z, show ¬ (n + 1 ≤ k) by omega, ↓reduceDIte]
            congr 1; omega
          rw [h1, h2]
          exact (mem_carrier_iff_essentialMatrix hSFT).mp hy (n - (k - 1))
    exact mem_oneSidedWords.mpr ⟨z, hz_mem, hz_eq⟩

/-- For a `0`-`1` real matrix `M`, the `(a, b)` entry of `M ^ k` counts length-`k` directed paths
from `a` to `b`. -/
lemma zeroOne_matrix_pow_eq_pathCard [Fintype A] [DecidableEq A]
    {M : Matrix A A ℝ} (h01 : ∀ a b, M a b = 0 ∨ M a b = 1) (k : ℕ) (a b : A) :
    (M ^ k) a b =
      ((Finset.univ.filter fun w : Fin (k + 1) → A ↦
        w 0 = a ∧ w (Fin.last k) = b ∧
        ∀ i : Fin k, M (w i.castSucc) (w i.succ) = 1).card : ℝ) := by
  classical
  induction k generalizing b with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      have hfilt : (Finset.univ.filter fun w : Fin 1 → A ↦
          w 0 = a ∧ w (Fin.last 0) = a ∧ ∀ i : Fin 0, M (w i.castSucc) (w i.succ) = 1) =
          {fun _ ↦ a} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hw0, -, -⟩; ext i; fin_cases i; exact hw0
        · rintro rfl; exact ⟨rfl, rfl, fun i ↦ Fin.elim0 i⟩
      rw [hfilt]; simp
    · have hfilt : (Finset.univ.filter fun w : Fin 1 → A ↦
          w 0 = a ∧ w (Fin.last 0) = b ∧ ∀ i : Fin 0, M (w i.castSucc) (w i.succ) = 1) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro h1 h2 _; exact hab (h1.symm.trans h2)
      rw [hfilt]; simp [hab]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    let S : A → Finset (Fin (k + 1) → A) := fun c ↦
      Finset.univ.filter fun w : Fin (k + 1) → A ↦
        w 0 = a ∧ w (Fin.last k) = c ∧ ∀ i : Fin k, M (w i.castSucc) (w i.succ) = 1
    let T : Finset (Fin (k + 2) → A) :=
      Finset.univ.filter fun w : Fin (k + 2) → A ↦
        w 0 = a ∧ w (Fin.last (k + 1)) = b ∧ ∀ i : Fin (k + 1), M (w i.castSucc) (w i.succ) = 1
    have hcard : (T.card : ℝ) = ∑ c : A, ((S c).card : ℝ) * M c b := by
      have hbi : T.card = ∑ c ∈ Finset.univ.filter (fun c : A ↦ M c b = 1), (S c).card := by
        rw [← Finset.card_biUnion]
        · refine Finset.card_bij
            (fun (w : Fin (k + 2) → A) _ ↦ (fun i : Fin (k + 1) ↦ w i.castSucc)) ?_ ?_ ?_
          · intro w hw
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            refine Finset.mem_biUnion.mpr ⟨w (Fin.last k).castSucc, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              simpa [hw.2.1] using hw.2.2 (Fin.last k)
            · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by simpa using hw.1, fun i ↦ ?_⟩
              rw [← Fin.succ_castSucc]
              exact hw.2.2 i.castSucc
          · intro w₁ hw₁ w₂ hw₂ heq
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
            ext i
            refine Fin.lastCases ?_ (fun j ↦ congrFun heq j) i
            exact hw₁.2.1.trans hw₂.2.1.symm
          · intro u hu
            obtain ⟨c, hc, huS⟩ := Finset.mem_biUnion.mp hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at huS
            refine ⟨Fin.snoc u b, ?_, by ext i; simp [Fin.snoc_castSucc]⟩
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by simpa [Fin.snoc_castSucc] using huS.1, by simp [Fin.snoc_last], fun i ↦ ?_⟩
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simpa [Fin.snoc_castSucc, Fin.snoc_last, huS.2.1] using hc
            · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
              exact huS.2.2 j
        · intro c₁ _ c₂ _ hne
          refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
          exact hu₁.2.1.symm.trans hu₂.2.1
      rw [hbi, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rcases h01 c b with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hcard]
    refine Finset.sum_congr rfl fun c _ ↦ by rw [ih c]

/-- Exact word-counting identity for one-step SFTs: for every `k ≥ 1`,
`oneSidedLanguageCard X0p (k + 1) = ∑ a, ∑ b, (essentialMatrix X0p ^ k) a b`. -/
theorem oneSidedLanguageCard_eq_sum_essentialMatrix_pow [Fintype A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] {X0p : Subshift A ℕ} (hSFT : IsOneStepSFT X0p)
    {k : ℕ} (hk : 1 ≤ k) :
    (oneSidedLanguageCard X0p (k + 1) : ℝ) =
      ∑ a : A, ∑ b : A, (essentialMatrix X0p ^ k) a b := by
  classical
  let M := essentialMatrix X0p
  simp_rw [zeroOne_matrix_pow_eq_pathCard (essentialMatrix_zero_or_one X0p) k]
  norm_cast
  let W : Finset (Fin (k + 1) → A) :=
    Finset.univ.filter fun w : Fin (k + 1) → A ↦ ∀ i : Fin k, M (w i.castSucc) (w i.succ) = 1
  have hW_eq : (oneSidedWords X0p.carrier (k + 1) : Set (Fin (k + 1) → A)) = (W : Set _) := by
    ext w
    simp [W, mem_oneSidedWords_succ_iff_essentialMatrix hSFT hk, M]
  rw [oneSidedLanguageCard_def, hW_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hpart : W.card = ∑ p : A × A, (W.filter fun w ↦ (w 0, w (Fin.last k)) = p).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := fun w : Fin (k + 1) → A ↦ (w 0, w (Fin.last k))) (s := W) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _))
  rw [hpart, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1; ext w
  simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  tauto

end OneStepSFT

/-! ### 2. Perron–Frobenius Entry Bound and Topological Entropy of One-Step SFTs -/

section PerronCounting

private lemma matrix_pow_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) (i j : ι) :
    0 ≤ (M ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (hM l j)

private lemma matrix_pow_mulVec_eigen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {r : ℝ} {v : ι → ℝ} (hMv : M *ᵥ v = r • v) (k : ℕ) :
    (M ^ k) *ᵥ v = (r ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv, smul_smul, pow_succ]

/-- For a finite nonnegative matrix `B` with a strictly positive right eigenvector `v` of
eigenvalue `r ≥ 0`, there exists `C > 0` such that `(B ^ k) i j ≤ C * r ^ k` for all `k, i, j`. -/
lemma exists_pos_matrix_pow_le_of_mulVec_eigen {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {B : Matrix ι ι ℝ} (hB : ∀ i j, 0 ≤ B i j) {r : ℝ} (hr : 0 ≤ r) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hBv : B *ᵥ v = r • v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (i j : ι), (B ^ k) i j ≤ C * r ^ k := by
  let vmax : ℝ := Finset.univ.sup' Finset.univ_nonempty v
  let vmin : ℝ := Finset.univ.inf' Finset.univ_nonempty v
  have hvmin_pos : 0 < vmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hv i
  have hvmax_pos : 0 < vmax := lt_of_lt_of_le hvmin_pos
    ((Finset.inf'_le v (Finset.mem_univ (Classical.arbitrary ι))).trans
      (Finset.le_sup' v (Finset.mem_univ _)))
  refine ⟨vmax / vmin, div_pos hvmax_pos hvmin_pos, fun k i j ↦ ?_⟩
  have heig := matrix_pow_mulVec_eigen hBv k
  have hterm : (B ^ k) i j * v j ≤ r ^ k * v i := by
    have h1 : (B ^ k) i j * v j ≤ ∑ l : ι, (B ^ k) i l * v l :=
      Finset.single_le_sum
        (fun l _ ↦ mul_nonneg (matrix_pow_nonneg hB k i l) (hv l).le) (Finset.mem_univ j)
    have h2 : ∑ l : ι, (B ^ k) i l * v l = r ^ k * v i := by
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun heig i
    linarith
  have hdiv : (B ^ k) i j ≤ (v i / v j) * r ^ k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (hv j)]; linarith
  exact hdiv.trans (mul_le_mul_of_nonneg_right
    (div_le_div₀ hvmax_pos.le (Finset.le_sup' v (Finset.mem_univ i)) hvmin_pos
      (Finset.inf'_le v (Finset.mem_univ j))) (pow_nonneg hr k))

private lemma exists_closed_proper_split_of_not_isIrreducible {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) (hcard : 2 ≤ Fintype.card ι)
    (hnot : ¬ M.IsIrreducible) :
    ∃ S : Set ι, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ a ∈ S, ∀ b ∉ S, M a b = 0 := by
  classical
  have hnot_all : ¬ ∀ i j : ι, Matrix.HasAccess M i j :=
    fun hall ↦ hnot ((Matrix.isIrreducible_iff_forall_hasAccess hM).mpr hall)
  push Not at hnot_all
  obtain ⟨i₀, j₀, hnoacc⟩ := hnot_all
  have hstep : ∀ a b, Matrix.HasAccess M i₀ a → 0 < M a b → Matrix.HasAccess M i₀ b := by
    intro a b hia hab
    obtain ⟨m, hm, hpos⟩ := (Matrix.hasAccess_def M i₀ a).mp hia
    refine (Matrix.hasAccess_def M i₀ b).mpr ⟨m + 1, by omega, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos hpos hab) (Finset.single_le_sum
      (fun l _ ↦ mul_nonneg (matrix_pow_nonneg hM m i₀ l) (hM l b)) (Finset.mem_univ a))
  by_cases hij : i₀ = j₀
  · subst hij
    let S : Set ι := {l : ι | Matrix.HasAccess M i₀ l}
    by_cases hSne : S.Nonempty
    · refine ⟨S, hSne, ⟨i₀, hnoacc⟩, fun a ha b hb ↦ le_antisymm ?_ (hM a b)⟩
      by_contra hpos; push Not at hpos
      exact hb (hstep a b ha hpos)
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      have hcompl : ({i₀} : Set ι)ᶜ.Nonempty := by
        by_contra hem
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hem
        have hle1 : Fintype.card ι ≤ 1 := by
          have : (Finset.univ : Finset ι) = {i₀} := by
            ext x
            have hx : x ∈ ({i₀} : Set ι) := hem.symm ▸ Set.mem_univ x
            simpa using hx
          rw [← Finset.card_univ, this, Finset.card_singleton]
        omega
      refine ⟨{i₀}, ⟨i₀, rfl⟩, hcompl, fun a ha b _ ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp ha]
      refine le_antisymm ?_ (hM i₀ b)
      by_contra hpos; push Not at hpos
      have hmem : b ∈ S := Matrix.hasAccess_of_pos hpos
      rw [hSne] at hmem; exact hmem
  · let S : Set ι := {l : ι | l = i₀ ∨ Matrix.HasAccess M i₀ l}
    refine ⟨S, ⟨i₀, Or.inl rfl⟩, ⟨j₀, fun h ↦ h.elim (fun h1 ↦ hij h1.symm) hnoacc⟩,
      fun a ha b hb ↦ le_antisymm ?_ (hM a b)⟩
    by_contra hpos; push Not at hpos
    rcases ha with rfl | hacc
    · exact hb (Or.inr (Matrix.hasAccess_of_pos hpos))
    · exact hb (Or.inr (hstep a b hacc hpos))

private lemma block_pow_identities {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {S : Set ι} [Fintype S] [Fintype (Sᶜ : Set ι)]
    (hclosed : ∀ a ∈ S, ∀ b ∉ S, M a b = 0) :
    ∀ k : ℕ,
      (∀ (a : S) (b : S), (M ^ k) a.1 b.1 = ((Matrix.submatrixClass M S) ^ k) a b) ∧
      (∀ (a : S) (b : (Sᶜ : Set ι)), (M ^ k) a.1 b.1 = 0) ∧
      (∀ (a : (Sᶜ : Set ι)) (b : (Sᶜ : Set ι)),
        (M ^ k) a.1 b.1 = ((Matrix.submatrixClass M Sᶜ) ^ k) a b) ∧
      (∀ (a : (Sᶜ : Set ι)) (b : S),
        (M ^ k) a.1 b.1 = ∑ t ∈ Finset.range k, ∑ c : (Sᶜ : Set ι), ∑ d : S,
          ((Matrix.submatrixClass M Sᶜ) ^ t) a c * M c.1 d.1 *
            ((Matrix.submatrixClass M S) ^ (k - 1 - t)) d b) := by
  classical
  intro k
  induction k with
  | zero =>
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
    · simp [Matrix.one_apply, Subtype.ext_iff]
    · have hne : a.1 ≠ b.1 := fun h ↦ b.2 (h ▸ a.2)
      simp [hne]
    · simp [Matrix.one_apply, Subtype.ext_iff]
    · have hne : a.1 ≠ b.1 := fun h ↦ a.2 (h ▸ b.2)
      simp [hne]
  | succ k ih =>
    obtain ⟨hSS, hSc, hcc, hcS⟩ := ih
    have hsplit_sum : ∀ f : ι → ℝ,
        ∑ x : ι, f x = (∑ x : S, f x.1) + ∑ x : (Sᶜ : Set ι), f x.1 := fun f ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ι ↦ x ∈ S)]
      congr 1
      · refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun y _ ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩) (fun _ _ ↦ rfl)
      · refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun y _ ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩) (fun _ _ ↦ rfl)
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
    · rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, hsplit_sum]
      have hzero : ∑ x : (Sᶜ : Set ι), M a.1 x.1 * (M ^ k) x.1 b.1 = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [hclosed a.1 a.2 x.1 x.2, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun x _ ↦ by
        rw [Matrix.submatrixClass_apply, hSS x b]
    · rw [pow_succ', Matrix.mul_apply, hsplit_sum]
      rw [Finset.sum_eq_zero (fun x _ ↦ by rw [hSc x b, mul_zero]),
        Finset.sum_eq_zero (fun x _ ↦ by rw [hclosed a.1 a.2 x.1 x.2, zero_mul]), add_zero]
    · rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, hsplit_sum]
      have hzero : ∑ x : S, M a.1 x.1 * (M ^ k) x.1 b.1 = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [hSc x b, mul_zero]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun x _ ↦ by
        rw [Matrix.submatrixClass_apply, hcc x b]
    · rw [pow_succ', Matrix.mul_apply, hsplit_sum, Finset.sum_range_succ']
      have hterm0 : ∑ x : S, M a.1 x.1 * (M ^ k) x.1 b.1 =
          ∑ c : (Sᶜ : Set ι), ∑ d : S,
            ((Matrix.submatrixClass M Sᶜ) ^ 0) a c * M c.1 d.1 *
              ((Matrix.submatrixClass M S) ^ (k + 1 - 1 - 0)) d b := by
        simp only [pow_zero, Matrix.one_apply, Nat.add_sub_cancel, Nat.sub_zero]
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, one_mul]
          exact Finset.sum_congr rfl fun d _ ↦ by rw [hSS d b]
        · intro c _ hca; simp [hca.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      have htail : ∑ x : (Sᶜ : Set ι), M a.1 x.1 * (M ^ k) x.1 b.1 =
          ∑ t ∈ Finset.range k, ∑ c : (Sᶜ : Set ι), ∑ d : S,
            ((Matrix.submatrixClass M Sᶜ) ^ (t + 1)) a c * M c.1 d.1 *
              ((Matrix.submatrixClass M S) ^ (k + 1 - 1 - (t + 1))) d b := by
        simp_rw [hcS, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [show k + 1 - 1 - (t + 1) = k - 1 - t by omega]
        simp_rw [pow_succ', Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Matrix.submatrixClass_apply]; ring
      rw [hterm0, htail, add_comm]

/-- Polynomial-times-exponential entry upper bound for every finite nonnegative matrix `M`:
if `0 < r` and `M.perronRoot ≤ r`, then there exists `C > 0` such that
`(M ^ k) i j ≤ C * (k + 1) ^ (Fintype.card ι - 1) * r ^ k` for all `k, i, j`. -/
theorem matrix_pow_le_poly_mul_perronRoot_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) {r : ℝ} (hr : 0 < r) (hρ : M.perronRoot ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (i j : ι),
      (M ^ k) i j ≤ C * ((k + 1 : ℕ) : ℝ) ^ (Fintype.card ι - 1) * r ^ k := by
  classical
  suffices h : ∀ n : ℕ, ∀ {κ : Type _} [Fintype κ] [DecidableEq κ], Fintype.card κ = n →
      ∀ (B : Matrix κ κ ℝ), (∀ i j, 0 ≤ B i j) → B.perronRoot ≤ r →
      ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (i j : κ),
        (B ^ k) i j ≤ C * ((k + 1 : ℕ) : ℝ) ^ (n - 1) * r ^ k by
    exact h (Fintype.card ι) rfl M hM hρ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro κ _ _ hcard B hB hBρ
    rcases Nat.lt_or_ge n 2 with hlt2 | hge2
    · by_cases hn0 : n = 0
      · have : IsEmpty κ := Fintype.card_eq_zero_iff.mp (hcard.trans hn0)
        exact ⟨1, zero_lt_one, fun _ i ↦ IsEmpty.elim ‹IsEmpty κ› i⟩
      · have hn1 : n = 1 := by omega
        have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
        have hsub : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        obtain ⟨i₀⟩ := ‹Nonempty κ›
        have hB_le : B i₀ i₀ ≤ r := by
          have hrow : ∀ i : κ, B i₀ i₀ ≤ ∑ j : κ, B i j := fun i ↦ by
            rw [Subsingleton.elim i i₀, Fintype.sum_subsingleton _ i₀]
          exact (Matrix.le_perronRoot_of_le_rowSum hB (hB i₀ i₀) hrow).trans hBρ
        refine ⟨1, zero_lt_one, fun k i j ↦ ?_⟩
        rw [Subsingleton.elim i i₀, Subsingleton.elim j i₀, hn1, Nat.sub_self, pow_zero,
          one_mul, one_mul]
        have hpow : (B ^ k) i₀ i₀ = (B i₀ i₀) ^ k := by
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ, Matrix.mul_apply, Fintype.sum_subsingleton _ i₀, ihk, pow_succ]
        rw [hpow]
        exact pow_le_pow_left₀ (hB i₀ i₀) hB_le k
    · have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
      by_cases hirr : B.IsIrreducible
      · obtain ⟨ρ, hρ_pos, hρ_eq, v, _, hv_pos, _, hBv, _, _⟩ :=
          hirr.exists_normalized_perron_eigenvectors
        obtain ⟨C, hC_pos, hC_bd⟩ :=
          exists_pos_matrix_pow_le_of_mulVec_eigen hB hρ_pos.le hv_pos hBv
        refine ⟨C, hC_pos, fun k i j ↦ ?_⟩
        have hpow_le : ρ ^ k ≤ r ^ k := pow_le_pow_left₀ hρ_pos.le (hρ_eq ▸ hBρ) k
        have hk_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (n - 1) :=
          one_le_pow₀ (by exact_mod_cast Nat.succ_pos k)
        calc (B ^ k) i j ≤ C * ρ ^ k := hC_bd k i j
          _ ≤ C * r ^ k := mul_le_mul_of_nonneg_left hpow_le hC_pos.le
          _ ≤ C * ((k + 1 : ℕ) : ℝ) ^ (n - 1) * r ^ k := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left (pow_nonneg hr.le k) hk_ge1) hC_pos.le
      · obtain ⟨S, hSne, hScne, hclosed⟩ :=
          exists_closed_proper_split_of_not_isIrreducible hB (by omega) hirr
        have hcardS_pos : 1 ≤ Fintype.card S :=
          Fintype.card_pos_iff.mpr ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
        have hcardSc_pos : 1 ≤ Fintype.card (Sᶜ : Set κ) :=
          Fintype.card_pos_iff.mpr ⟨⟨hScne.choose, hScne.choose_spec⟩⟩
        have hcard_sum : Fintype.card S + Fintype.card (Sᶜ : Set κ) = n := by
          rw [← hcard, ← Fintype.card_sum]
          exact Fintype.card_congr (Equiv.Set.sumCompl S)
        obtain ⟨C₁, hC₁, hbd₁⟩ := ih (Fintype.card S) (by omega) rfl (Matrix.submatrixClass B S)
          (fun i j ↦ hB i.1 j.1) ((Matrix.perronRoot_submatrixClass_le hB S).trans hBρ)
        obtain ⟨C₂, hC₂, hbd₂⟩ := ih (Fintype.card (Sᶜ : Set κ)) (by omega) rfl
          (Matrix.submatrixClass B Sᶜ) (fun i j ↦ hB i.1 j.1)
          ((Matrix.perronRoot_submatrixClass_le hB Sᶜ).trans hBρ)
        let Bmax : ℝ := 1 + ∑ x : κ, ∑ y : κ, B x y
        have hBmax_pos : 0 < Bmax := by
          have : 0 ≤ ∑ x : κ, ∑ y : κ, B x y :=
            Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hB x y
          linarith
        have hB_le_max : ∀ x y, B x y ≤ Bmax := fun x y ↦ by
          have h1 : B x y ≤ ∑ y' : κ, B x y' :=
            Finset.single_le_sum (fun y' _ ↦ hB x y') (Finset.mem_univ y)
          have h2 : ∑ y' : κ, B x y' ≤ ∑ x' : κ, ∑ y' : κ, B x' y' :=
            Finset.single_le_sum (fun x' _ ↦ Finset.sum_nonneg fun y' _ ↦ hB x' y')
              (Finset.mem_univ x)
          linarith
        let C : ℝ := max (max C₁ C₂)
          (C₂ * C₁ * Bmax * (Fintype.card (Sᶜ : Set κ) : ℝ) * (Fintype.card S : ℝ) * r⁻¹)
        have hC_pos : 0 < C := lt_of_lt_of_le (lt_max_of_lt_left hC₁) (le_max_left _ _)
        refine ⟨C, hC_pos, fun k i j ↦ ?_⟩
        obtain ⟨hSS, hSc, hcc, hcS⟩ := block_pow_identities hclosed k
        have hpow_mono : ∀ m ≤ n - 1,
            ((k + 1 : ℕ) : ℝ) ^ m ≤ ((k + 1 : ℕ) : ℝ) ^ (n - 1) := fun m hm ↦
          pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos k) hm
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
        · rw [show (B ^ k) i j = ((Matrix.submatrixClass B S) ^ k) ⟨i, hi⟩ ⟨j, hj⟩ from
            hSS ⟨i, hi⟩ ⟨j, hj⟩]
          refine (hbd₁ k ⟨i, hi⟩ ⟨j, hj⟩).trans ?_
          have h1 : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_left _ _)
          have h2 : ((k + 1 : ℕ) : ℝ) ^ (Fintype.card S - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (n - 1) :=
            hpow_mono _ (by omega)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (by positivity) hC_pos.le) (pow_nonneg hr.le k)
        · rw [show (B ^ k) i j = 0 from hSc ⟨i, hi⟩ ⟨j, hj⟩]
          positivity
        · rw [show (B ^ k) i j = ∑ t ∈ Finset.range k, ∑ c : (Sᶜ : Set κ), ∑ d : S,
              ((Matrix.submatrixClass B Sᶜ) ^ t) ⟨i, hi⟩ c * B c.1 d.1 *
                ((Matrix.submatrixClass B S) ^ (k - 1 - t)) d ⟨j, hj⟩ from hcS ⟨i, hi⟩ ⟨j, hj⟩]
          have hterm : ∀ t ∈ Finset.range k, ∑ c : (Sᶜ : Set κ), ∑ d : S,
              ((Matrix.submatrixClass B Sᶜ) ^ t) ⟨i, hi⟩ c * B c.1 d.1 *
                ((Matrix.submatrixClass B S) ^ (k - 1 - t)) d ⟨j, hj⟩ ≤
              (C₂ * C₁ * Bmax * (Fintype.card (Sᶜ : Set κ) : ℝ) * (Fintype.card S : ℝ) * r⁻¹) *
                ((k + 1 : ℕ) : ℝ) ^ (Fintype.card (Sᶜ : Set κ) - 1 + (Fintype.card S - 1)) *
                  r ^ k := by
            intro t ht
            have htk : t < k := Finset.mem_range.mp ht
            have h1 : ((t + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : t + 1 ≤ k + 1)
            have h2 : ((k - 1 - t + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : k - 1 - t + 1 ≤ k + 1)
            have hrk : r ^ t * r ^ (k - 1 - t) = r⁻¹ * r ^ k := by
              rw [← pow_add, show t + (k - 1 - t) = k - 1 by omega]
              have hk1 : k = (k - 1) + 1 := by omega
              conv_rhs => rw [hk1, pow_succ]
              field_simp [hr.ne']
            have hinner : ∀ (c : (Sᶜ : Set κ)) (d : S),
                ((Matrix.submatrixClass B Sᶜ) ^ t) ⟨i, hi⟩ c * B c.1 d.1 *
                  ((Matrix.submatrixClass B S) ^ (k - 1 - t)) d ⟨j, hj⟩ ≤
                C₂ * C₁ * Bmax * r⁻¹ *
                  ((k + 1 : ℕ) : ℝ) ^ (Fintype.card (Sᶜ : Set κ) - 1 + (Fintype.card S - 1)) *
                    r ^ k := by
              intro c d
              have hA := (hbd₂ t ⟨i, hi⟩ c).trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 _) hC₂.le)
                (pow_nonneg hr.le t))
              have hD := (hbd₁ (k - 1 - t) d ⟨j, hj⟩).trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 _) hC₁.le)
                (pow_nonneg hr.le _))
              have hnnD : 0 ≤ ((Matrix.submatrixClass B S) ^ (k - 1 - t)) d ⟨j, hj⟩ :=
                matrix_pow_nonneg (fun (x y : S) ↦ hB x.1 y.1) _ _ _
              have hmul1 := mul_le_mul hA (hB_le_max c.1 d.1) (hB c.1 d.1) (by positivity)
              have hmul2 := mul_le_mul hmul1 hD hnnD (by positivity)
              refine hmul2.trans_eq ?_
              rw [pow_add]
              calc C₂ * ((k + 1 : ℕ) : ℝ) ^ (Fintype.card (Sᶜ : Set κ) - 1) * r ^ t * Bmax *
                    (C₁ * ((k + 1 : ℕ) : ℝ) ^ (Fintype.card S - 1) * r ^ (k - 1 - t))
                  = C₂ * C₁ * Bmax * (r ^ t * r ^ (k - 1 - t)) *
                    (((k + 1 : ℕ) : ℝ) ^ (Fintype.card (Sᶜ : Set κ) - 1) *
                      ((k + 1 : ℕ) : ℝ) ^ (Fintype.card S - 1)) := by ring
                _ = C₂ * C₁ * Bmax * (r⁻¹ * r ^ k) *
                    (((k + 1 : ℕ) : ℝ) ^ (Fintype.card (Sᶜ : Set κ) - 1) *
                      ((k + 1 : ℕ) : ℝ) ^ (Fintype.card S - 1)) := by rw [hrk]
                _ = C₂ * C₁ * Bmax * r⁻¹ *
                    (((k + 1 : ℕ) : ℝ) ^ (Fintype.card (Sᶜ : Set κ) - 1) *
                      ((k + 1 : ℕ) : ℝ) ^ (Fintype.card S - 1)) * r ^ k := by ring
            calc ∑ c : (Sᶜ : Set κ), ∑ d : S,
                  ((Matrix.submatrixClass B Sᶜ) ^ t) ⟨i, hi⟩ c * B c.1 d.1 *
                    ((Matrix.submatrixClass B S) ^ (k - 1 - t)) d ⟨j, hj⟩
                ≤ ∑ _c : (Sᶜ : Set κ), ∑ _d : S,
                  C₂ * C₁ * Bmax * r⁻¹ *
                    ((k + 1 : ℕ) : ℝ) ^ (Fintype.card (Sᶜ : Set κ) - 1 + (Fintype.card S - 1)) *
                      r ^ k :=
                  Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ hinner c d
              _ = (C₂ * C₁ * Bmax * (Fintype.card (Sᶜ : Set κ) : ℝ) * (Fintype.card S : ℝ) * r⁻¹) *
                    ((k + 1 : ℕ) : ℝ) ^ (Fintype.card (Sᶜ : Set κ) - 1 + (Fintype.card S - 1)) *
                      r ^ k := by simp [Finset.sum_const, nsmul_eq_mul]; ring
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hexp : Fintype.card (Sᶜ : Set κ) - 1 + (Fintype.card S - 1) + 1 = n - 1 := by omega
          have hC_ge : C₂ * C₁ * Bmax * (Fintype.card (Sᶜ : Set κ) : ℝ) *
              (Fintype.card S : ℝ) * r⁻¹ ≤ C := le_max_right _ _
          have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
          calc (k : ℝ) * ((C₂ * C₁ * Bmax * (Fintype.card (Sᶜ : Set κ) : ℝ) *
                (Fintype.card S : ℝ) * r⁻¹) *
                ((k + 1 : ℕ) : ℝ) ^ (Fintype.card (Sᶜ : Set κ) - 1 + (Fintype.card S - 1)) *
                  r ^ k)
              ≤ ((k + 1 : ℕ) : ℝ) * (C *
                ((k + 1 : ℕ) : ℝ) ^ (Fintype.card (Sᶜ : Set κ) - 1 + (Fintype.card S - 1)) *
                  r ^ k) :=
                mul_le_mul hk_le (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hC_ge (by positivity)) (pow_nonneg hr.le k))
                  (by positivity) (by positivity)
            _ = C * ((k + 1 : ℕ) : ℝ) ^ (n - 1) * r ^ k := by
                rw [← hexp, pow_succ]; ring
        · rw [show (B ^ k) i j = ((Matrix.submatrixClass B Sᶜ) ^ k) ⟨i, hi⟩ ⟨j, hj⟩ from
            hcc ⟨i, hi⟩ ⟨j, hj⟩]
          refine (hbd₂ k ⟨i, hi⟩ ⟨j, hj⟩).trans ?_
          have h1 : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_left _ _)
          have h2 : ((k + 1 : ℕ) : ℝ) ^ (Fintype.card (Sᶜ : Set κ) - 1) ≤
              ((k + 1 : ℕ) : ℝ) ^ (n - 1) := hpow_mono _ (by omega)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (by positivity) hC_pos.le) (pow_nonneg hr.le k)

/-- For every nonempty one-step SFT `X0p`, the essential transition matrix has Perron root `≥ 1`. -/
theorem one_le_perronRoot_essentialMatrix {A : Type*} [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] {X0p : Subshift A ℕ} (hSFT : IsOneStepSFT X0p)
    (hX₀ : X0p.carrier.Nonempty) :
    1 ≤ (essentialMatrix X0p).perronRoot := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨C, hC, ρ, hρ, hbd⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hlt
  have hsum_le : ∀ k : ℕ, 1 ≤ k →
      (1 : ℝ) ≤ ((Fintype.card A : ℝ) ^ 2 * C) * ρ ^ k := fun k hk ↦ by
    have h1 : (1 : ℝ) ≤ (oneSidedLanguageCard X0p (k + 1) : ℝ) := by
      exact_mod_cast one_le_oneSidedLanguageCard hX₀ (k + 1)
    rw [oneSidedLanguageCard_eq_sum_essentialMatrix_pow hSFT hk] at h1
    refine h1.trans ?_
    calc ∑ a : A, ∑ b : A, (essentialMatrix X0p ^ k) a b
        ≤ ∑ _a : A, ∑ _b : A, C * ρ ^ k :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            (le_abs_self _).trans (hbd k a b)
      _ = ((Fintype.card A : ℝ) ^ 2 * C) * ρ ^ k := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have htend : Tendsto (fun k : ℕ ↦ ((Fintype.card A : ℝ) ^ 2 * C) * ρ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul
      ((Fintype.card A : ℝ) ^ 2 * C)
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hsum_le⟩)
  linarith

private lemma oneSidedLanguageCard_mul_le {A : Type*} [Finite A] [TopologicalSpace A]
    (X0p : Subshift A ℕ) (m n : ℕ) :
    oneSidedLanguageCard X0p (m + n) ≤
      oneSidedLanguageCard X0p m * oneSidedLanguageCard X0p n := by
  classical
  let f : (Fin (m + n) → A) → (Fin m → A) × (Fin n → A) := fun w ↦
    (fun i ↦ w ⟨i.1, by omega⟩, fun j ↦ w ⟨m + j.1, by omega⟩)
  have hinj : Function.Injective f := fun w₁ w₂ heq ↦ funext fun ⟨k, hk⟩ ↦ by
    by_cases hlt : k < m
    · exact congrFun (congrArg Prod.fst heq) ⟨k, hlt⟩
    · have hj : k - m < n := by omega
      simpa [f, Nat.add_sub_of_le (not_lt.mp hlt)] using
        congrFun (congrArg Prod.snd heq) ⟨k - m, hj⟩
  have hsub : f '' oneSidedWords X0p.carrier (m + n) ⊆
      oneSidedWords X0p.carrier m ×ˢ oneSidedWords X0p.carrier n := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, hxw⟩ := mem_oneSidedWords.mp hw
    refine ⟨mem_oneSidedWords.mpr ⟨x, hx, fun i ↦ hxw ⟨i.1, by omega⟩⟩,
      mem_oneSidedWords.mpr ⟨shift m x, X0p.mapsTo m hx, fun j ↦ by
        simpa [shift_apply] using hxw ⟨m + j.1, by omega⟩⟩⟩
  calc oneSidedLanguageCard X0p (m + n)
      = Nat.card (oneSidedWords X0p.carrier (m + n)) := oneSidedLanguageCard_def _ _
    _ = Nat.card (f '' oneSidedWords X0p.carrier (m + n)) :=
        (Nat.card_image_of_injective hinj _).symm
    _ ≤ Nat.card (oneSidedWords X0p.carrier m ×ˢ oneSidedWords X0p.carrier n) :=
        Nat.card_mono (Set.toFinite _) hsub
    _ = oneSidedLanguageCard X0p m * oneSidedLanguageCard X0p n := by
        rw [oneSidedLanguageCard_def, oneSidedLanguageCard_def, ← Nat.card_prod]
        exact Nat.card_congr (Equiv.Set.prod _ _)

private lemma oneSidedLanguageCard_mul_nat_le {A : Type*} [Finite A] [TopologicalSpace A]
    (X0p : Subshift A ℕ) (n q : ℕ) :
    oneSidedLanguageCard X0p (q * n) ≤ oneSidedLanguageCard X0p n ^ q := by
  induction q with
  | zero =>
    rw [zero_mul, pow_zero, oneSidedLanguageCard_def]
    have hle : Nat.card (oneSidedWords X0p.carrier 0) ≤ Nat.card (Set.univ : Set (Fin 0 → A)) :=
      Nat.card_mono (Set.toFinite _) (Set.subset_univ _)
    simpa using hle
  | succ q ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (oneSidedLanguageCard_mul_le X0p (q * n) n).trans (Nat.mul_le_mul_right _ ih)

private lemma tendsto_log_nat_div_nat :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ div_nonneg (Real.log_natCast_nonneg n)
    (Nat.cast_nonneg n)) ?_ hsq
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hs_pos]
    rw [Real.log_sqrt hn_pos.le] at h1; linarith
  calc Real.log (n : ℝ) / (n : ℝ) ≤ (2 * Real.sqrt (n : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hlog_le hn_pos.le
    _ = 2 / Real.sqrt (n : ℝ) := by
        rw [div_eq_div_iff hn_pos.ne' hs_pos.ne', mul_assoc, Real.mul_self_sqrt hn_pos.le]

/-- Exact topological entropy of a nonempty one-step SFT equals the logarithm of the Perron root
of its essential transition matrix. -/
theorem oneSidedTopEntropy_eq_log_perronRoot_essentialMatrix {A : Type*} [Fintype A]
    [TopologicalSpace A] [DiscreteTopology A] {X0p : Subshift A ℕ} (hSFT : IsOneStepSFT X0p)
    (hX₀ : X0p.carrier.Nonempty) :
    oneSidedTopEntropy X0p = Real.log (essentialMatrix X0p).perronRoot := by
  classical
  have : Nonempty A := ⟨hX₀.choose 0⟩
  let M := essentialMatrix X0p
  have hρ_ge1 : 1 ≤ M.perronRoot := one_le_perronRoot_essentialMatrix hSFT hX₀
  have hρ_pos : 0 < M.perronRoot := lt_of_lt_of_le zero_lt_one hρ_ge1
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hbd⟩ := matrix_pow_le_poly_mul_perronRoot_pow
      (essentialMatrix_nonneg X0p) hρ_pos le_rfl
    let K : ℝ := (Fintype.card A : ℝ) ^ 2 * C
    have hK_pos : 0 < K := by positivity
    have hle_k : ∀ k : ℕ, 1 ≤ k →
        oneSidedTopEntropy X0p ≤
          (Real.log K + ((Fintype.card A - 1 : ℕ) : ℝ) * Real.log (k + 1 : ℕ) +
            (k : ℝ) * Real.log M.perronRoot) / ((k + 1 : ℕ) : ℝ) := by
      intro k hk
      have hcard_le : (oneSidedLanguageCard X0p (k + 1) : ℝ) ≤
          K * ((k + 1 : ℕ) : ℝ) ^ (Fintype.card A - 1) * M.perronRoot ^ k := by
        rw [oneSidedLanguageCard_eq_sum_essentialMatrix_pow hSFT hk]
        calc ∑ a : A, ∑ b : A, (M ^ k) a b
            ≤ ∑ _a : A, ∑ _b : A, C * ((k + 1 : ℕ) : ℝ) ^ (Fintype.card A - 1) *
                M.perronRoot ^ k :=
              Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hbd k a b
          _ = K * ((k + 1 : ℕ) : ℝ) ^ (Fintype.card A - 1) * M.perronRoot ^ k := by
              simp [K, Finset.sum_const, nsmul_eq_mul]; ring
      refine (oneSidedTopEntropy_le_div hX₀ (by omega)).trans (div_le_div_of_nonneg_right ?_
        (Nat.cast_nonneg _))
      have hlog := Real.log_le_log (Nat.cast_pos.mpr (one_le_oneSidedLanguageCard hX₀ (k + 1)))
        hcard_le
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      rw [Real.log_mul (by positivity) (pow_pos hρ_pos k).ne',
        Real.log_mul hK_pos.ne' (pow_pos hk1_pos _).ne', Real.log_pow, Real.log_pow] at hlog
      exact hlog
    have hdiv1 : Tendsto (fun k : ℕ ↦ Real.log K / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
    have hdiv2 : Tendsto (fun k : ℕ ↦
        ((Fintype.card A - 1 : ℕ) : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_log_nat_div_nat.comp (tendsto_add_atTop_nat 1)).const_mul
        ((Fintype.card A - 1 : ℕ) : ℝ)
    have hdiv3 : Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * Real.log M.perronRoot)
        atTop (𝓝 (Real.log M.perronRoot)) := by
      have hratio : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hne]; ring
      simpa using hratio.mul_const (Real.log M.perronRoot)
    have hlim : Tendsto (fun k : ℕ ↦
        (Real.log K + ((Fintype.card A - 1 : ℕ) : ℝ) * Real.log (k + 1 : ℕ) +
          (k : ℝ) * Real.log M.perronRoot) / ((k + 1 : ℕ) : ℝ))
        atTop (𝓝 (Real.log M.perronRoot)) := by
      have hsum := (hdiv1.add hdiv2).add hdiv3
      rw [zero_add, zero_add] at hsum
      exact hsum.congr fun k ↦ by ring
    exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, hle_k⟩)
  · rw [oneSidedTopEntropy_def]
    refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨n, hn, rfl⟩
    have hn1 : 1 ≤ n := hn
    have hpow_le : ∀ q : ℕ, 2 ≤ q →
        M.perronRoot ^ (q * n - 1) ≤ (oneSidedLanguageCard X0p n : ℝ) ^ q := fun q hq ↦ by
      have hqn2 : 2 ≤ q * n := by nlinarith
      have hm_pos : 1 ≤ q * n - 1 := by omega
      have hcard_ge : M.perronRoot ^ (q * n - 1) ≤ (oneSidedLanguageCard X0p (q * n) : ℝ) := by
        refine le_of_forall_pos_le_add fun ε hε ↦ (Matrix.perronRoot_lt_of_pow_rowSum_lt
          (essentialMatrix_nonneg X0p) (by omega)
          (M := (oneSidedLanguageCard X0p (q * n) : ℝ) + ε) fun a ↦ ?_).le
        have hsum_eq := oneSidedLanguageCard_eq_sum_essentialMatrix_pow hSFT hm_pos
        rw [show q * n - 1 + 1 = q * n by omega] at hsum_eq
        have hrow : ∑ b : A, (M ^ (q * n - 1)) a b ≤ ∑ c : A, ∑ b : A, (M ^ (q * n - 1)) c b :=
          Finset.single_le_sum (fun c _ ↦ Finset.sum_nonneg fun b _ ↦
            matrix_pow_nonneg (essentialMatrix_nonneg X0p) _ c b) (Finset.mem_univ a)
        linarith
      exact hcard_ge.trans (by exact_mod_cast oneSidedLanguageCard_mul_nat_le X0p n q)
    have hlog_q : ∀ q : ℕ, 2 ≤ q →
        (((q * n - 1 : ℕ) : ℝ) / ((q * n : ℕ) : ℝ)) * Real.log M.perronRoot ≤
          Real.log (oneSidedLanguageCard X0p n) / (n : ℝ) := fun q hq ↦ by
      have h1 := Real.log_le_log (pow_pos hρ_pos _) (hpow_le q hq)
      rw [Real.log_pow, Real.log_pow] at h1
      have hqn_pos : (0 : ℝ) < ((q * n : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith : 0 < q * n)
      have hdiv := div_le_div_of_nonneg_right h1 hqn_pos.le
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc (((q * n - 1 : ℕ) : ℝ) / ((q * n : ℕ) : ℝ)) * Real.log M.perronRoot
          = (((q * n - 1 : ℕ) : ℝ) * Real.log M.perronRoot) / ((q * n : ℕ) : ℝ) := by ring
        _ ≤ ((q : ℝ) * Real.log (oneSidedLanguageCard X0p n)) / ((q * n : ℕ) : ℝ) := hdiv
        _ = Real.log (oneSidedLanguageCard X0p n) / (n : ℝ) := by
            push_cast; field_simp [hq_ne, hn_ne]
    have hratio : Tendsto (fun q : ℕ ↦
        (((q * n - 1 : ℕ) : ℝ) / ((q * n : ℕ) : ℝ)) * Real.log M.perronRoot)
        atTop (𝓝 (Real.log M.perronRoot)) := by
      have hqn_top : Tendsto (fun q : ℕ ↦ ((q * n : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun q ↦ Nat.le_mul_of_pos_right q hn1) tendsto_id)
      have h0 : Tendsto (fun q : ℕ ↦ (1 : ℝ) / ((q * n : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hqn_top
      have h1 : Tendsto (fun q : ℕ ↦ (1 : ℝ) - 1 / ((q * n : ℕ) : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have h2 : Tendsto (fun q : ℕ ↦ ((q * n - 1 : ℕ) : ℝ) / ((q * n : ℕ) : ℝ)) atTop (𝓝 1) := by
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with q hq
        have hqn1 : 1 ≤ q * n := by nlinarith
        have hne : ((q * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub hqn1, Nat.cast_one, sub_div, div_self hne]
      simpa using h2.mul_const (Real.log M.perronRoot)
    exact le_of_tendsto hratio (eventually_atTop.mpr ⟨2, hlog_q⟩)

/-- Polynomial-times-exponential word-count upper bound for every nonempty one-step SFT `X0p`:
there exists `K ≥ 1` such that for all `j ≥ 1`,
`oneSidedLanguageCard X0p j ≤ K * (j + 1) ^ |A| * exp (j * oneSidedTopEntropy X0p)`. -/
theorem oneSidedLanguageCard_le_poly_mul_exp_entropy {A : Type*} [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] {X0p : Subshift A ℕ} (hSFT : IsOneStepSFT X0p)
    (hX₀ : X0p.carrier.Nonempty) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ j : ℕ, 1 ≤ j →
      (oneSidedLanguageCard X0p j : ℝ) ≤
        K * ((j + 1 : ℕ) : ℝ) ^ (Fintype.card A) *
          Real.exp ((j : ℝ) * oneSidedTopEntropy X0p) := by
  classical
  have : Nonempty A := ⟨hX₀.choose 0⟩
  let M := essentialMatrix X0p
  have hρ_ge1 : 1 ≤ M.perronRoot := one_le_perronRoot_essentialMatrix hSFT hX₀
  have hρ_pos : 0 < M.perronRoot := lt_of_lt_of_le zero_lt_one hρ_ge1
  obtain ⟨C, hC, hbd⟩ := matrix_pow_le_poly_mul_perronRoot_pow
    (essentialMatrix_nonneg X0p) hρ_pos le_rfl
  let K : ℝ := max (Fintype.card A : ℝ) ((Fintype.card A : ℝ) ^ 2 * C)
  have hK1 : 1 ≤ K := le_trans (by exact_mod_cast Fintype.card_pos (α := A)) (le_max_left _ _)
  refine ⟨K, hK1, fun j hj ↦ ?_⟩
  rw [oneSidedTopEntropy_eq_log_perronRoot_essentialMatrix hSFT hX₀,
    Real.exp_nat_mul, Real.exp_log hρ_pos]
  rcases eq_or_lt_of_le hj with rfl | hj2
  · have hcard1 : oneSidedLanguageCard X0p 1 ≤ Fintype.card A := by
      rw [oneSidedLanguageCard_def]
      calc Nat.card (oneSidedWords X0p.carrier 1) ≤ Nat.card (Set.univ : Set (Fin 1 → A)) :=
            Nat.card_mono (Set.toFinite _) (Set.subset_univ _)
        _ = Fintype.card A := by simp
    have h1 : (oneSidedLanguageCard X0p 1 : ℝ) ≤ K :=
      (by exact_mod_cast hcard1 : (oneSidedLanguageCard X0p 1 : ℝ) ≤ Fintype.card A).trans
        (le_max_left _ _)
    have h2 : (1 : ℝ) ≤ ((1 + 1 : ℕ) : ℝ) ^ Fintype.card A := one_le_pow₀ (by norm_num)
    calc (oneSidedLanguageCard X0p 1 : ℝ) ≤ K := h1
      _ ≤ K * ((1 + 1 : ℕ) : ℝ) ^ Fintype.card A := le_mul_of_one_le_right (by linarith) h2
      _ ≤ K * ((1 + 1 : ℕ) : ℝ) ^ Fintype.card A * M.perronRoot ^ 1 := by
          rw [pow_one]; exact le_mul_of_one_le_right (by positivity) hρ_ge1
  · have hk1 : 1 ≤ j - 1 := by omega
    have hsum := oneSidedLanguageCard_eq_sum_essentialMatrix_pow hSFT hk1
    rw [show j - 1 + 1 = j by omega] at hsum
    rw [hsum]
    have hle_pow : ((j - 1 + 1 : ℕ) : ℝ) ^ (Fintype.card A - 1) ≤
        ((j + 1 : ℕ) : ℝ) ^ Fintype.card A := by
      have hbase : ((j - 1 + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j - 1 + 1 ≤ j + 1)
      calc ((j - 1 + 1 : ℕ) : ℝ) ^ (Fintype.card A - 1)
          ≤ ((j + 1 : ℕ) : ℝ) ^ (Fintype.card A - 1) := pow_le_pow_left₀ (by positivity) hbase _
        _ ≤ ((j + 1 : ℕ) : ℝ) ^ Fintype.card A :=
            pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ j + 1)) (Nat.sub_le _ _)
    have hρ_pow : M.perronRoot ^ (j - 1) ≤ M.perronRoot ^ j :=
      pow_le_pow_right₀ hρ_ge1 (Nat.sub_le j 1)
    calc ∑ a : A, ∑ b : A, (M ^ (j - 1)) a b
        ≤ ∑ _a : A, ∑ _b : A, C * ((j - 1 + 1 : ℕ) : ℝ) ^ (Fintype.card A - 1) *
            M.perronRoot ^ (j - 1) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hbd (j - 1) a b
      _ = ((Fintype.card A : ℝ) ^ 2 * C) * ((j - 1 + 1 : ℕ) : ℝ) ^ (Fintype.card A - 1) *
            M.perronRoot ^ (j - 1) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ K * ((j + 1 : ℕ) : ℝ) ^ Fintype.card A * M.perronRoot ^ j :=
          mul_le_mul (mul_le_mul (le_max_right _ _) hle_pow (by positivity) (by linarith))
            hρ_pow (by positivity) (by positivity)

end PerronCounting

end Papers.arxiv_2504_20881
