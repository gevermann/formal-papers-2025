module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristan Temme, Pawel Wocjan, "Quantized
   Markov Chain Couplings that Prepare Qsamples", arXiv:2504.02651 (v1),
   https://arxiv.org/abs/2504.02651, DOI: https://doi.org/10.22331/q-2025-12-18-1951. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Analysis.Matrix.SingularValues
public import TauCeti.Probability.Distributions.HardCore
public import Papers.arxiv_2504_02651.CompletePositivity
public import Papers.arxiv_2504_02651.GrandCouplingModels

/-!
# Examples of Quantized Grand Couplings and General Implementation Theorem

Formalizes Subsections 5.2–5.5 (Equations 68–76 and Theorem 20) of Kristan Temme and Pawel Wocjan,
*Quantized Markov Chain Couplings that Prepare Qsamples* (`arXiv:2504.02651v1`), in Lean with
standard Lean axioms: hypercube walk (§5.2, Eq. 68–70), random $q$-colorings (§5.3, Eq. 72),
hardcore model with fugacity $\lambda$ (§5.4, Eq. 75–76), and Theorem 20 (§5.5).
Source: `quantum_journal_version.tex` (L1142–1286).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_02651

open Matrix Finset ProbabilityTheory
open scoped BigOperators Matrix ComplexOrder NNReal ENNReal

/-! ### 0. Shared grand-coupling contraction, path-coupling, and symmetric-chain helpers -/

private lemma isColStationary_uniform_of_symm {Ω : Type*} [Fintype Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsColStochastic P) (hsymm : ∀ x' x, P x' x = P x x') :
    IsColStationary P (fun _ : Ω ↦ (Fintype.card Ω : ℝ)⁻¹) := by
  ext x'; simp only [mulVec, dotProduct, ← sum_mul]
  rw [show ∑ x : Ω, P x' x = 1 from by simp_rw [hsymm x' _]; exact hP.col_sum x', one_mul]

private lemma sum_grandCoupling_mul {Ω R : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype R]
    (f : Ω → R → Ω) (prob : R → ℝ) (g : Ω × Ω → ℝ) (x y : Ω) :
    ∑ p' : Ω × Ω, grandCoupling f prob p' (x, y) * g p' = ∑ r : R, prob r * g (f x r, f y r) := by
  rw [Fintype.sum_prod_type]; simp_rw [grandCoupling_apply, sum_filter, sum_mul, ite_and]
  have h1 (x' : Ω) : (∑ y', ∑ r, (if f x r = x' then if f y r = y' then prob r else 0 else 0) *
      g (x', y')) = ∑ r, ∑ y', (if f x r = x' then if f y r = y' then prob r else 0 else 0) *
      g (x', y') := sum_comm
  simp_rw [h1]; rw [sum_comm]; refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_eq_single (f x r) (fun _ _ h ↦ sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp),
    sum_eq_single (f y r) (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]; simp

private lemma matrix_pow_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : ∀ a b, 0 ≤ M a b) (m : ℕ) (a b : ι) : 0 ≤ (M ^ m) a b := by
  induction m generalizing a b with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ _ ih =>
    rw [pow_succ, Matrix.mul_apply]; exact sum_nonneg fun z _ ↦ mul_nonneg (ih a z) (hM z b)

private lemma expectedHamming_step_le_of_adj {V A R : Type*} [Fintype V] [DecidableEq A]
    [Fintype R] (step : (V → A) → R → (V → A)) (prob : R → ℝ) (hprob : ∀ r, 0 ≤ prob r)
    {α : ℝ} (hadj : ∀ x y : V → A, hammingDist x y = 1 →
      ∑ r : R, prob r * (hammingDist (step x r) (step y r) : ℝ) ≤ α) (x y : V → A) :
    ∑ r : R, prob r * (hammingDist (step x r) (step y r) : ℝ) ≤ α * (hammingDist x y : ℝ) := by
  classical
  suffices h : ∀ k : ℕ, ∀ x : V → A, hammingDist x y = k →
      ∑ r : R, prob r * (hammingDist (step x r) (step y r) : ℝ) ≤ α * (k : ℝ) from
    h (hammingDist x y) x rfl
  intro k; induction k with
  | zero => intro x hk; obtain rfl := hammingDist_eq_zero.mp hk; simp
  | succ k ih =>
    intro x hk
    obtain ⟨i, hxi⟩ := Function.ne_iff.mp (hammingDist_pos.mp (by omega : 0 < hammingDist x y))
    let z := Function.update x i (y i)
    have hxz : hammingDist x z = 1 := by
      rw [hammingDist, show (univ.filter fun j ↦ x j ≠ z j) = {i} from by
        ext j; by_cases h : j = i <;> simp [z, h, hxi], card_singleton]
    have hzy : hammingDist z y = k := by
      have hmem : i ∈ univ.filter fun j ↦ x j ≠ y j := mem_filter.mpr ⟨mem_univ i, hxi⟩
      have := card_erase_add_one hmem
      rw [hammingDist, show (univ.filter fun j ↦ z j ≠ y j) =
        (univ.filter fun j ↦ x j ≠ y j).erase i from by ext j; by_cases h : j = i <;> simp [z, h]]
      rw [hammingDist] at hk; omega
    have htri : ∑ r, prob r * (hammingDist (step x r) (step y r) : ℝ) ≤
        ∑ r, prob r * (hammingDist (step x r) (step z r) : ℝ) +
          ∑ r, prob r * (hammingDist (step z r) (step y r) : ℝ) := by
      rw [← sum_add_distrib]; refine sum_le_sum fun r _ ↦ ?_; rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast hammingDist_triangle (step x r) (step z r) (step y r)) (hprob r)
    have := hadj x z hxz; have := ih z hzy; push_cast; linarith

private lemma coalescenceTail_extStep_le {Ω R V A : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype R]
    [Fintype V] [DecidableEq A] (f : Ω → R → Ω) (extStep : (V → A) → R → (V → A))
    (val : Ω → (V → A)) (hval : Function.Injective val)
    (hcoe : ∀ x r, val (f x r) = extStep (val x) r) {prob : R → ℝ} (hprob : ∀ r, 0 ≤ prob r)
    {rate : ℝ} (hrate : 0 ≤ 1 - rate / (Fintype.card V : ℝ))
    (hadj : ∀ x y : V → A, hammingDist x y = 1 →
      ∑ r : R, prob r * (hammingDist (extStep x r) (extStep y r) : ℝ) ≤
        1 - rate / (Fintype.card V : ℝ)) (x y : Ω) (m : ℕ) :
    coalescenceTail (grandCoupling f prob) x y m ≤
      (Fintype.card V : ℝ) * Real.exp (-(m : ℝ) * rate / (Fintype.card V : ℝ)) := by
  let C := grandCoupling f prob; let α : ℝ := 1 - rate / (Fintype.card V : ℝ)
  have hC : ∀ a b, 0 ≤ C a b := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by
    dsimp only [C]; rw [grandCoupling_apply]; exact sum_nonneg fun r _ ↦ hprob r
  have htail : coalescenceTail C x y m ≤
      ∑ p' : Ω × Ω, (C ^ m) p' (x, y) * (hammingDist (val p'.1) (val p'.2) : ℝ) := by
    rw [coalescenceTail_def, sum_filter]; refine sum_le_sum fun p' _ ↦ ?_
    by_cases hp' : p'.1 ≠ p'.2
    · have h1 : (1 : ℝ) ≤ hammingDist (val p'.1) (val p'.2) := by
        exact_mod_cast hammingDist_pos.mpr fun h ↦ hp' (hval h)
      simpa [hp'] using le_mul_of_one_le_right (matrix_pow_nonneg hC m p' (x, y)) h1
    · simp [hp', mul_nonneg (matrix_pow_nonneg hC m p' (x, y)) (Nat.cast_nonneg _)]
  have hpow : ∀ k a b, ∑ p' : Ω × Ω, (C ^ k) p' (a, b) * (hammingDist (val p'.1) (val p'.2) : ℝ) ≤
      α ^ k * (hammingDist (val a) (val b) : ℝ) := fun k ↦ by
    induction k with
    | zero => intro a b; simp [Matrix.one_apply]
    | succ k ih =>
      intro a b; rw [pow_succ', pow_succ' α k, mul_assoc]; simp_rw [Matrix.mul_apply, sum_mul]
      rw [sum_comm]
      have hstep (u v : Ω) : ∑ p' : Ω × Ω, C p' (u, v) * (C ^ k) (u, v) (a, b) *
          (hammingDist (val p'.1) (val p'.2) : ℝ) ≤
          α * ((C ^ k) (u, v) (a, b) * (hammingDist (val u) (val v) : ℝ)) := by
        rw [show ∑ p' : Ω × Ω, C p' (u, v) * (C ^ k) (u, v) (a, b) *
            (hammingDist (val p'.1) (val p'.2) : ℝ) = (C ^ k) (u, v) (a, b) *
            ∑ p' : Ω × Ω, C p' (u, v) * (hammingDist (val p'.1) (val p'.2) : ℝ) from by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]
        refine (mul_le_mul_of_nonneg_left ((sum_grandCoupling_mul f prob _ u v).trans_le (by
          simpa only [hcoe] using expectedHamming_step_le_of_adj extStep prob hprob hadj
            (val u) (val v))) (matrix_pow_nonneg hC k (u, v) (a, b))).trans_eq (by ring)
      exact (sum_le_sum fun ⟨u, v⟩ _ ↦ hstep u v).trans
        (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (ih a b) hrate)
  have hexp : α ^ m ≤ Real.exp (-(m : ℝ) * rate / (Fintype.card V : ℝ)) :=
    (pow_le_pow_left₀ hrate (Real.one_sub_le_exp_neg _) m).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  have hdist : (hammingDist (val x) (val y) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast hammingDist_le_card_fintype (x := val x) (y := val y)
  exact (htail.trans (hpow m x y)).trans (by
    rw [mul_comm (Fintype.card V : ℝ)]
    exact (mul_le_mul_of_nonneg_left hdist (pow_nonneg hrate m)).trans
      (mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _)))

private lemma exists_unique_diff_of_hammingDist_eq_one {V A : Type*} [Fintype V] [DecidableEq A]
    {x y : V → A} (hxy : hammingDist x y = 1) :
    ∃ v₀ : V, x v₀ ≠ y v₀ ∧ ∀ w, w ≠ v₀ → x w = y w := by
  obtain ⟨v₀, hne, hu⟩ := SimpleGraph.hammingGraph_adj_iff_existsUnique.mp
    (SimpleGraph.hammingGraph_adj_iff_hammingDist_eq_one.mpr hxy)
  exact ⟨v₀, hne, fun w hw ↦ by_contra fun h ↦ hw (hu w h)⟩

private lemma hammingDist_update_pair {V A : Type*} [Fintype V] [DecidableEq V] [DecidableEq A]
    {x y : V → A} {v₀ : V} (hv₀ : x v₀ ≠ y v₀) (hagree : ∀ w, w ≠ v₀ → x w = y w)
    (v : V) (a b : A) :
    hammingDist (Function.update x v a) (Function.update y v b) =
      (if v = v₀ then 0 else 1) + (if a = b then 0 else 1) := by
  rw [hammingDist, card_filter, ← add_sum_erase univ _ (mem_univ v), Nat.add_comm]
  simp only [Function.update_self]; congr 1
  · by_cases hvv₀ : v = v₀
    · subst hvv₀; simp only [↓reduceIte]; refine sum_eq_zero fun w hw ↦ ?_
      simp only [mem_erase, mem_univ, and_true] at hw; simp [Function.update_of_ne hw, hagree w hw]
    · simp only [hvv₀, ↓reduceIte]
      rw [sum_eq_single v₀ (fun w hw hne ↦ by
        obtain ⟨hwv, _⟩ := mem_erase.mp hw; simp [Function.update_of_ne hwv, hagree w hne])
        (fun h ↦ by simp [Ne.symm hvv₀] at h)]
      simp [Function.update_of_ne (Ne.symm hvv₀), hv₀]
  · by_cases hab : a = b <;> simp [hab]

private lemma sum_split_neighbor_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V) (g : V → ℝ) {A₀ A₁ A₂ : ℝ} (hA : A₂ ≤ A₁) (h0 : g v₀ ≤ A₀)
    (h1 : ∀ v ∈ G.neighborFinset v₀, g v ≤ A₁)
    (h2 : ∀ v, v ≠ v₀ → v ∉ G.neighborFinset v₀ → g v ≤ A₂) :
    ∑ v : V, g v ≤ A₀ + ((Fintype.card V : ℝ) - 1) * A₂ + (G.maxDegree : ℝ) * (A₁ - A₂) := by
  classical
  have hsub : insert v₀ (G.neighborFinset v₀) ⊆ (univ : Finset V) := subset_univ _
  have hsplit := (sum_sdiff hsub (f := g)).symm
  rw [sum_insert (G.notMem_neighborFinset_self v₀)] at hsplit
  have hcard : (insert v₀ (G.neighborFinset v₀)).card = 1 + G.degree v₀ := by
    rw [card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
      SimpleGraph.card_neighborFinset_eq_degree]; omega
  have hle : 1 + G.degree v₀ ≤ Fintype.card V := hcard ▸ (card_le_card hsub).trans_eq card_univ
  have hsum1 : ∑ v ∈ G.neighborFinset v₀, g v ≤ (G.degree v₀ : ℝ) * A₁ := (sum_le_sum h1).trans_eq
    (by rw [sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul])
  have hsum2 : ∑ v ∈ univ \ insert v₀ (G.neighborFinset v₀), g v ≤
      ((Fintype.card V : ℝ) - 1 - (G.degree v₀ : ℝ)) * A₂ := calc
    _ ≤ ∑ _ ∈ univ \ insert v₀ (G.neighborFinset v₀), A₂ := sum_le_sum fun v hv ↦ by
          simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hv; exact h2 v hv.1 hv.2
    _ = ((Fintype.card V : ℝ) - 1 - (G.degree v₀ : ℝ)) * A₂ := by
          rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hsub, card_univ, hcard,
            Nat.cast_sub hle]; push_cast; ring
  have hdeg : (G.degree v₀ : ℝ) * (A₁ - A₂) ≤ (G.maxDegree : ℝ) * (A₁ - A₂) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.degree_le_maxDegree v₀)) (sub_nonneg.mpr hA)
  linarith

/-! ### 1. Random walk on the hypercube (Subsection 5.2, Equations 68–70) -/

/-- Random mapping step for the hypercube lazy walk: updates coordinate `r.1` of `x` to `r.2`. -/
def hypercubeStep (n : ℕ) (x : Fin n → Bool) (r : Fin n × Bool) : Fin n → Bool :=
  Function.update x r.1 r.2
lemma hypercubeStep_def (n : ℕ) : hypercubeStep n = fun x r ↦ Function.update x r.1 r.2 := by rfl
@[simp, grind =] lemma hypercubeStep_apply (n : ℕ) (x : Fin n → Bool) (r : Fin n × Bool) :
    hypercubeStep n x r = Function.update x r.1 r.2 := by rfl

/-- Uniform probability distribution `1 / (2n)` on `Fin n × Bool`. -/
noncomputable def hypercubeRandProb (n : ℕ) : Fin n × Bool → ℝ := fun _ ↦ 1 / (2 * (n : ℝ))
lemma hypercubeRandProb_def (n : ℕ) : hypercubeRandProb n = fun _ ↦ 1 / (2 * (n : ℝ)) := by rfl
@[simp, grind =] lemma hypercubeRandProb_apply (n : ℕ) (r : Fin n × Bool) :
    hypercubeRandProb n r = 1 / (2 * (n : ℝ)) := by rfl

/-- Uniform probability distribution `(2 ^ n)⁻¹` on `Fin n → Bool`. -/
noncomputable def hypercubeUniformDist (n : ℕ) : (Fin n → Bool) → ℝ := fun _ ↦ (2 ^ n : ℝ)⁻¹
lemma hypercubeUniformDist_def (n : ℕ) : hypercubeUniformDist n = fun _ ↦ (2 ^ n : ℝ)⁻¹ := by rfl
@[simp, grind =] lemma hypercubeUniformDist_apply (n : ℕ) (x : Fin n → Bool) :
    hypercubeUniformDist n x = (2 ^ n : ℝ)⁻¹ := by rfl
lemma isPositiveProbDist_hypercubeUniformDist (n : ℕ) :
    IsPositiveProbDist (hypercubeUniformDist n) :=
  ⟨⟨fun _ ↦ by rw [hypercubeUniformDist_apply]; positivity, by simp [nsmul_eq_mul]⟩,
    fun _ ↦ by rw [hypercubeUniformDist_apply]; positivity⟩

/-- Transition matrix of the lazy random walk on `Fin n → Bool`. -/
noncomputable def hypercubeWalkMatrix (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  Matrix.of fun x' x ↦ if x' = x then (1 / 2 : ℝ)
    else if (SimpleGraph.hypercubeGraph n).Adj x' x then 1 / (2 * (n : ℝ)) else 0
lemma hypercubeWalkMatrix_def (n : ℕ) :
    hypercubeWalkMatrix n = Matrix.of fun x' x ↦ if x' = x then (1 / 2 : ℝ)
      else if (SimpleGraph.hypercubeGraph n).Adj x' x then 1 / (2 * (n : ℝ)) else 0 := by rfl
@[simp, grind =] lemma hypercubeWalkMatrix_apply (n : ℕ) (x' x : Fin n → Bool) :
    hypercubeWalkMatrix n x' x = if x' = x then (1 / 2 : ℝ)
      else if (SimpleGraph.hypercubeGraph n).Adj x' x then 1 / (2 * (n : ℝ)) else 0 := by rfl

/-- Kraus operators $T_{i,b}$ of the quantized hypercube grand coupling (Equations 68–69). -/
noncomputable def hypercubeKraus (n : ℕ) : Fin n × Bool → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  grandKraus (hypercubeStep n) (hypercubeRandProb n) (hypercubeUniformDist n)
lemma hypercubeKraus_def (n : ℕ) : hypercubeKraus n =
    grandKraus (hypercubeStep n) (hypercubeRandProb n) (hypercubeUniformDist n) := by rfl
@[simp, grind =] lemma hypercubeKraus_apply (n : ℕ) (r : Fin n × Bool) (x y : Fin n → Bool) :
    hypercubeKraus n r x y =
      if Function.update x r.1 r.2 = y then (√(1 / (2 * (n : ℝ))) : ℂ) else 0 := by
  simp only [hypercubeKraus_def, grandKraus_apply, hypercubeStep_apply, hypercubeRandProb_apply,
    hypercubeUniformDist_apply]
  have hne : (√((2 ^ n : ℝ)⁻¹) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  split_ifs <;> [rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]; rfl]

/-- Each hypercube Kraus operator has at most one nonzero entry per row. -/
lemma card_filter_hypercubeKraus_row_le_one (n : ℕ) (r : Fin n × Bool) (x : Fin n → Bool) :
    (univ.filter fun y ↦ hypercubeKraus n r x y ≠ 0).card ≤ 1 :=
  (card_le_card (show univ.filter (fun y ↦ hypercubeKraus n r x y ≠ 0) ⊆
      {Function.update x r.1 r.2} from fun y hy ↦ by
    simp only [mem_filter, mem_univ, true_and, mem_singleton, hypercubeKraus_apply] at hy ⊢
    by_contra hne; exact hy (by simp [Ne.symm hne]))).trans_eq (card_singleton _)

/-- Each hypercube Kraus operator has at most two nonzero entries per column. -/
lemma card_filter_hypercubeKraus_col_le_two (n : ℕ) (r : Fin n × Bool) (y : Fin n → Bool) :
    (univ.filter fun x ↦ hypercubeKraus n r x y ≠ 0).card ≤ 2 := by
  refine (card_le_card (show univ.filter (fun x ↦ hypercubeKraus n r x y ≠ 0) ⊆
      ({Function.update y r.1 false, Function.update y r.1 true} : Finset _) from fun x hx ↦ ?_))
    |>.trans card_le_two
  simp only [mem_filter, mem_univ, true_and, hypercubeKraus_apply] at hx
  have hupd : Function.update x r.1 r.2 = y := by by_contra hne; exact hx (by simp [hne])
  have hx_eq : x = Function.update y r.1 (x r.1) := funext fun j ↦ by
    by_cases hji : j = r.1
    · subst hji; simp
    · simp [← hupd, hji]
  rw [hx_eq]; cases x r.1 <;> simp

section Hypercube
variable (n : ℕ) [NeZero n]

/-- For `n ≠ 0`, `hypercubeRandProb n` is a probability distribution on `Fin n × Bool`. -/
lemma isProbDist_hypercubeRandProb : IsProbDist (hypercubeRandProb n) := by
  refine isProbDist_iff.mpr ⟨fun _ ↦ by rw [hypercubeRandProb_apply]; positivity, ?_⟩
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [nsmul_eq_mul]; field_simp [hn]

/-- `(hypercubeStep n, hypercubeRandProb n)` is a random mapping rep. of `hypercubeWalkMatrix n`. -/
theorem isRandomMappingRep_hypercubeWalk :
    IsRandomMappingRep (hypercubeWalkMatrix n) (hypercubeStep n) (hypercubeRandProb n) := by
  refine ⟨isProbDist_hypercubeRandProb n, fun x' x ↦ ?_⟩
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [hypercubeWalkMatrix_apply]; split_ifs with heq hadj
  · subst heq; have hf : univ.filter (fun r : Fin n × Bool ↦ hypercubeStep n x' r = x') =
        univ.image (fun i : Fin n ↦ (i, x' i)) := by
      ext ⟨i, b⟩; simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq,
        hypercubeStep_apply]
      exact ⟨fun h ↦ ⟨i, rfl, by simpa using (congrFun h i).symm⟩,
        fun ⟨j, hj, hb⟩ ↦ by subst hj hb; exact Function.update_eq_self j x'⟩
    rw [hf, sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
    simp only [hypercubeRandProb_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn]
  · obtain ⟨i₀, hi₀, huniq⟩ := SimpleGraph.hypercubeGraph_adj_iff_existsUnique.mp hadj.symm
    have hf : univ.filter (fun r : Fin n × Bool ↦ hypercubeStep n x r = x') = {(i₀, x' i₀)} := by
      ext ⟨i, b⟩; simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq,
        hypercubeStep_apply]
      refine ⟨fun h ↦ ?_, fun ⟨hi, hb⟩ ↦ ?_⟩
      · have hi : i = i₀ := by_contra fun hne ↦
          hi₀ (by simpa [Function.update_of_ne (Ne.symm hne)] using congrFun h i₀)
        exact ⟨hi, by simpa [hi] using congrFun h i₀⟩
      · rw [hi, hb]; ext j; by_cases hji : j = i₀
        · simp [hji]
        · simp only [Function.update_of_ne hji]; by_contra hne; exact hji (huniq j hne)
    rw [hf, sum_singleton, hypercubeRandProb_apply]
  · refine sum_eq_zero fun ⟨i, b⟩ hr ↦ ?_
    simp only [mem_filter, mem_univ, true_and, hypercubeStep_apply] at hr
    have hb : b ≠ x i := fun h ↦ heq (by rw [← hr, h, Function.update_eq_self])
    exact absurd (hr ▸ SimpleGraph.adj_hypercubeGraph_update x i hb).symm hadj

/-- `hypercubeUniformDist n` is stationary for `hypercubeWalkMatrix n`. -/
theorem isColStationary_hypercubeWalk_uniform :
    IsColStationary (hypercubeWalkMatrix n) (hypercubeUniformDist n) := by
  have hst := isColStationary_uniform_of_symm (isRandomMappingRep_hypercubeWalk n).isColStochastic
    (fun a b ↦ by simp only [hypercubeWalkMatrix_apply, eq_comm, SimpleGraph.adj_comm])
  convert hst using 2; simp [hypercubeUniformDist_apply]

/-- The quantized grand coupling of the hypercube lazy walk is a quantum channel
(`Matrix.IsCPTP`). -/
theorem isCPTP_quantizedCoupling_hypercube :
    Matrix.IsCPTP (quantizedCoupling (grandCoupling (hypercubeStep n) (hypercubeRandProb n))
      (hypercubeUniformDist n)) :=
  isCPTP_quantizedCoupling_grandCoupling (isRandomMappingRep_hypercubeWalk n)
    (isColStationary_hypercubeWalk_uniform n) (isPositiveProbDist_hypercubeUniformDist n)

/-- Exact expected Hamming distance contraction after $m$ steps of the hypercube grand coupling:
$\mathbb{E}[d_H(X_m, Y_m)] = (1 - 1/n)^m d_H(x, y)$. -/
theorem expectedHammingDist_hypercube_pow (x y : Fin n → Bool) (m : ℕ) :
    ∑ p' : (Fin n → Bool) × (Fin n → Bool),
        ((grandCoupling (hypercubeStep n) (hypercubeRandProb n)) ^ m) p' (x, y) *
          (hammingDist p'.1 p'.2 : ℝ) = (1 - 1 / (n : ℝ)) ^ m * (hammingDist x y : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hstep (u v : Fin n → Bool) : ∑ r : Fin n × Bool, hypercubeRandProb n r *
      (hammingDist (hypercubeStep n u r) (hypercubeStep n v r) : ℝ) =
      (1 - 1 / (n : ℝ)) * (hammingDist u v : ℝ) := by
    let S := univ.filter fun j : Fin n ↦ u j ≠ v j
    have hdist (i : Fin n) (b : Bool) : (hammingDist (hypercubeStep n u (i, b))
        (hypercubeStep n v (i, b)) : ℝ) = (S.card : ℝ) - if i ∈ S then 1 else 0 := by
      rw [hypercubeStep_apply, hypercubeStep_apply, hammingDist, show (univ.filter fun j ↦
          Function.update u i b j ≠ Function.update v i b j) = S.erase i from by
        ext j; by_cases h : j = i <;> simp [S, h]]
      by_cases hi : i ∈ S
      · rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i, hi⟩), Nat.cast_one]; simp [hi]
      · rw [erase_eq_of_notMem hi]; simp [hi]
    rw [Fintype.sum_prod_type]; simp_rw [hypercubeRandProb_apply, hdist, Fintype.sum_bool]
    have hbool (i : Fin n) : 1 / (2 * (n : ℝ)) * ((S.card : ℝ) - if i ∈ S then 1 else 0) +
        1 / (2 * (n : ℝ)) * ((S.card : ℝ) - if i ∈ S then 1 else 0) =
        (1 / (n : ℝ)) * ((S.card : ℝ) - if i ∈ S then 1 else 0) := by ring
    simp_rw [hbool, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, sum_boole, show (univ.filter fun i : Fin n ↦ i ∈ S) = S by ext; simp]
    change _ = (1 - 1 / (n : ℝ)) * (S.card : ℝ); field_simp [hn]
  induction m generalizing x y with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', pow_succ' _ k, mul_assoc]; simp_rw [Matrix.mul_apply, sum_mul]; rw [sum_comm]
    have hinner (q : (Fin n → Bool) × (Fin n → Bool)) :
        ∑ p', grandCoupling (hypercubeStep n) (hypercubeRandProb n) p' q *
          (grandCoupling (hypercubeStep n) (hypercubeRandProb n) ^ k) q (x, y) *
          (hammingDist p'.1 p'.2 : ℝ) = (1 - 1 / (n : ℝ)) *
          ((grandCoupling (hypercubeStep n) (hypercubeRandProb n) ^ k) q (x, y) *
          (hammingDist q.1 q.2 : ℝ)) := by
      rw [show ∑ p', grandCoupling (hypercubeStep n) (hypercubeRandProb n) p' q *
          (grandCoupling (hypercubeStep n) (hypercubeRandProb n) ^ k) q (x, y) *
          (hammingDist p'.1 p'.2 : ℝ) =
          (grandCoupling (hypercubeStep n) (hypercubeRandProb n) ^ k) q (x, y) *
          ∑ p', grandCoupling (hypercubeStep n) (hypercubeRandProb n) p' q *
          (hammingDist p'.1 p'.2 : ℝ) from by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]
      rw [sum_grandCoupling_mul, hstep q.1 q.2]; ring
    simp_rw [hinner, ← mul_sum, ih]

/-- Coupon-collector coalescence tail bound on the hypercube (Equation 70):
for $m \ge n \log n + c n$, $\Pr_{x,y}(\tau_{\mathrm{coal}} > m) \le e^{-c}$. -/
theorem coalescenceTail_hypercube_le_exp {c : ℝ} {m : ℕ}
    (hm : (n : ℝ) * Real.log n + c * n ≤ m) (x y : Fin n → Bool) :
    coalescenceTail (grandCoupling (hypercubeStep n) (hypercubeRandProb n)) x y m ≤
      Real.exp (-c) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hrate : 0 ≤ 1 - (1 : ℝ) / (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin]
    exact sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n))
      (by positivity))
  have htail : coalescenceTail (grandCoupling (hypercubeStep n) (hypercubeRandProb n)) x y m ≤
      (n : ℝ) * Real.exp (-(m : ℝ) / n) := by
    simpa [Fintype.card_fin] using coalescenceTail_extStep_le (hypercubeStep n) (hypercubeStep n)
      id Function.injective_id (fun _ _ ↦ rfl) (fun r ↦ (isProbDist_hypercubeRandProb n).nonneg r)
      hrate (fun u v huv ↦ by
        rw [Fintype.card_fin, ← sum_grandCoupling_mul (hypercubeStep n) (hypercubeRandProb n)
          (fun p ↦ (hammingDist p.1 p.2 : ℝ)) u v]
        simpa only [pow_one, huv, Nat.cast_one, mul_one] using
          (expectedHammingDist_hypercube_pow n u v 1).le) x y m
  have hdiv : Real.log n + c ≤ (m : ℝ) / n := by rw [le_div_iff₀ hn]; linarith
  refine htail.trans ?_; conv_lhs => arg 1; rw [← Real.exp_log hn]
  rw [← Real.exp_add, neg_div]; exact Real.exp_le_exp.mpr (by linarith)

end Hypercube

/-! ### 2. Random colorings (Subsection 5.3, Equation 72) -/

/-- A coloring `x : V → Fin q` is proper on `G` if adjacent vertices receive distinct colors. -/
def IsProperColoring {V : Type*} (G : SimpleGraph V) {q : ℕ} (x : V → Fin q) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → x u ≠ x v
lemma isProperColoring_def {V : Type*} (G : SimpleGraph V) {q : ℕ} (x : V → Fin q) :
    IsProperColoring G x = (∀ ⦃u v⦄, G.Adj u v → x u ≠ x v) := by rfl
@[simp, grind =] lemma isProperColoring_iff {V : Type*} (G : SimpleGraph V) {q : ℕ}
    (x : V → Fin q) : IsProperColoring G x ↔ ∀ ⦃u v⦄, G.Adj u v → x u ≠ x v := by exact Iff.rfl
/-- `IsProperColoring G x` holds iff `x` is a valid `G.Coloring (Fin q)`. -/
lemma isProperColoring_iff_coloring {V : Type*} (G : SimpleGraph V) {q : ℕ} (x : V → Fin q) :
    IsProperColoring G x ↔ Nonempty {C : G.Coloring (Fin q) // (C : V → Fin q) = x} :=
  ⟨fun h ↦ ⟨⟨SimpleGraph.Coloring.mk x (fun {_ _} hadj ↦ h hadj), rfl⟩⟩,
    fun ⟨⟨C, hC⟩⟩ _ _ hadj ↦ hC ▸ C.valid hadj⟩
instance instDecidablePredIsProperColoring {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) : DecidablePred (IsProperColoring G (q := q)) := fun x ↦
  decidable_of_iff (∀ u v, G.Adj u v → x u ≠ x v) (isProperColoring_iff G x).symm

/-- Equivalence between `{x : V → Fin q // IsProperColoring G x}` and `G.Coloring (Fin q)`. -/
def isProperColoringEquivColoring {V : Type*} (G : SimpleGraph V) (q : ℕ) :
    {x : V → Fin q // IsProperColoring G x} ≃ G.Coloring (Fin q) where
  toFun x := SimpleGraph.Coloring.mk x.1 fun h ↦ (isProperColoring_iff G x.1).mp x.2 h
  invFun C := ⟨C, (isProperColoring_iff G C).mpr fun _ _ h ↦ C.valid h⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := by ext; rfl
lemma isProperColoringEquivColoring_def {V : Type*} (G : SimpleGraph V) (q : ℕ) :
    isProperColoringEquivColoring G q =
      { toFun := fun x ↦ SimpleGraph.Coloring.mk x.1 fun h ↦ (isProperColoring_iff G x.1).mp x.2 h
        invFun := fun C ↦ ⟨C, (isProperColoring_iff G C).mpr fun _ _ h ↦ C.valid h⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ by ext; rfl } := by rfl
@[simp, grind =] lemma isProperColoringEquivColoring_apply {V : Type*} (G : SimpleGraph V) (q : ℕ)
    (x : {x : V → Fin q // IsProperColoring G x}) :
    (isProperColoringEquivColoring G q x : V → Fin q) = x.1 := by rfl
@[simp, grind =] lemma isProperColoringEquivColoring_symm_apply {V : Type*} (G : SimpleGraph V)
    (q : ℕ) (C : G.Coloring (Fin q)) :
    ((isProperColoringEquivColoring G q).symm C).1 = C := by rfl

/-- Color `k : Fin q` is allowable at `v` in `x` if no neighbor of `v` has color `k`. -/
def IsAllowableColor {V : Type*} (G : SimpleGraph V) {q : ℕ} (x : V → Fin q) (v : V)
    (k : Fin q) : Prop := ∀ w, G.Adj v w → x w ≠ k
lemma isAllowableColor_def {V : Type*} (G : SimpleGraph V) {q : ℕ} (x : V → Fin q) (v : V)
    (k : Fin q) : IsAllowableColor G x v k = (∀ w, G.Adj v w → x w ≠ k) := by rfl
@[simp, grind =] lemma isAllowableColor_iff {V : Type*} (G : SimpleGraph V) {q : ℕ}
    (x : V → Fin q) (v : V) (k : Fin q) :
    IsAllowableColor G x v k ↔ ∀ w, G.Adj v w → x w ≠ k := by exact Iff.rfl
instance instDecidableIsAllowableColor {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (x : V → Fin q) (v : V) (k : Fin q) :
    Decidable (IsAllowableColor G x v k) :=
  decidable_of_iff (∀ w, G.Adj v w → x w ≠ k) (isAllowableColor_iff G x v k).symm

/-- Greedy coloring on `Finset V`: if `G.maxDegree < q`, then `G` has a proper `q`-coloring. -/
theorem nonempty_properColoring_of_maxDegree_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (hq : G.maxDegree < q) :
    Nonempty {x : V → Fin q // IsProperColoring G x} := by
  classical
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  suffices h : ∀ S : Finset V, ∃ x : V → Fin q, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → x u ≠ x v by
    obtain ⟨x, hx⟩ := h univ
    exact ⟨⟨x, (isProperColoring_iff G x).mpr fun u v huv ↦ hx u (mem_univ u) v (mem_univ v) huv⟩⟩
  intro S; induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ ⟨0, hq0⟩, fun _ hu ↦ absurd hu (notMem_empty _)⟩
  | @insert v S _ ih =>
    obtain ⟨x, hx⟩ := ih
    have hused : ((G.neighborFinset v).image x).card < (univ : Finset (Fin q)).card := by
      rw [card_univ, Fintype.card_fin]
      exact (card_image_le.trans (by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact G.degree_le_maxDegree v)).trans_lt hq
    obtain ⟨k, hk⟩ := exists_mem_notMem_of_card_lt_card hused
    refine ⟨Function.update x v k, fun a ha b hb hab ↦ ?_⟩
    by_cases hav : a = v <;> by_cases hbv : b = v
    · rw [hav, hbv] at hab; exact absurd hab (G.loopless.irrefl v)
    · rw [hav, Function.update_self, Function.update_of_ne hbv]
      exact fun h ↦ hk.2 (h ▸ mem_image_of_mem x ((G.mem_neighborFinset v b).mpr (hav ▸ hab)))
    · rw [hbv, Function.update_self, Function.update_of_ne hav]
      exact fun h ↦ hk.2
        (h.symm ▸ mem_image_of_mem x ((G.mem_neighborFinset v a).mpr (hbv ▸ hab.symm)))
    · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
      exact hx a (mem_of_mem_insert_of_ne ha hav) b (mem_of_mem_insert_of_ne hb hbv) hab

private lemma isProperColoring_update_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {q : ℕ} {x : V → Fin q} (hx : IsProperColoring G x) (v : V) (k : Fin q) :
    IsProperColoring G (Function.update x v k) ↔ IsAllowableColor G x v k := by
  simp only [isProperColoring_iff, isAllowableColor_iff]
  refine ⟨fun h w hvw ↦ by simpa [hvw.ne.symm] using (h hvw).symm, fun h u w huw ↦ ?_⟩
  by_cases huv : u = v <;> by_cases hwv : w = v
  · rw [huv, hwv] at huw; exact absurd huw (G.loopless.irrefl v)
  · rw [huv, Function.update_self, Function.update_of_ne hwv]; exact (h w (huv ▸ huw)).symm
  · rw [hwv, Function.update_self, Function.update_of_ne huv]; exact h u (hwv ▸ huw.symm)
  · rw [Function.update_of_ne huv, Function.update_of_ne hwv]; exact hx huw

/-- Uniform proposal probability `1 / (|V| * q)` on `V × Fin q`. -/
noncomputable def coloringRandProb {V : Type*} [Fintype V] {q : ℕ} : V × Fin q → ℝ :=
  fun _ ↦ 1 / ((Fintype.card V : ℝ) * (q : ℝ))
lemma coloringRandProb_def {V : Type*} [Fintype V] (q : ℕ) :
    (coloringRandProb : V × Fin q → ℝ) = fun _ ↦ 1 / ((Fintype.card V : ℝ) * (q : ℝ)) := by rfl
@[simp, grind =] lemma coloringRandProb_apply {V : Type*} [Fintype V] {q : ℕ} (r : V × Fin q) :
    coloringRandProb r = 1 / ((Fintype.card V : ℝ) * (q : ℝ)) := by rfl
lemma isProbDist_coloringRandProb {V : Type*} [Fintype V] [Nonempty V] {q : ℕ} (hq : 0 < q) :
    IsProbDist (coloringRandProb : V × Fin q → ℝ) := by
  refine isProbDist_iff.mpr ⟨fun _ ↦ by rw [coloringRandProb_apply]; positivity, ?_⟩
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp [nsmul_eq_mul]; field_simp [hV, hq']

/-- Metropolis coloring contraction rate $c_{\mathrm{met}}(\Delta, q) = 1 - 3\Delta/q$. -/
noncomputable def metropolisColoringRate (Δ q : ℕ) : ℝ := 1 - 3 * (Δ : ℝ) / (q : ℝ)
lemma metropolisColoringRate_def (Δ q : ℕ) :
    metropolisColoringRate Δ q = 1 - 3 * (Δ : ℝ) / (q : ℝ) := by rfl

section Colorings
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Metropolis single-site update on `V → Fin q`: replaces `x r.1` by `r.2` when allowable. -/
def coloringExtStep {q : ℕ} (x : V → Fin q) (r : V × Fin q) : V → Fin q :=
  if IsAllowableColor G x r.1 r.2 then Function.update x r.1 r.2 else x
lemma coloringExtStep_def {q : ℕ} : coloringExtStep G (q := q) = fun x r ↦
    if IsAllowableColor G x r.1 r.2 then Function.update x r.1 r.2 else x := by rfl
@[simp, grind =] lemma coloringExtStep_apply {q : ℕ} (x : V → Fin q) (r : V × Fin q) :
    coloringExtStep G x r =
      if IsAllowableColor G x r.1 r.2 then Function.update x r.1 r.2 else x := by rfl

/-- Metropolis single-site update restricted to proper `q`-colorings of `G`. -/
def coloringStep {q : ℕ} (x : {x : V → Fin q // IsProperColoring G x}) (r : V × Fin q) :
    {x : V → Fin q // IsProperColoring G x} :=
  ⟨coloringExtStep G x.1 r, by
    rw [coloringExtStep_apply]; split_ifs with h
    · exact (isProperColoring_update_iff x.2 r.1 r.2).mpr h
    · exact x.2⟩
lemma coloringStep_def {q : ℕ} :
    (fun (x : {x : V → Fin q // IsProperColoring G x}) r ↦ (coloringStep G x r).1) =
      fun x r ↦ coloringExtStep G x.1 r := by rfl
@[simp, grind =] lemma coloringStep_apply_val {q : ℕ}
    (x : {x : V → Fin q // IsProperColoring G x}) (r : V × Fin q) :
    (coloringStep G x r).1 = coloringExtStep G x.1 r := by rfl

/-- Full-space Kraus operators $T_{(v,k)}$ on `V → Fin q` (L1212–1216). -/
noncomputable def coloringFullSpaceKraus (q : ℕ) :
    V × Fin q → Matrix (V → Fin q) (V → Fin q) ℂ :=
  grandKraus (fun x r ↦ if IsProperColoring G x then coloringExtStep G x r else x)
    coloringRandProb (fun _ ↦ (Fintype.card (V → Fin q) : ℝ)⁻¹)
lemma coloringFullSpaceKraus_def (q : ℕ) : coloringFullSpaceKraus G q =
    grandKraus (fun x r ↦ if IsProperColoring G x then coloringExtStep G x r else x)
      coloringRandProb (fun _ ↦ (Fintype.card (V → Fin q) : ℝ)⁻¹) := by rfl
@[simp, grind =] lemma coloringFullSpaceKraus_apply {q : ℕ} (r : V × Fin q) (x y : V → Fin q) :
    coloringFullSpaceKraus G q r x y =
      if IsProperColoring G x then
        if IsAllowableColor G x r.1 r.2 then
          if Function.update x r.1 r.2 = y then
            (√(1 / ((Fintype.card V : ℝ) * (q : ℝ))) : ℂ) else 0
        else if x = y then (√(1 / ((Fintype.card V : ℝ) * (q : ℝ))) : ℂ) else 0
      else if x = y then (√(1 / ((Fintype.card V : ℝ) * (q : ℝ))) : ℂ) else 0 := by
  rw [coloringFullSpaceKraus_def, grandKraus_apply, coloringRandProb_apply]
  have hpos : (0 : ℝ) < (Fintype.card (V → Fin q) : ℝ)⁻¹ := by
    have : 0 < Fintype.card (V → Fin q) := by
      rw [Fintype.card_fun, Fintype.card_fin]; exact pow_pos r.2.pos _
    positivity
  have hne : (√((Fintype.card (V → Fin q) : ℝ)⁻¹) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
  by_cases hp : IsProperColoring G x <;> by_cases ha : IsAllowableColor G x r.1 r.2 <;>
    simp only [hp, ha, coloringExtStep_apply, ↓reduceIte] <;> split_ifs <;>
    first | rfl | (rw [mul_assoc, mul_inv_cancel₀ hne, mul_one])

/-- Transition matrix of the Metropolis coloring chain on proper `q`-colorings of `G`. -/
noncomputable def coloringWalkMatrix (q : ℕ) :
    Matrix {x : V → Fin q // IsProperColoring G x} {x : V → Fin q // IsProperColoring G x} ℝ :=
  Matrix.of fun x' x ↦
    ∑ r ∈ univ.filter (fun r : V × Fin q ↦ coloringStep G x r = x'), coloringRandProb r
lemma coloringWalkMatrix_def (q : ℕ) : coloringWalkMatrix G q = Matrix.of fun x' x ↦
    ∑ r ∈ univ.filter (fun r : V × Fin q ↦ coloringStep G x r = x'), coloringRandProb r := by rfl
@[simp, grind =] lemma coloringWalkMatrix_apply (q : ℕ)
    (x' x : {x : V → Fin q // IsProperColoring G x}) : coloringWalkMatrix G q x' x =
      ∑ r ∈ univ.filter (fun r : V × Fin q ↦ coloringStep G x r = x'), coloringRandProb r := by rfl

/-- Uniform distribution on proper `q`-colorings of `G`. -/
noncomputable def coloringUniformDist (q : ℕ) : {x : V → Fin q // IsProperColoring G x} → ℝ :=
  fun _ ↦ (Fintype.card {x : V → Fin q // IsProperColoring G x} : ℝ)⁻¹
lemma coloringUniformDist_def (q : ℕ) : coloringUniformDist G q =
    fun _ ↦ (Fintype.card {x : V → Fin q // IsProperColoring G x} : ℝ)⁻¹ := by rfl
@[simp, grind =] lemma coloringUniformDist_apply (q : ℕ)
    (x : {x : V → Fin q // IsProperColoring G x}) :
    coloringUniformDist G q x =
      (Fintype.card {x : V → Fin q // IsProperColoring G x} : ℝ)⁻¹ := by rfl
lemma isPositiveProbDist_coloringUniformDist {q : ℕ} (hq : G.maxDegree < q) :
    IsPositiveProbDist (coloringUniformDist G q) := by
  have hne := nonempty_properColoring_of_maxDegree_lt G hq
  refine ⟨⟨fun _ ↦ by rw [coloringUniformDist_apply]; positivity, ?_⟩,
    fun _ ↦ by rw [coloringUniformDist_apply]; positivity⟩
  simp only [coloringUniformDist_apply, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ hne))

/-- `(coloringStep G, coloringRandProb)` is a random mapping rep. of `coloringWalkMatrix`. -/
theorem isRandomMappingRep_coloringWalk {q : ℕ} [Nonempty V] (hq : 0 < q) :
    IsRandomMappingRep (coloringWalkMatrix G q) (coloringStep G) coloringRandProb :=
  ⟨isProbDist_coloringRandProb hq, fun _ _ ↦ rfl⟩

private lemma coloringStep_ne_iff {q : ℕ} {x x' : {x : V → Fin q // IsProperColoring G x}}
    (hne : x' ≠ x) (v : V) (k : Fin q) :
    coloringStep G x (v, k) = x' → k = x'.1 v ∧ coloringStep G x' (v, x.1 v) = x := by
  intro hr; rw [Subtype.ext_iff, coloringStep_apply_val, coloringExtStep_apply] at hr
  split_ifs at hr with ha
  · have hkv : k = x'.1 v := by simpa using congrFun hr v
    have hagree : ∀ w ≠ v, x'.1 w = x.1 w := fun w hw ↦ by simpa [hw] using (congrFun hr w).symm
    have ha' : IsAllowableColor G x'.1 v (x.1 v) := fun w hvw ↦ by
      rw [hagree w hvw.ne.symm]; exact x.2 hvw.symm
    refine ⟨hkv, Subtype.ext ?_⟩
    rw [coloringStep_apply_val, coloringExtStep_apply, ite_eq_left_iff.mpr fun h ↦ absurd ha' h]
    ext w; by_cases hw : w = v <;> simp [hw, hagree w]
  · exact absurd (Subtype.ext hr.symm) hne

/-- Symmetry of the Metropolis coloring transition matrix `coloringWalkMatrix`. -/
lemma coloringWalkMatrix_symm (q : ℕ) (x' x : {x : V → Fin q // IsProperColoring G x}) :
    coloringWalkMatrix G q x' x = coloringWalkMatrix G q x x' := by
  rcases eq_or_ne x' x with rfl | hne
  · rfl
  · simp only [coloringWalkMatrix_apply, coloringRandProb_apply, sum_const, nsmul_eq_mul]; congr 1
    refine congrArg Nat.cast (Finset.card_bij (fun r _ ↦ (r.1, x.1 r.1)) ?_ ?_ ?_)
    · rintro ⟨v, k⟩ hr; simp only [mem_filter, mem_univ, true_and] at hr ⊢
      exact (coloringStep_ne_iff G hne v k hr).2
    · rintro ⟨v₁, k₁⟩ h₁ ⟨v₂, k₂⟩ h₂ hpair
      have hv : v₁ = v₂ := (Prod.mk.inj hpair).1; subst hv
      simp only [mem_filter, mem_univ, true_and] at h₁ h₂
      exact Prod.ext rfl ((coloringStep_ne_iff G hne v₁ k₁ h₁).1.trans
        (coloringStep_ne_iff G hne v₁ k₂ h₂).1.symm)
    · rintro ⟨v, k⟩ hr; simp only [mem_filter, mem_univ, true_and] at hr
      obtain ⟨rfl, hx⟩ := coloringStep_ne_iff G hne.symm v k hr
      exact ⟨(v, x'.1 v), mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩

/-- The uniform distribution on proper `q`-colorings is stationary for `coloringWalkMatrix`. -/
theorem isColStationary_coloring_uniform {q : ℕ} [Nonempty V] (hq : 0 < q) :
    IsColStationary (coloringWalkMatrix G q) (coloringUniformDist G q) :=
  isColStationary_uniform_of_symm (isRandomMappingRep_coloringWalk G hq).isColStochastic
    (coloringWalkMatrix_symm G q)

/-- When `G.maxDegree < q` and `V` is nonempty, the quantized Metropolis coloring coupling is a
quantum channel (`Matrix.IsCPTP`). -/
theorem isCPTP_quantizedCoupling_coloring {q : ℕ} [Nonempty V] (hq : G.maxDegree < q) :
    Matrix.IsCPTP (quantizedCoupling (grandCoupling (coloringStep G) coloringRandProb)
      (coloringUniformDist G q)) :=
  isCPTP_quantizedCoupling_grandCoupling
    (isRandomMappingRep_coloringWalk G (lt_of_le_of_lt (Nat.zero_le _) hq))
    (isColStationary_coloring_uniform G (lt_of_le_of_lt (Nat.zero_le _) hq))
    (isPositiveProbDist_coloringUniformDist G hq)

/-- One-step path coupling contraction on adjacent configurations `x, y : V → Fin q` with
`hammingDist x y = 1`. -/
theorem oneStep_expectedHamming_coloringExtStep {q : ℕ} (hq : 3 * G.maxDegree < q)
    {x y : V → Fin q} (hxy : hammingDist x y = 1) :
    ∑ r : V × Fin q, coloringRandProb r *
        (hammingDist (coloringExtStep G x r) (coloringExtStep G y r) : ℝ) ≤
      1 - metropolisColoringRate G.maxDegree q / (Fintype.card V : ℝ) := by
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  obtain ⟨v₀, hv₀_ne, hagree⟩ := exists_unique_diff_of_hammingDist_eq_one hxy
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v₀⟩)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq0
  let upd (z : V → Fin q) (v : V) (k : Fin q) : Fin q :=
    if IsAllowableColor G z v k then k else z v
  have hstep (z v k) : coloringExtStep G z (v, k) = Function.update z v (upd z v k) := by
    rw [coloringExtStep_apply]; split_ifs with h
    · dsimp only [upd]; rw [ite_eq_left_iff.mpr fun nh ↦ absurd h nh]
    · dsimp only [upd]; rw [ite_eq_right_iff.mpr fun yh ↦ absurd yh h, Function.update_eq_self]
  have hdist (v k) : (hammingDist (coloringExtStep G x (v, k)) (coloringExtStep G y (v, k)) : ℝ) =
      (if v = v₀ then 0 else 1) + (if upd x v k = upd y v k then 0 else 1) := by
    rw [hstep, hstep, hammingDist_update_pair hv₀_ne hagree v]; push_cast; rfl
  have h1_of (v : V) (hv : v ≠ v₀) (k : Fin q)
      (hk : v ∈ G.neighborFinset v₀ → k ≠ x v₀ ∧ k ≠ y v₀) :
      (hammingDist (coloringExtStep G x (v, k)) (coloringExtStep G y (v, k)) : ℝ) = 1 := by
    have hall : IsAllowableColor G x v k ↔ IsAllowableColor G y v k :=
      forall_congr' fun w ↦ imp_congr_right fun hvw ↦ by
        by_cases hw : w = v₀
        · have hm : v ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ v).mpr (hw ▸ hvw.symm)
          rw [hw]; simp [ne_comm.mp (hk hm).1, ne_comm.mp (hk hm).2]
        · rw [hagree w hw]
    have hu : upd x v k = upd y v k := by
      dsimp only [upd]; by_cases ha : IsAllowableColor G x v k
      · simp only [ha, hall.mp ha, ↓reduceIte]
      · simp only [ha, mt hall.mpr ha, ↓reduceIte, hagree v hv]
    rw [hdist, ite_eq_right_iff.mpr (fun h ↦ absurd h hv),
      ite_eq_left_iff.mpr (fun h ↦ absurd hu h), add_zero]
  have hv₀_sum : ∑ k : Fin q, (hammingDist (coloringExtStep G x (v₀, k))
      (coloringExtStep G y (v₀, k)) : ℝ) ≤ (G.maxDegree : ℝ) := by
    have hall (k) : IsAllowableColor G x v₀ k ↔ IsAllowableColor G y v₀ k :=
      forall_congr' fun w ↦ imp_congr_right fun hvw ↦ by rw [hagree w hvw.ne.symm]
    calc ∑ k : Fin q, _ ≤ ∑ k : Fin q, if k ∈ (G.neighborFinset v₀).image x then (1 : ℝ) else 0 :=
          sum_le_sum fun k _ ↦ by
            rw [hdist, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
            by_cases hk : k ∈ (G.neighborFinset v₀).image x
            · simp only [hk, ↓reduceIte]; split_ifs <;> norm_num
            · have ha : IsAllowableColor G x v₀ k := fun w hvw hxw ↦ hk
                (mem_image.mpr ⟨w, (G.mem_neighborFinset v₀ w).mpr hvw, hxw⟩)
              have hu : upd x v₀ k = upd y v₀ k := by
                dsimp only [upd]
                rw [ite_eq_left_iff.mpr (by tauto),
                  ite_eq_left_iff.mpr fun h ↦ absurd ((hall k).mp ha) h]
              simp [hk, hu]
      _ ≤ (((G.neighborFinset v₀).image x).card : ℝ) := by
          rw [sum_boole]; exact_mod_cast card_le_card (fun a ha ↦ (mem_filter.mp ha).2)
      _ ≤ (G.maxDegree : ℝ) := by exact_mod_cast Finset.card_image_le.trans (by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact G.degree_le_maxDegree v₀)
  have hadj_sum : ∀ v ∈ G.neighborFinset v₀, ∑ k : Fin q, (hammingDist (coloringExtStep G x (v, k))
      (coloringExtStep G y (v, k)) : ℝ) ≤ (q : ℝ) + 2 := fun v hv ↦ by
    have hv_ne : v ≠ v₀ := ((G.mem_neighborFinset v₀ v).mp hv).ne.symm
    calc ∑ k : Fin q, _ ≤ ∑ k : Fin q,
          (1 + (if k = x v₀ then (1 : ℝ) else 0) + (if k = y v₀ then (1 : ℝ) else 0)) :=
          sum_le_sum fun k _ ↦ by
            by_cases hkx : k = x v₀ <;> by_cases hky : k = y v₀
            · exact absurd (hkx.symm.trans hky) hv₀_ne
            · rw [hdist, ite_eq_right_iff.mpr (fun h ↦ absurd h hv_ne)]; simp only [hkx, ↓reduceIte]
              split_ifs <;> norm_num
            · rw [hdist, ite_eq_right_iff.mpr (fun h ↦ absurd h hv_ne)]; simp only [hky, ↓reduceIte]
              split_ifs <;> norm_num
            · rw [h1_of v hv_ne k (fun _ ↦ ⟨hkx, hky⟩)]; simp [hkx, hky]
      _ = (q : ℝ) + 2 := by
          simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            sum_ite_eq', mem_univ, ↓reduceIte]; ring
  have hnonadj_sum : ∀ v : V, v ≠ v₀ → v ∉ G.neighborFinset v₀ → ∑ k : Fin q,
      (hammingDist (coloringExtStep G x (v, k)) (coloringExtStep G y (v, k)) : ℝ) ≤ (q : ℝ) :=
    fun v hv hna ↦ by simp_rw [fun k ↦ h1_of v hv k (fun h ↦ absurd h hna)]; simp
  rw [Fintype.sum_prod_type]; simp_rw [coloringRandProb_apply, ← mul_sum]
  have htot := sum_split_neighbor_le G v₀ (fun v ↦ ∑ k : Fin q, (hammingDist
    (coloringExtStep G x (v, k)) (coloringExtStep G y (v, k)) : ℝ))
    (by linarith : (q : ℝ) ≤ (q : ℝ) + 2) hv₀_sum hadj_sum hnonadj_sum
  refine (mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq ?_
  rw [metropolisColoringRate_def]; field_simp [hV_pos.ne', hq_pos.ne']; ring

/-- Exponential coalescence tail bound for the Metropolis coloring grand coupling (Equation 72):
whenever $q > 3 \Delta$,
$\Pr_{x,y}(X_m^x \ne X_m^y) \le n \exp(-m\,c_{\mathrm{met}}(\Delta, q)/n)$. -/
theorem coalescenceTail_coloring_le {q : ℕ} [Nonempty V] (hq : 3 * G.maxDegree < q)
    (x y : {x : V → Fin q // IsProperColoring G x}) (m : ℕ) :
    coalescenceTail (grandCoupling (coloringStep G) coloringRandProb) x y m ≤
      (Fintype.card V : ℝ) * Real.exp (-(m : ℝ) * metropolisColoringRate G.maxDegree q /
        (Fintype.card V : ℝ)) := by
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  have hrate : 0 ≤ 1 - metropolisColoringRate G.maxDegree q / (Fintype.card V : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr Fintype.card_pos), metropolisColoringRate_def]
    exact (sub_le_self _ (by positivity)).trans (by exact_mod_cast Fintype.card_pos (α := V))
  exact coalescenceTail_extStep_le (coloringStep G) (coloringExtStep G) Subtype.val
    Subtype.coe_injective (fun _ _ ↦ rfl) (fun r ↦ (isProbDist_coloringRandProb hq0).nonneg r)
    hrate (fun _ _ h ↦ oneStep_expectedHamming_coloringExtStep G hq h) x y m

end Colorings

/-! ### 3. Hardcore model with fugacity (Subsection 5.4, Equations 75–76) -/

/-- A Boolean configuration `x : V → Bool` is hardcore on `G` if no two neighbors are `true`. -/
def IsHardcoreConfig {V : Type*} (G : SimpleGraph V) (x : V → Bool) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → ¬ (x u = true ∧ x v = true)
lemma isHardcoreConfig_def {V : Type*} (G : SimpleGraph V) (x : V → Bool) :
    IsHardcoreConfig G x = (∀ ⦃u v⦄, G.Adj u v → ¬ (x u = true ∧ x v = true)) := by rfl
@[simp, grind =] lemma isHardcoreConfig_iff {V : Type*} (G : SimpleGraph V) (x : V → Bool) :
    IsHardcoreConfig G x ↔ ∀ ⦃u v⦄, G.Adj u v → ¬ (x u = true ∧ x v = true) := by exact Iff.rfl
instance instDecidablePredIsHardcoreConfig {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidablePred (IsHardcoreConfig G) := fun x ↦
  decidable_of_iff (∀ u v, G.Adj u v → ¬ (x u = true ∧ x v = true)) (isHardcoreConfig_iff G x).symm

/-- Number of occupied vertices $\sum_{v \in V} x(v)$ of `x : V → Bool`. -/
def occupiedCount {V : Type*} [Fintype V] (x : V → Bool) : ℕ := ∑ v : V, if x v then 1 else 0
lemma occupiedCount_def {V : Type*} [Fintype V] (x : V → Bool) :
    occupiedCount x = ∑ v : V, if x v then 1 else 0 := by rfl
lemma occupiedCount_eq_card_filter {V : Type*} [Fintype V] (x : V → Bool) :
    occupiedCount x = (univ.filter fun v ↦ x v = true).card := by
  rw [occupiedCount_def, Finset.card_filter]

/-- Partition function $Z(\lambda)$ of the hardcore model (`SimpleGraph.hardCorePartition`). -/
noncomputable def hardcorePartition {V : Type*} [Fintype V] (G : SimpleGraph V) (l : ℝ) : ℝ :=
  (G.hardCorePartition l.toNNReal : ℝ)
lemma hardcorePartition_def {V : Type*} [Fintype V] (G : SimpleGraph V) (l : ℝ) :
    hardcorePartition G l = (G.hardCorePartition l.toNNReal : ℝ) := by rfl

/-- Glauber proposal distribution on `V × Bool` choosing `v ∈ V` uniformly and coin `λ/(1+λ)`. -/
noncomputable def hardcoreRandProb {V : Type*} [Fintype V] (l : ℝ) (r : V × Bool) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * (if r.2 then l / (1 + l) else 1 / (1 + l))
lemma hardcoreRandProb_def {V : Type*} [Fintype V] (l : ℝ) :
    (hardcoreRandProb l : V × Bool → ℝ) = fun r ↦
      (1 / (Fintype.card V : ℝ)) * (if r.2 then l / (1 + l) else 1 / (1 + l)) := by rfl
@[simp, grind =] lemma hardcoreRandProb_apply {V : Type*} [Fintype V] (l : ℝ) (r : V × Bool) :
    hardcoreRandProb l r = (1 / (Fintype.card V : ℝ)) *
      (if r.2 then l / (1 + l) else 1 / (1 + l)) := by rfl
lemma isProbDist_hardcoreRandProb {V : Type*} [Fintype V] [Nonempty V] {l : ℝ} (hl : 0 ≤ l) :
    IsProbDist (hardcoreRandProb l : V × Bool → ℝ) := by
  refine isProbDist_iff.mpr ⟨fun r ↦ by rw [hardcoreRandProb_apply]; split_ifs <;> positivity, ?_⟩
  rw [Fintype.sum_prod_type]
  have h1l : 1 + l ≠ 0 := by linarith
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [hardcoreRandProb_apply, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    sum_const, card_univ, nsmul_eq_mul]; field_simp [h1l, hV]; ring

/-- Hardcore Glauber contraction rate $c_H(\lambda) = [1 + \lambda(1 - \Delta)] / (1 + \lambda)$. -/
noncomputable def hardcoreRate (Δ : ℕ) (l : ℝ) : ℝ := (1 + l * (1 - (Δ : ℝ))) / (1 + l)
lemma hardcoreRate_def (Δ : ℕ) (l : ℝ) :
    hardcoreRate Δ l = (1 + l * (1 - (Δ : ℝ))) / (1 + l) := by rfl

section HardcoreDist
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Canonical equivalence between hardcore configurations and independent vertex subsets. -/
def hardcoreConfigEquivIndepSet :
    {x : V → Bool // IsHardcoreConfig G x} ≃ {s : Finset V // G.IsIndepSet (s : Set V)} where
  toFun x := ⟨univ.filter fun v ↦ x.1 v = true, fun u hu v hv _ hadj ↦ by
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hu hv; exact x.2 hadj ⟨hu, hv⟩⟩
  invFun s := ⟨fun v ↦ decide (v ∈ s.1), (isHardcoreConfig_iff G _).mpr fun u v hadj ⟨hu, hv⟩ ↦
    s.2 (by simpa using hu) (by simpa using hv) hadj.ne hadj⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ by simp)
  right_inv _ := Subtype.ext (Finset.ext fun _ ↦ by simp)
lemma hardcoreConfigEquivIndepSet_def : hardcoreConfigEquivIndepSet G =
    { toFun := fun x ↦ ⟨univ.filter fun v ↦ x.1 v = true, fun u hu v hv _ hadj ↦ by
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hu hv; exact x.2 hadj ⟨hu, hv⟩⟩
      invFun := fun s ↦ ⟨fun v ↦ decide (v ∈ s.1), (isHardcoreConfig_iff G _).mpr
        fun u v hadj ⟨hu, hv⟩ ↦ s.2 (by simpa using hu) (by simpa using hv) hadj.ne hadj⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      right_inv := fun _ ↦ Subtype.ext (Finset.ext fun _ ↦ by simp) } := by rfl
@[simp, grind =] lemma hardcoreConfigEquivIndepSet_apply_val
    (x : {x : V → Bool // IsHardcoreConfig G x}) :
    (hardcoreConfigEquivIndepSet G x).1 = univ.filter (fun v ↦ x.1 v = true) := by rfl
@[simp, grind =] lemma hardcoreConfigEquivIndepSet_symm_apply_val
    (s : {s : Finset V // G.IsIndepSet (s : Set V)}) :
    ((hardcoreConfigEquivIndepSet G).symm s).1 = fun v ↦ decide (v ∈ s.1) := by rfl

/-- Hardcore distribution $\pi(x) = \lambda^{\sum_v x(v)} / Z(\lambda)$ (`hardCorePMF`). -/
noncomputable def hardcoreDist {l : ℝ} (hl : 0 ≤ l)
    (x : {x : V → Bool // IsHardcoreConfig G x}) : ℝ :=
  (G.hardCorePMF (⟨l, hl⟩ : ℝ≥0) (hardcoreConfigEquivIndepSet G x)).toReal
lemma hardcoreDist_def {l : ℝ} (hl : 0 ≤ l) : hardcoreDist G hl =
    fun x ↦ (G.hardCorePMF (⟨l, hl⟩ : ℝ≥0) (hardcoreConfigEquivIndepSet G x)).toReal := by rfl
@[simp, grind =] lemma hardcoreDist_apply {l : ℝ} (hl : 0 ≤ l)
    (x : {x : V → Bool // IsHardcoreConfig G x}) :
    hardcoreDist G hl x = l ^ occupiedCount x.1 / hardcorePartition G l := by
  let a : ℝ≥0 := ⟨l, hl⟩
  have hpart : (G.hardCorePartition a : ℝ) = hardcorePartition G l := by
    rw [hardcorePartition_def]; congr 2; exact (Subtype.ext (Real.coe_toNNReal l hl)).symm
  rw [hardcoreDist_def]; change (G.hardCorePMF a (hardcoreConfigEquivIndepSet G x)).toReal = _
  rw [SimpleGraph.hardCorePMF_apply, ENNReal.div_eq_inv_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.coe_toReal, ENNReal.toReal_pow, ENNReal.coe_toReal,
    hardcoreConfigEquivIndepSet_apply_val, ← occupiedCount_eq_card_filter, inv_mul_eq_div, hpart]
  rfl

/-- Partition-function cancellation formula (Equation 76): for `0 < l`,
$\pi(x) / \pi(y) = \lambda^{\sum_v x(v) - \sum_v y(v)}$. -/
theorem hardcoreRatio_eq {l : ℝ} (hl : 0 < l) (x y : {x : V → Bool // IsHardcoreConfig G x}) :
    hardcoreDist G hl.le x / hardcoreDist G hl.le y =
      l ^ ((occupiedCount x.1 : ℤ) - (occupiedCount y.1 : ℤ)) := by
  have hz : hardcorePartition G l ≠ 0 := by
    rw [hardcorePartition_def]
    exact (lt_of_lt_of_le zero_lt_one (by exact_mod_cast G.one_le_hardCorePartition _)).ne'
  rw [hardcoreDist_apply, hardcoreDist_apply, div_div_div_cancel_right₀ hz,
    zpow_sub₀ hl.ne', zpow_natCast, zpow_natCast]

end HardcoreDist

section HardcoreChain
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For `0 ≤ l`, `hardcorePartition G l` equals the sum of fugacity weights over configurations. -/
lemma hardcorePartition_eq_sum {l : ℝ} (hl : 0 ≤ l) : hardcorePartition G l =
    ∑ x : {x : V → Bool // IsHardcoreConfig G x}, l ^ occupiedCount x.1 := by
  classical
  rw [hardcorePartition_def, SimpleGraph.hardCorePartition_def]
  push_cast; simp only [Real.coe_toNNReal l hl]
  have heq := Fintype.sum_equiv (hardcoreConfigEquivIndepSet G)
    (fun x ↦ l ^ occupiedCount x.1) (fun s ↦ l ^ s.1.card)
    (fun x ↦ by rw [hardcoreConfigEquivIndepSet_apply_val, ← occupiedCount_eq_card_filter])
  exact (heq.trans (by congr!)).symm

/-- For `0 ≤ l`, `hardcoreDist G hl` is a probability distribution. -/
lemma isProbDist_hardcoreDist {l : ℝ} (hl : 0 ≤ l) : IsProbDist (hardcoreDist G hl) := by
  let a : ℝ≥0 := ⟨l, hl⟩
  refine isProbDist_iff.mpr ⟨fun _ ↦ by rw [hardcoreDist_def]; exact ENNReal.toReal_nonneg, ?_⟩
  rw [hardcoreDist_def, Equiv.sum_comp (hardcoreConfigEquivIndepSet G)
    (fun s ↦ (G.hardCorePMF a s).toReal)]
  have hsum : ∑ s, G.hardCorePMF a s = 1 := by simpa [tsum_fintype] using (G.hardCorePMF a).tsum_coe
  rw [← ENNReal.toReal_sum (fun s _ ↦ (G.hardCorePMF a).apply_ne_top s), hsum, ENNReal.toReal_one]

/-- For positive fugacity `0 < l`, `hardcoreDist G hl.le` is strictly positive everywhere. -/
lemma isPositiveProbDist_hardcoreDist {l : ℝ} (hl : 0 < l) :
    IsPositiveProbDist (hardcoreDist G hl.le) := by
  let a : ℝ≥0 := ⟨l, hl.le⟩
  refine ⟨isProbDist_hardcoreDist G hl.le, fun x ↦ ?_⟩
  have hpos : 0 < G.hardCorePMF a (hardcoreConfigEquivIndepSet G x) :=
    (G.hardCorePMF_pos_iff a _).mpr (Or.inl (Subtype.mk_lt_mk.mpr hl))
  rw [hardcoreDist_def]; exact ENNReal.toReal_pos hpos.ne' ((G.hardCorePMF a).apply_ne_top _)

/-- Glauber single-site hardcore update extended to all `x : V → Bool`. -/
def hardcoreExtStep (x : V → Bool) (r : V × Bool) : V → Bool :=
  Function.update x r.1 (r.2 && decide (∀ w, G.Adj r.1 w → x w = false))
lemma hardcoreExtStep_def : hardcoreExtStep G = fun x r ↦
    Function.update x r.1 (r.2 && decide (∀ w, G.Adj r.1 w → x w = false)) := by rfl
@[simp, grind =] lemma hardcoreExtStep_apply (x : V → Bool) (r : V × Bool) :
    hardcoreExtStep G x r =
      Function.update x r.1 (r.2 && decide (∀ w, G.Adj r.1 w → x w = false)) := by rfl

/-- Glauber single-site hardcore update restricted to hardcore configurations on `G`. -/
def hardcoreStep (x : {x : V → Bool // IsHardcoreConfig G x}) (r : V × Bool) :
    {x : V → Bool // IsHardcoreConfig G x} :=
  ⟨hardcoreExtStep G x.1 r, (isHardcoreConfig_iff G _).mpr fun u v huv ⟨hu, hv⟩ ↦ by
    rw [hardcoreExtStep_apply] at hu hv; by_cases hur : u = r.1 <;> by_cases hvr : v = r.1
    · rw [hur, hvr] at huv; exact absurd huv (G.loopless.irrefl r.1)
    · simp only [hur, Function.update_self, Bool.and_eq_true, decide_eq_true_eq] at hu
      simp only [Function.update_of_ne hvr] at hv; exact absurd (hu.2 v (hur ▸ huv)) (by simp [hv])
    · simp only [Function.update_of_ne hur] at hu
      simp only [hvr, Function.update_self, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact absurd (hv.2 u (hvr ▸ huv.symm)) (by simp [hu])
    · simp only [Function.update_of_ne hur, Function.update_of_ne hvr] at hu hv
      exact x.2 huv ⟨hu, hv⟩⟩
lemma hardcoreStep_def : (fun (x : {x : V → Bool // IsHardcoreConfig G x}) r ↦
    (hardcoreStep G x r).1) = fun x r ↦ hardcoreExtStep G x.1 r := by rfl
@[simp, grind =] lemma hardcoreStep_apply_val (x : {x : V → Bool // IsHardcoreConfig G x})
    (r : V × Bool) : (hardcoreStep G x r).1 = hardcoreExtStep G x.1 r := by rfl

/-- Transition matrix of the Glauber hardcore Markov chain on `G` with fugacity `l`. -/
noncomputable def hardcoreWalkMatrix (l : ℝ) :
    Matrix {x : V → Bool // IsHardcoreConfig G x} {x : V → Bool // IsHardcoreConfig G x} ℝ :=
  Matrix.of fun x' x ↦
    ∑ r ∈ univ.filter (fun r : V × Bool ↦ hardcoreStep G x r = x'), hardcoreRandProb l r
lemma hardcoreWalkMatrix_def (l : ℝ) : hardcoreWalkMatrix G l = Matrix.of fun x' x ↦
    ∑ r ∈ univ.filter (fun r : V × Bool ↦ hardcoreStep G x r = x'), hardcoreRandProb l r := by rfl
@[simp, grind =] lemma hardcoreWalkMatrix_apply (l : ℝ)
    (x' x : {x : V → Bool // IsHardcoreConfig G x}) : hardcoreWalkMatrix G l x' x =
      ∑ r ∈ univ.filter (fun r : V × Bool ↦ hardcoreStep G x r = x'), hardcoreRandProb l r := by rfl

/-- `(hardcoreStep G, hardcoreRandProb l)` is a random mapping rep. of `hardcoreWalkMatrix`. -/
theorem isRandomMappingRep_hardcoreWalk {l : ℝ} [Nonempty V] (hl : 0 ≤ l) :
    IsRandomMappingRep (hardcoreWalkMatrix G l) (hardcoreStep G) (hardcoreRandProb l) :=
  ⟨isProbDist_hardcoreRandProb hl, fun _ _ ↦ rfl⟩

/-- `hardcoreDist G hl` is stationary for `hardcoreWalkMatrix G l`
(`hardCorePMF_single_site_balance`). -/
theorem isColStationary_hardcoreDist {l : ℝ} [Nonempty V] (hl : 0 ≤ l) :
    IsColStationary (hardcoreWalkMatrix G l) (hardcoreDist G hl) := by
  let a : ℝ≥0 := ⟨l, hl⟩; ext x'
  simp only [mulVec, dotProduct, hardcoreWalkMatrix_apply, sum_filter, sum_mul]
  have hswap : (∑ x, ∑ r : V × Bool, (if hardcoreStep G x r = x' then hardcoreRandProb l r else 0) *
      hardcoreDist G hl x) = ∑ v : V, (1 / (Fintype.card V : ℝ)) *
        ∑ b : Bool, (if b then l / (1 + l) else 1 / (1 + l)) *
          ∑ x ∈ univ.filter (fun x ↦ hardcoreStep G x (v, b) = x'), hardcoreDist G hl x := by
    rw [sum_comm, Fintype.sum_prod_type]; refine sum_congr rfl fun v _ ↦ ?_; rw [mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_; rw [sum_filter]; simp_rw [hardcoreRandProb_apply, mul_sum]
    exact sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  rw [hswap]; have h1l : 1 + l ≠ 0 := by linarith
  have hsite (v : V) : ∑ b : Bool, (if b then l / (1 + l) else 1 / (1 + l)) *
      ∑ x ∈ univ.filter (fun x ↦ hardcoreStep G x (v, b) = x'), hardcoreDist G hl x =
      hardcoreDist G hl x' := by
    by_cases hv : ∀ w, G.Adj v w → x'.1 w = false
    · let x₀ := hardcoreStep G x' (v, false); let x₁ := hardcoreStep G x' (v, true)
      have hx0 : ∀ w, x₀.1 w = Function.update x'.1 v false w := fun w ↦ by simp [x₀]
      have hx1 : ∀ w, x₁.1 w = Function.update x'.1 v true w := fun w ↦ by
        simp [x₁, decide_eq_true hv]
      have hx01 : x₀ ≠ x₁ := fun h ↦ by
        have := congrArg (fun z : {x : V → Bool // IsHardcoreConfig G x} ↦ z.1 v) h
        simp [hx0, hx1] at this
      have hbalR : hardcoreDist G hl x₁ = l * hardcoreDist G hl x₀ := by
        classical
        have hs := G.hardCorePMF_single_site_balance a (hardcoreConfigEquivIndepSet G x₁)
          (hardcoreConfigEquivIndepSet G x₀) v
          (by ext w; by_cases hw : w = v <;> simp [hx0, hx1, hw])
        simp only [show v ∉ (hardcoreConfigEquivIndepSet G x₀).1 by simp [hx0],
          show v ∈ (hardcoreConfigEquivIndepSet G x₁).1 by simp [hx1], ↓reduceIte] at hs
        have h := congrArg ENNReal.toReal hs
        rw [mul_one, ENNReal.toReal_mul, ENNReal.coe_toReal] at h
        change (G.hardCorePMF a (hardcoreConfigEquivIndepSet G x₁)).toReal =
          (G.hardCorePMF a (hardcoreConfigEquivIndepSet G x₀)).toReal * l at h
        simpa only [hardcoreDist_def, mul_comm] using h
      have hfilter (b : Bool) : univ.filter (fun x ↦ hardcoreStep G x (v, b) = x') =
          if b = x'.1 v then {x₀, x₁} else ∅ := by
        ext x; simp only [mem_filter, mem_univ, true_and]; refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
        · rw [Subtype.ext_iff, hardcoreStep_apply_val, hardcoreExtStep_apply] at hx
          have hxv : ∀ w, G.Adj v w → x.1 w = false := fun w hvw ↦ by
            simpa [hvw.ne.symm] using (congrFun hx w).trans (hv w hvw)
          rw [decide_eq_true hxv, Bool.and_true] at hx
          have hbx : b = x'.1 v := by simpa using congrFun hx v
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hbx h]; simp only [mem_insert, mem_singleton]
          cases hxv_val : x.1 v
          · left; exact Subtype.ext (funext fun w ↦ by
              by_cases hw : w = v
              · simp [hw, hx0, hxv_val]
              · simpa [hx0, hw] using congrFun hx w)
          · right; exact Subtype.ext (funext fun w ↦ by
              by_cases hw : w = v
              · simp [hw, hx1, hxv_val]
              · simpa [hx1, hw] using congrFun hx w)
        · split_ifs at h with hbx
          · subst hbx; have hag : ∀ w, w ≠ v → x.1 w = x'.1 w := by
              simp only [mem_insert, mem_singleton] at h
              rcases h with rfl | rfl <;> intro w hw <;> simp [hx0, hx1, hw]
            rw [Subtype.ext_iff, hardcoreStep_apply_val, hardcoreExtStep_apply,
              decide_eq_true (fun w hvw ↦ (hag w hvw.ne.symm).trans (hv w hvw)), Bool.and_true]
            ext w; by_cases hw : w = v <;> simp [hw, hag w]
          · simp at h
      simp_rw [hfilter, Fintype.sum_bool]; cases hxv_eq : x'.1 v
      · have hx'0 : x' = x₀ := Subtype.ext (funext fun w ↦ by
          by_cases hw : w = v <;> simp [hx0, hw, hxv_eq])
        simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, sum_empty,
          mul_zero, sum_pair hx01, hbalR, hx'0, zero_add]; field_simp [h1l]
      · have hx'1 : x' = x₁ := Subtype.ext (funext fun w ↦ by
          by_cases hw : w = v <;> simp [hx1, hw, hxv_eq])
        simp only [Bool.false_eq_true, ↓reduceIte, sum_empty, mul_zero, sum_pair hx01,
          hbalR, hx'1, add_zero]; field_simp [h1l]
    · push Not at hv; obtain ⟨w₀, hvw₀, hw₀⟩ := hv
      have hw₀_true : x'.1 w₀ = true := Bool.eq_true_of_not_eq_false hw₀
      have hx'v : x'.1 v = false := by
        by_contra h; exact x'.2 hvw₀ ⟨Bool.eq_true_of_not_eq_false h, hw₀_true⟩
      have hfilter (b : Bool) : univ.filter (fun x ↦ hardcoreStep G x (v, b) = x') = {x'} := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]; refine ⟨fun hx ↦ ?_, ?_⟩
        · rw [Subtype.ext_iff, hardcoreStep_apply_val, hardcoreExtStep_apply] at hx
          have hxw₀ : x.1 w₀ = true := by simpa [hvw₀.ne.symm, hw₀_true] using congrFun hx w₀
          have hxv : x.1 v = false := by
            by_contra h; exact x.2 hvw₀ ⟨Bool.eq_true_of_not_eq_false h, hxw₀⟩
          ext w; by_cases hw : w = v <;> [rw [hw, hxv, hx'v]; simpa [hw] using congrFun hx w]
        · rintro rfl; rw [Subtype.ext_iff, hardcoreStep_apply_val, hardcoreExtStep_apply,
            decide_eq_false (fun h ↦ hw₀ (h w₀ hvw₀)), Bool.and_false]
          ext w; by_cases hw : w = v <;> simp [hw, hx'v]
      simp_rw [hfilter, sum_singleton, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]; field_simp [h1l]; ring
  simp_rw [hsite]; have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [sum_const, card_univ, nsmul_eq_mul]; field_simp [hV]

/-- For `0 < l` and `[Nonempty V]`, the quantized Glauber hardcore coupling is a quantum channel
(`Matrix.IsCPTP`). -/
theorem isCPTP_quantizedCoupling_hardcore {l : ℝ} [Nonempty V] (hl : 0 < l) :
    Matrix.IsCPTP (quantizedCoupling (grandCoupling (hardcoreStep G) (hardcoreRandProb l))
      (hardcoreDist G hl.le)) :=
  isCPTP_quantizedCoupling_grandCoupling (isRandomMappingRep_hardcoreWalk G hl.le)
    (isColStationary_hardcoreDist G hl.le) (isPositiveProbDist_hardcoreDist G hl)

/-- Single-flip path coupling contraction for `hardcoreExtStep` on `x, y : V → Bool` with
`hammingDist x y = 1`. -/
theorem oneStep_expectedHamming_hardcoreExtStep {l : ℝ} (hl : 0 ≤ l) {x y : V → Bool}
    (hxy : hammingDist x y = 1) :
    ∑ r : V × Bool, hardcoreRandProb l r *
        (hammingDist (hardcoreExtStep G x r) (hardcoreExtStep G y r) : ℝ) ≤
      1 - hardcoreRate G.maxDegree l / (Fintype.card V : ℝ) := by
  obtain ⟨v₀, hv₀_ne, hagree⟩ := exists_unique_diff_of_hammingDist_eq_one hxy
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v₀⟩)
  have h1l : 0 < 1 + l := by linarith
  let upd (z : V → Bool) (v : V) (b : Bool) : Bool := b && decide (∀ w, G.Adj v w → z w = false)
  have hdist (v b) : (hammingDist (hardcoreExtStep G x (v, b)) (hardcoreExtStep G y (v, b)) : ℝ) =
      (if v = v₀ then 0 else 1) + (if upd x v b = upd y v b then 0 else 1) := by
    rw [hardcoreExtStep_apply, hardcoreExtStep_apply, hammingDist_update_pair hv₀_ne hagree v]
    push_cast; rfl
  have hupd_eq (v : V) (hnadj : ¬ G.Adj v₀ v) (b : Bool) : upd x v b = upd y v b := by
    have hcond : (∀ w, G.Adj v w → x w = false) ↔ (∀ w, G.Adj v w → y w = false) :=
      forall_congr' fun w ↦ imp_congr_right fun hvw ↦ by
        rw [hagree w (fun h ↦ hnadj (h ▸ hvw.symm))]
    dsimp only [upd]; rw [decide_eq_decide.mpr hcond]
  have hv₀_sum : ∑ b : Bool, (if b then l / (1 + l) else 1 / (1 + l)) *
      (hammingDist (hardcoreExtStep G x (v₀, b)) (hardcoreExtStep G y (v₀, b)) : ℝ) ≤ 0 :=
    (sum_eq_zero fun b _ ↦ by
      rw [hdist, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (hupd_eq v₀ (G.loopless.irrefl v₀) b) h)]; ring).le
  have hadj_sum : ∀ v ∈ G.neighborFinset v₀, ∑ b : Bool, (if b then l / (1 + l) else 1 / (1 + l)) *
      (hammingDist (hardcoreExtStep G x (v, b)) (hardcoreExtStep G y (v, b)) : ℝ) ≤
      1 + l / (1 + l) := fun v hv ↦ by
    have hv_ne : v ≠ v₀ := ((G.mem_neighborFinset v₀ v).mp hv).ne.symm
    have hF : (hammingDist (hardcoreExtStep G x (v, false))
        (hardcoreExtStep G y (v, false)) : ℝ) = 1 := by
      have hu : upd x v false = upd y v false := rfl
      rw [hdist, ite_eq_right_iff.mpr (fun h ↦ absurd h hv_ne),
        ite_eq_left_iff.mpr (fun h ↦ absurd hu h), add_zero]
    have hT : (hammingDist (hardcoreExtStep G x (v, true))
        (hardcoreExtStep G y (v, true)) : ℝ) ≤ 2 := by
      rw [hdist, ite_eq_right_iff.mpr (fun h ↦ absurd h hv_ne)]; split_ifs <;> norm_num
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, hF, mul_one]
    have := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ l / (1 + l))
    linarith [show l / (1 + l) * 2 + 1 / (1 + l) = 1 + l / (1 + l) by field_simp [h1l.ne']; ring]
  have hnonadj_sum : ∀ v : V, v ≠ v₀ → v ∉ G.neighborFinset v₀ →
      ∑ b : Bool, (if b then l / (1 + l) else 1 / (1 + l)) *
        (hammingDist (hardcoreExtStep G x (v, b)) (hardcoreExtStep G y (v, b)) : ℝ) ≤ 1 :=
    fun v hv_ne hv_nadj ↦ by
      have h1 (b : Bool) : (hammingDist (hardcoreExtStep G x (v, b))
          (hardcoreExtStep G y (v, b)) : ℝ) = 1 := by
        rw [hdist, ite_eq_right_iff.mpr (fun h ↦ absurd h hv_ne),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hupd_eq v (fun h ↦ hv_nadj
            ((G.mem_neighborFinset v₀ v).mpr h)) b) h), add_zero]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, h1, mul_one]
      field_simp [h1l.ne']; ring_nf; rfl
  rw [Fintype.sum_prod_type]; simp_rw [hardcoreRandProb_apply, mul_assoc, ← mul_sum]
  have htot := sum_split_neighbor_le G v₀ (fun v ↦ ∑ b : Bool,
    (if b then l / (1 + l) else 1 / (1 + l)) *
      (hammingDist (hardcoreExtStep G x (v, b)) (hardcoreExtStep G y (v, b)) : ℝ))
    (by linarith [show 0 ≤ l / (1 + l) by positivity]) hv₀_sum hadj_sum hnonadj_sum
  refine (mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq ?_
  rw [hardcoreRate_def]; field_simp [hV_pos.ne', h1l.ne']; ring

/-- Exponential coalescence tail bound for the Glauber hardcore grand coupling (Equation 75):
for $0 < \lambda$, $\Pr_{x,y}(X_m^x \ne X_m^y) \le n \exp(-m\,c_H(\lambda)/n)$. -/
theorem coalescenceTail_hardcore_le {l : ℝ} [Nonempty V] (hl : 0 < l)
    (x y : {x : V → Bool // IsHardcoreConfig G x}) (m : ℕ) :
    coalescenceTail (grandCoupling (hardcoreStep G) (hardcoreRandProb l)) x y m ≤
      (Fintype.card V : ℝ) * Real.exp (-(m : ℝ) * hardcoreRate G.maxDegree l /
        (Fintype.card V : ℝ)) := by
  have hrate : 0 ≤ 1 - hardcoreRate G.maxDegree l / (Fintype.card V : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
    refine le_trans ?_ (show (1 : ℝ) ≤ (Fintype.card V : ℝ) by
      exact_mod_cast Fintype.card_pos (α := V))
    rw [hardcoreRate_def, div_le_one (by linarith)]
    nlinarith [Nat.cast_nonneg (α := ℝ) G.maxDegree]
  exact coalescenceTail_extStep_le (hardcoreStep G) (hardcoreExtStep G) Subtype.val
    Subtype.coe_injective (fun _ _ ↦ rfl) (fun r ↦ (isProbDist_hardcoreRandProb hl.le).nonneg r)
    hrate (fun _ _ h ↦ oneStep_expectedHamming_hardcoreExtStep G hl.le h) x y m

end HardcoreChain

/-! ### 4. General implementation theorem (Subsection 5.5, Theorem 20) -/

section GeneralTheorem
variable {Ω R : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Whenever $f(x, r) \ne y$, the $(x, y)$-entry of `grandKraus f prob π r` is $0$. -/
lemma grandKraus_eq_zero_of_ne (f : Ω → R → Ω) (prob : R → ℝ) (π : Ω → ℝ) (r : R) (x y : Ω)
    (h : f x r ≠ y) : grandKraus f prob π r x y = 0 := by simp [grandKraus_apply, h]

/-- Ratio evaluation of `grandKraus` for strictly positive $\pi$:
$(T_r)_{x, y} = \sqrt{\Pr(r)}\sqrt{\pi_x / \pi_y}$ when $f(x, r) = y$, and $0$ otherwise. -/
theorem grandKraus_apply_eq_sqrt_ratio (f : Ω → R → Ω) (prob : R → ℝ) (π : Ω → ℝ) (r : R)
    (hπ : IsPositiveProbDist π) (x y : Ω) :
    grandKraus f prob π r x y =
      if f x r = y then (√(prob r) * √(π x / π y) : ℂ) else 0 := by
  rw [grandKraus_apply]; split_ifs
  · rw [Real.sqrt_div (hπ.nonneg x), div_eq_mul_inv]; push_cast; ring
  · rfl

/-- Row sparsity of grand coupling Kraus operators: at most one nonzero entry per row. -/
theorem card_filter_grandKraus_row_le_one (f : Ω → R → Ω) (prob : R → ℝ) (π : Ω → ℝ) (r : R)
    (x : Ω) : (univ.filter fun y ↦ grandKraus f prob π r x y ≠ 0).card ≤ 1 := by
  have hsub : univ.filter (fun y ↦ grandKraus f prob π r x y ≠ 0) ⊆ {f x r} := fun y hy ↦ by
    simp only [mem_filter, mem_univ, true_and, mem_singleton] at hy ⊢
    by_contra hne; exact hy (grandKraus_eq_zero_of_ne f prob π r x y (Ne.symm hne))
  exact (card_le_card hsub).trans_eq (card_singleton _)

/-- Column preimage support of `grandKraus`: nonzero entries in column $y$ satisfy $f(x, r) = y$. -/
theorem filter_grandKraus_col_subset (f : Ω → R → Ω) (prob : R → ℝ) (π : Ω → ℝ) (r : R) (y : Ω) :
    univ.filter (fun x ↦ grandKraus f prob π r x y ≠ 0) ⊆ univ.filter (fun x ↦ f x r = y) := by
  intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
  by_contra hne; exact hx (grandKraus_eq_zero_of_ne f prob π r x y hne)

/-- Contraction property of each grand coupling Kraus operator: $I - T_r^\dagger T_r \succeq 0$. -/
theorem posSemidef_one_sub_conjTranspose_mul_grandKraus [Fintype R] {P : Matrix Ω Ω ℝ}
    {f : Ω → R → Ω} {prob : R → ℝ} {π : Ω → ℝ} (hf : IsRandomMappingRep P f prob)
    (hπ : IsColStationary P π) (hπ_pos : IsPositiveProbDist π) (r : R) :
    (1 - (grandKraus f prob π r)ᴴ * grandKraus f prob π r).PosSemidef := by
  classical
  have hsplit := add_sum_erase univ (fun s ↦ (grandKraus f prob π s)ᴴ * grandKraus f prob π s)
    (mem_univ r)
  rw [sum_conjTranspose_mul_grandKraus hf hπ hπ_pos] at hsplit
  rw [show 1 - (grandKraus f prob π r)ᴴ * grandKraus f prob π r =
      ∑ s ∈ univ.erase r, (grandKraus f prob π s)ᴴ * grandKraus f prob π s from by
    rw [← hsplit, add_sub_cancel_left]]
  exact posSemidef_sum (univ.erase r) fun s _ ↦ posSemidef_conjTranspose_mul_self _

private lemma exists_isUnitaryBlockEncoding_of_posSemidef_one_sub {A : Matrix Ω Ω ℂ}
    (hA : (1 - Aᴴ * A).PosSemidef) : ∃ B C D : Matrix Ω Ω ℂ, IsUnitaryBlockEncoding A B C D := by
  let n := Fintype.card Ω; let e := Fintype.equivFin Ω; let A' := A.submatrix e.symm e.symm
  have hA'_psd : (1 - A'ᴴ * A').PosSemidef := by
    rw [show 1 - A'ᴴ * A' = (1 - Aᴴ * A).submatrix e.symm e.symm from by
      ext i j; simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, conjTranspose_apply,
        submatrix_apply, A', e.symm.injective.eq_iff]
      congr 1; exact Equiv.sum_comp e.symm (fun x ↦ star (A x (e.symm i)) * A x (e.symm j))]
    exact hA.submatrix e.symm
  obtain ⟨U', V', hUV⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A'
  let U : Matrix (Fin n) (Fin n) ℂ := U'; let V : Matrix (Fin n) (Fin n) ℂ := V'
  let s : Fin n → ℝ := fun i ↦ (Matrix.toEuclideanLin A').singularValues i
  let Ds : Matrix (Fin n) (Fin n) ℂ := diagonal fun i ↦ (s i : ℂ)
  have hUV' : A' = U * Ds * V := hUV
  have hU : Uᴴ * U = 1 := U'.2.1; have hV1 : Vᴴ * V = 1 := V'.2.1; have hV2 : V * Vᴴ = 1 := V'.2.2
  have hdiagH (g : Fin n → ℝ) : (diagonal fun i ↦ (g i : ℂ))ᴴ = diagonal fun i ↦ (g i : ℂ) := by
    rw [diagonal_conjTranspose]; congr 1; ext i; simp
  have hprod (X Y : Matrix (Fin n) (Fin n) ℂ) (hX : Xᴴ = X) :
      (U * X * V)ᴴ * (U * Y * V) = Vᴴ * (X * Y) * V := by
    simp only [conjTranspose_mul, Matrix.mul_assoc, hX]; rw [← Matrix.mul_assoc Uᴴ, hU,
      Matrix.one_mul, ← Matrix.mul_assoc X]
  have hs_le (i : Fin n) : s i ^ 2 ≤ 1 := by
    have hconj : V * (1 - A'ᴴ * A') * Vᴴ = diagonal fun j ↦ ((1 - s j ^ 2 : ℝ) : ℂ) := by
      rw [hUV', hprod Ds Ds (hdiagH s), Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV2,
        show V * (Vᴴ * (Ds * Ds) * V) * Vᴴ = Ds * Ds by
          simp only [Matrix.mul_assoc, hV2, Matrix.mul_one]
          rw [← Matrix.mul_assoc V Vᴴ, hV2, Matrix.one_mul],
        ← diagonal_one, diagonal_mul_diagonal]
      ext a b; by_cases hab : a = b <;> simp [hab, sq]
    have hpsd := hA'_psd.mul_mul_conjTranspose_same V; rw [hconj] at hpsd
    have hd := hpsd.diag_nonneg (i := i); simp only [diagonal_apply_eq, Complex.zero_le_real] at hd
    linarith
  let Dc : Matrix (Fin n) (Fin n) ℂ := diagonal fun i ↦ (√(1 - s i ^ 2) : ℂ)
  have hsum_sq : Ds * Ds + Dc * Dc = 1 := by
    rw [← diagonal_one, diagonal_mul_diagonal, diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simpa [Ds, Dc, sq] using congrArg ((↑) : ℝ → ℂ) (show s i ^ 2 +
        (√(1 - s i ^ 2)) ^ 2 = 1 by rw [Real.sq_sqrt (sub_nonneg.mpr (hs_le i))]; ring)
    · simp [hij]
  have hcomm : Ds * Dc = Dc * Ds := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext i; ring
  let B' := U * Dc * V; let C' := U * Dc * V; let D' := -(U * Ds * V)
  have hU_block : blockEncodingMatrix A' B' C' D' ∈ Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, blockEncodingMatrix_def,
      fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one]
    have h11 : A'ᴴ * A' + B'ᴴ * B' = 1 := by
      rw [hUV', hprod Ds Ds (hdiagH _), hprod Dc Dc (hdiagH _), ← Matrix.add_mul, ← Matrix.mul_add,
        hsum_sq, Matrix.mul_one, hV1]
    have h12 : A'ᴴ * C' + B'ᴴ * D' = 0 := by
      rw [hUV']; dsimp only [B', C', D']; rw [Matrix.mul_neg, hprod Ds Dc (hdiagH _),
        hprod Dc Ds (hdiagH _), ← sub_eq_add_neg, ← Matrix.sub_mul, ← Matrix.mul_sub, hcomm,
        sub_self, Matrix.mul_zero, Matrix.zero_mul]
    have h21 : C'ᴴ * A' + D'ᴴ * B' = 0 := by
      rw [hUV']; dsimp only [B', C', D']; rw [conjTranspose_neg, Matrix.neg_mul,
        hprod Dc Ds (hdiagH _), hprod Ds Dc (hdiagH _), ← sub_eq_add_neg, ← Matrix.sub_mul,
        ← Matrix.mul_sub, hcomm, sub_self, Matrix.mul_zero, Matrix.zero_mul]
    have h22 : C'ᴴ * C' + D'ᴴ * D' = 1 := by
      dsimp only [C', D']; rw [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        hprod Dc Dc (hdiagH _), hprod Ds Ds (hdiagH _), ← Matrix.add_mul, ← Matrix.mul_add,
        add_comm, hsum_sq, Matrix.mul_one, hV1]
    rw [h11, h12, h21, h22]
  refine ⟨B'.submatrix e e, C'.submatrix e e, D'.submatrix e e, ?_⟩
  rw [isUnitaryBlockEncoding_iff, show blockEncodingMatrix A (B'.submatrix e e) (C'.submatrix e e)
    (D'.submatrix e e) = (blockEncodingMatrix A' B' C' D').submatrix (Equiv.sumCongr e e)
      (Equiv.sumCongr e e) from by ext (x | x) (y | y) <;> simp [blockEncodingMatrix_def, A']]
  exact Matrix.submatrix_equiv_mem_unitary.mpr hU_block

/-- Every grand coupling Kraus family associated with a random mapping representation and positive
stationary distribution satisfies `IsKrausComplete`. -/
theorem isKrausComplete_grandKraus [Fintype R] {P : Matrix Ω Ω ℝ} {f : Ω → R → Ω}
    {prob : R → ℝ} {π : Ω → ℝ} (hf : IsRandomMappingRep P f prob) (hπ : IsColStationary P π)
    (hπ_pos : IsPositiveProbDist π) : IsKrausComplete (grandKraus f prob π) :=
  sum_conjTranspose_mul_grandKraus hf hπ hπ_pos

/-- **Theorem 20 (Explicit unitary block-encoding of grand coupling Kraus operators)**:
each Kraus operator $T_r = \mathrm{grandKraus}\,f\,\mathrm{prob}\,\pi\,r$ admits a unitary
block-encoding. -/
theorem exists_isUnitaryBlockEncoding_grandKraus [Fintype R] {P : Matrix Ω Ω ℝ} {f : Ω → R → Ω}
    {prob : R → ℝ} {π : Ω → ℝ} (hf : IsRandomMappingRep P f prob) (hπ : IsColStationary P π)
    (hπ_pos : IsPositiveProbDist π) (r : R) :
    ∃ B C D : Matrix Ω Ω ℂ, IsUnitaryBlockEncoding (grandKraus f prob π r) B C D :=
  exists_isUnitaryBlockEncoding_of_posSemidef_one_sub
    (posSemidef_one_sub_conjTranspose_mul_grandKraus hf hπ hπ_pos r)

/-- Bridge between `Matrix.krausChannel (grandKraus f prob π)` and `quantizedCoupling`. -/
theorem krausChannel_grandKraus_eq_quantizedCoupling [Fintype R] (f : Ω → R → Ω) {prob : R → ℝ}
    (hprob : ∀ r, 0 ≤ prob r) (π : Ω → ℝ) (ρ : Matrix Ω Ω ℂ) :
    Matrix.krausChannel (grandKraus f prob π) ρ =
      quantizedCoupling (grandCoupling f prob) π ρ := by
  rw [Matrix.krausChannel_apply, quantizedCoupling_grandCoupling_eq_sum_kraus f hprob π ρ]

/-- Direct simulation corollary combining Theorem 20 and Lemma 19 (`GrandCouplingModels`):
when `1 < Fintype.card R`, `quantizedCoupling (grandCoupling f prob) π` admits a unitary
block-encoding family whose $O(\sqrt{|R|})$ Grover iterates prepare `simPhi0` with ancilla
success probability $\ge 1 - 1/|R|$ and partial trace $\mathcal{T}(|\xi\rangle\langle\xi|)$. -/
theorem exists_groverIterate_pow_simulation_grandKraus [Fintype R] [DecidableEq R]
    {P : Matrix Ω Ω ℝ} {f : Ω → R → Ω} {prob : R → ℝ} {π : Ω → ℝ}
    (hf : IsRandomMappingRep P f prob) (hπ : IsColStationary P π)
    (hπ_pos : IsPositiveProbDist π) (hR : 1 < Fintype.card R) :
    ∃ B C D : R → Matrix Ω Ω ℂ,
      (∀ r, IsUnitaryBlockEncoding (grandKraus f prob π r) (B r) (C r) (D r)) ∧
      (∃ t : ℕ, (t : ℝ) ≤ (Real.pi / 4) * √(Fintype.card R : ℝ) ∧
        1 - 1 / (Fintype.card R : ℝ) ≤
          (Real.sin ((2 * t + 1 : ℕ) * Real.arcsin (1 / √(Fintype.card R : ℝ)))) ^ 2 ∧
        ∀ ξ : Ω → ℂ,
          (groverIterate (controlledBlockUnitary (grandKraus f prob π) B C D) ^ t) *ᵥ
              (controlledBlockUnitary (grandKraus f prob π) B C D *ᵥ simInitialState ξ) =
            (Real.sin ((2 * t + 1 : ℕ) * Real.arcsin (1 / √(Fintype.card R : ℝ))) : ℂ) •
                Sum.elim (simPhi0 (grandKraus f prob π) ξ) (0 : R × Ω → ℂ) +
              (Real.cos ((2 * t + 1 : ℕ) * Real.arcsin (1 / √(Fintype.card R : ℝ))) : ℂ) •
                Sum.elim (0 : R × Ω → ℂ) (simPhi1 B ξ)) ∧
      (∀ ξ : Ω → ℂ,
        Matrix.partialTraceLeft
            (Matrix.vecMulVec (simPhi0 (grandKraus f prob π) ξ)
              (star (simPhi0 (grandKraus f prob π) ξ))) =
          quantizedCoupling (grandCoupling f prob) π (Matrix.vecMulVec ξ (star ξ))) := by
  choose B C D hU using exists_isUnitaryBlockEncoding_grandKraus hf hπ hπ_pos
  have hcomp : IsKrausComplete (grandKraus f prob π) := by
    rw [isKrausComplete_iff]; exact sum_conjTranspose_mul_grandKraus hf hπ hπ_pos
  refine ⟨B, C, D, hU,
    exists_groverIterate_pow_successProb_ge (grandKraus f prob π) B C D hU hcomp hR, fun ξ ↦ ?_⟩
  rw [partialTraceLeft_vecMulVec_simPhi0,
    krausChannel_grandKraus_eq_quantizedCoupling f hf.1.nonneg π]

/-- Joint non-vacuity witness on `Fin 2` for Subsection 5.2 (hypercube lazy walk),
Subsection 5.3 (random $4$-colorings on the complete graph `⊤ : SimpleGraph (Fin 2)`),
Subsection 5.4 (hardcore model at fugacity $\lambda = 1 / 2$), and Theorem 20
(`exists_groverIterate_pow_simulation_grandKraus`). -/
theorem nonvacuity_grandCoupling_examples :
    let G : SimpleGraph (Fin 2) := ⊤
    let hypercubeC := grandCoupling (hypercubeStep 2) (hypercubeRandProb 2)
    let coloringC := grandCoupling (coloringStep G) (coloringRandProb (V := Fin 2) (q := 4))
    let hardcoreC := grandCoupling (hardcoreStep G) (hardcoreRandProb (V := Fin 2) (1 / 2 : ℝ))
    IsMarkovCoupling (hypercubeWalkMatrix 2) hypercubeC ∧
      Matrix.IsCPTP (quantizedCoupling hypercubeC (hypercubeUniformDist 2)) ∧
      Matrix.IsCPTP (quantizedCoupling coloringC (coloringUniformDist G 4)) ∧
      Matrix.IsCPTP (quantizedCoupling hardcoreC (hardcoreDist G (l :=
        (1 / 2 : ℝ)) (by norm_num))) ∧
      (∀ x y : Fin 2 → Bool,
        coalescenceTail hypercubeC x y 2 ≤ Real.exp (-0 : ℝ)) := by
  dsimp only
  let G : SimpleGraph (Fin 2) := ⊤
  have hmaxdeg : G.maxDegree = 1 := by
    have hdeg (v : Fin 2) : G.degree v = 1 := by
      have hne : G.neighborFinset v = {1 - v} := by
        ext w; fin_cases v <;> fin_cases w <;> simp [G]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hne, card_singleton]
    exact le_antisymm (G.maxDegree_le_of_forall_degree_le 1 fun v ↦ (hdeg v).le)
      ((hdeg 0) ▸ G.degree_le_maxDegree 0)
  have hq4 : G.maxDegree < 4 := by omega
  have hm_hyp : (2 : ℝ) * Real.log 2 + 0 * 2 ≤ (2 : ℕ) := by
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num; linarith
  refine ⟨isMarkovCoupling_grandCoupling (isRandomMappingRep_hypercubeWalk 2),
    isCPTP_quantizedCoupling_hypercube 2,
    isCPTP_quantizedCoupling_coloring G hq4,
    isCPTP_quantizedCoupling_hardcore G (by norm_num),
    fun x y ↦ ?_⟩
  exact coalescenceTail_hypercube_le_exp 2 hm_hyp x y

end GeneralTheorem

end Papers.arxiv_2504_02651
