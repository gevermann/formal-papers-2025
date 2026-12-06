module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianrui Zhang, "Differentiation theorems for
   BV functions of several variables, and applications", arXiv:2505.01300 (October 2025 revision),
   https://arxiv.org/abs/2505.01300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import Mathlib.Analysis.BoxIntegral.Partition.Additive
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Joint Increments, Joint Monotonicity, and Box-Additive Bridge

This module develops the multivariable calculus of joint increments and joint monotonicity on
`Fin n → ℝ`:

1. **Joint increment (`Papers.arxiv_2505_01300.jointIncrement`)**: alternating vertex sum, $n=1$
   formula, inductive reduction along the last coordinate, $\{0,1\}^n$ parametrization, linearity,
   `tsum` commutation, congruence, degeneracy vanishing, coordinate splitting, coordinatewise
   composition, and iterated left-endpoint invariance.
2. **Joint monotonicity (`Papers.arxiv_2505_01300.IsJointMonotoneOn`)**: nonnegativity on
   ordered pairs, closure under restriction, addition, nonnegative scaling, and pointwise convergent
   series.
3. **Box-additive map bridge (`Papers.arxiv_2505_01300.jointIncrementBoxMap`)**: packaging of
   `jointIncrement` as a `BoxIntegral.BoxAdditiveMap`, partition/prepartition summation, coordinate
   grid telescoping, interior-disjointness transfer for `BoxIntegral.Box`, and sub-rectangle
   superadditivity.

## Main declarations

* `Papers.arxiv_2505_01300.jointIncrement`,
  `Papers.arxiv_2505_01300.jointIncrement_fin_one`,
  `Papers.arxiv_2505_01300.jointIncrement_succ`,
  `Papers.arxiv_2505_01300.jointIncrement_eq_sum_zero_one`,
  `Papers.arxiv_2505_01300.jointIncrement_split_coord`,
  `Papers.arxiv_2505_01300.jointIncrement_jointIncrement_left`.
* `Papers.arxiv_2505_01300.IsJointMonotoneOn`,
  `Papers.arxiv_2505_01300.IsJointMonotoneOn.sum_box_le_of_pairwiseDisjoint_interior`.
* `Papers.arxiv_2505_01300.jointIncrementBoxMap`,
  `Papers.arxiv_2505_01300.sum_jointIncrement_partition`,
  `Papers.arxiv_2505_01300.sum_jointIncrement_prepartition_add_compl`,
  `Papers.arxiv_2505_01300.sum_jointIncrement_le_of_prepartition`,
  `Papers.arxiv_2505_01300.jointIncrement_eq_sum_grid`,
  `Papers.arxiv_2505_01300.pairwise_disjoint_box_of_interior`.

## Source correspondence

Formalized from `main.tex` (Section 1, Definitions 1.1 and 1.3 at
lines 36–58 and 72–74).
-/

public section

open Filter Set MeasureTheory
open scoped Topology BoxIntegral Function

namespace Papers.arxiv_2505_01300

section JointIncrement

variable {n : ℕ}

/-! ### Joint increment and algebraic/combinatorial identities -/

/-- The `n`-dimensional joint increment of `f : (Fin n → ℝ) → ℝ` over `[a, b]`, defined as the
alternating sum over the `2^n` vertices `(if i ∈ s then b i else a i)` indexed by
`s : Finset (Fin n)`. -/
def jointIncrement (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) : ℝ :=
  ∑ s : Finset (Fin n), (-1 : ℝ) ^ (n + s.card) * f (fun i ↦ if i ∈ s then b i else a i)

theorem jointIncrement_def (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    jointIncrement f a b =
      ∑ s : Finset (Fin n), (-1 : ℝ) ^ (n + s.card) * f (fun i ↦ if i ∈ s then b i else a i) := by
  rw [jointIncrement]

private lemma sum_finset_split_coord (k : Fin n) (g : Finset (Fin n) → ℝ) :
    ∑ s : Finset (Fin n), (-1 : ℝ) ^ (n + s.card) * g s =
      ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ k ∉ s),
        (-1 : ℝ) ^ (n + s.card) * (g s - g (insert k s)) := by
  classical
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun s : Finset (Fin n) ↦ k ∈ s) (fun s ↦ (-1 : ℝ) ^ (n + s.card) * g s)).symm
  have hbij :
      (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ k ∈ s),
        (-1 : ℝ) ^ (n + s.card) * g s) =
      ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ k ∉ s),
        (-1 : ℝ) ^ (n + (insert k s).card) * g (insert k s) := by
    refine Finset.sum_bij' (fun s _ ↦ s.erase k) (fun s _ ↦ insert k s)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun s hs ↦ Finset.insert_erase (Finset.mem_filter.mp hs).2)
      (fun s hs ↦ Finset.erase_insert (Finset.mem_filter.mp hs).2) ?_
    intro s hs
    rw [Finset.insert_erase (Finset.mem_filter.mp hs).2]
  rw [add_comm] at hsplit
  rw [hsplit, hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hs).2, ← add_assoc, pow_succ, mul_neg_one]
  ring

private lemma sum_finset_mem_cancels (k : Fin n) (g : Finset (Fin n) → ℝ)
    (hg : ∀ s : Finset (Fin n), k ∉ s → g (insert k s) = g s) :
    ∑ s : Finset (Fin n), (-1 : ℝ) ^ (n + s.card) * g s = 0 := by
  classical
  rw [sum_finset_split_coord k g]
  exact Finset.sum_eq_zero fun s hs ↦ by
    rw [hg s (Finset.mem_filter.mp hs).2, sub_self, mul_zero]

/-- In dimension `1`, the joint increment reduces to `f b - f a`. -/
@[simp]
theorem jointIncrement_fin_one (f : (Fin 1 → ℝ) → ℝ) (a b : Fin 1 → ℝ) :
    jointIncrement f a b = f b - f a := by
  rw [jointIncrement, sum_finset_split_coord (0 : Fin 1)]
  have hfilter :
      (Finset.univ.filter (fun s : Finset (Fin 1) ↦ (0 : Fin 1) ∉ s)) = {∅} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hs ↦ by ext i; rw [Fin.eq_zero i]; simp [hs], fun h ↦ by subst h; simp⟩
  have ha : (fun i : Fin 1 ↦ if i ∈ (∅ : Finset (Fin 1)) then b i else a i) = a := by ext i; simp
  have hb : (fun i : Fin 1 ↦ if i ∈ insert (0 : Fin 1) (∅ : Finset (Fin 1)) then b i else a i) =
      b := by ext i; rw [Fin.eq_zero i]; simp
  rw [hfilter, Finset.sum_singleton, Finset.card_empty, add_zero, pow_one, ha, hb]; ring

/-- Inductive decomposition of `jointIncrement` along the last coordinate. -/
theorem jointIncrement_succ {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) (a b : Fin (n + 1) → ℝ) :
    jointIncrement f a b =
      jointIncrement (fun x ↦ f (Fin.snoc x (b (Fin.last n)))) (Fin.init a) (Fin.init b) -
        jointIncrement (fun x ↦ f (Fin.snoc x (a (Fin.last n)))) (Fin.init a) (Fin.init b) := by
  classical
  rw [jointIncrement, sum_finset_split_coord (Fin.last n)]
  have hbij :
      (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (n + 1)) ↦ Fin.last n ∉ s),
        (-1 : ℝ) ^ (n + 1 + s.card) *
          (f (fun i ↦ if i ∈ s then b i else a i) -
            f (fun i ↦ if i ∈ insert (Fin.last n) s then b i else a i))) =
      ∑ t : Finset (Fin n),
        (-1 : ℝ) ^ (n + 1 + t.card) *
          (f (Fin.snoc (fun j ↦ if j ∈ t then Fin.init b j else Fin.init a j) (a (Fin.last n))) -
            f (Fin.snoc (fun j ↦ if j ∈ t then Fin.init b j else Fin.init a j)
              (b (Fin.last n)))) := by
    refine Finset.sum_bij (fun s _ ↦ Finset.univ.filter fun j : Fin n ↦ j.castSucc ∈ s)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro s₁ hs₁ s₂ hs₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      ext i
      refine Fin.lastCases (by simp [hs₁, hs₂]) (fun j ↦ by simpa using congrArg (j ∈ ·) h) i
    · intro t _
      refine ⟨t.map Fin.castSuccEmb, ?_, by ext j; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      rintro ⟨j, _, hj⟩; exact (Fin.castSucc_lt_last j).ne hj
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      let t := Finset.univ.filter fun j : Fin n ↦ j.castSucc ∈ s
      have hmap : s = t.map Fin.castSuccEmb := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ by simp [t]) i
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, t, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact iff_of_false hs (by rintro ⟨j, _, hj⟩; exact (Fin.castSucc_lt_last j).ne hj)
      have hcard : s.card = t.card := by conv_lhs => rw [hmap]; exact Finset.card_map _
      have ha : (fun i ↦ if i ∈ s then b i else a i) =
          Fin.snoc (fun j ↦ if j ∈ t then Fin.init b j else Fin.init a j) (a (Fin.last n)) := by
        ext i; refine Fin.lastCases (by simp [hs]) (fun j ↦ by simp [t, Fin.init_def]) i
      have hb : (fun i ↦ if i ∈ insert (Fin.last n) s then b i else a i) =
          Fin.snoc (fun j ↦ if j ∈ t then Fin.init b j else Fin.init a j) (b (Fin.last n)) := by
        ext i; refine Fin.lastCases (by simp)
          (fun j ↦ by simp [t, Fin.init_def, (Fin.castSucc_lt_last j).ne]) i
      rw [hcard, ha, hb]
  rw [hbij, jointIncrement, jointIncrement, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [show n + 1 + t.card = n + t.card + 1 by omega, pow_succ, mul_neg_one]; ring

/-- Expression of `jointIncrement` as the sum over `{0, 1}ⁿ` vertices (`ε : Fin n → Fin 2`). -/
theorem jointIncrement_eq_sum_zero_one {n : ℕ} (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    jointIncrement f a b =
      ∑ ε : Fin n → Fin 2,
        (-1 : ℝ) ^ (n + ∑ i, (ε i : ℕ)) *
          f (fun i ↦ a i + ((ε i : ℕ) : ℝ) * (b i - a i)) := by
  classical
  rw [jointIncrement]
  refine Fintype.sum_equiv
    ({ toFun := fun s i ↦ if i ∈ s then (1 : Fin 2) else 0
       invFun := fun ε ↦ Finset.univ.filter fun i ↦ ε i = 1
       left_inv := fun s ↦ by ext i; simp
       right_inv := fun ε ↦ by
         ext i
         rcases Nat.lt_succ_iff_lt_or_eq.mp (ε i).isLt with h0 | h1
         · have h : ε i = 0 := Fin.ext (Nat.lt_one_iff.mp h0); simp [h]
         · have h : ε i = 1 := Fin.ext h1; simp [h] } : Finset (Fin n) ≃ (Fin n → Fin 2))
    _ _ fun s ↦ ?_
  have hcard : (∑ i : Fin n, ((if i ∈ s then (1 : Fin 2) else 0 : Fin 2) : ℕ)) = s.card := by
    have hterm : (fun i : Fin n ↦ ((if i ∈ s then (1 : Fin 2) else 0 : Fin 2) : ℕ)) =
        fun i ↦ if i ∈ s then 1 else 0 := by ext i; split_ifs <;> simp
    simp [hterm]
  have hpt : (fun i : Fin n ↦
      a i + (((if i ∈ s then (1 : Fin 2) else 0 : Fin 2) : ℕ) : ℝ) * (b i - a i)) =
      fun i ↦ if i ∈ s then b i else a i := by ext i; split_ifs <;> simp
  simp only [Equiv.coe_fn_mk]
  rw [hcard, hpt]

@[simp]
theorem jointIncrement_add {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    jointIncrement (f + g) a b = jointIncrement f a b + jointIncrement g a b := by
  simp only [jointIncrement, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp]
theorem jointIncrement_sub {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    jointIncrement (f - g) a b = jointIncrement f a b - jointIncrement g a b := by
  simp only [jointIncrement, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem jointIncrement_neg {n : ℕ} (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    jointIncrement (-f) a b = -jointIncrement f a b := by
  simp only [jointIncrement, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

@[simp]
theorem jointIncrement_smul {n : ℕ} (c : ℝ) (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    jointIncrement (c • f) a b = c * jointIncrement f a b := by
  simp only [jointIncrement, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The joint increment of a constant function vanishes in positive dimension `0 < n`. -/
@[simp]
theorem jointIncrement_const {n : ℕ} (hn : 0 < n) (c : ℝ) (a b : Fin n → ℝ) :
    jointIncrement (fun _ ↦ c) a b = 0 :=
  sum_finset_mem_cancels ⟨0, hn⟩ _ fun _ _ ↦ rfl

/-- `jointIncrement` commutes with pointwise convergent infinite sums. -/
theorem jointIncrement_tsum {n : ℕ} {ι : Type*} (f : ι → (Fin n → ℝ) → ℝ)
    (hsum : ∀ x, Summable (fun i ↦ f i x)) (a b : Fin n → ℝ) :
    jointIncrement (fun x ↦ ∑' i, f i x) a b = ∑' i, jointIncrement (f i) a b := by
  simp only [jointIncrement]
  have hterm : ∀ s : Finset (Fin n),
      (-1 : ℝ) ^ (n + s.card) * (∑' i, f i (fun k ↦ if k ∈ s then b k else a k)) =
        ∑' i, (-1 : ℝ) ^ (n + s.card) * f i (fun k ↦ if k ∈ s then b k else a k) :=
    fun s ↦ (tsum_mul_left).symm
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun s _ ↦ (hsum _).mul_left _)]

/-- `jointIncrement` commutes with infinite sums that converge pointwise on `Icc a b`. -/
theorem jointIncrement_tsum_Icc {n : ℕ} {ι : Type*} (f : ι → (Fin n → ℝ) → ℝ)
    {a b : Fin n → ℝ} (hsum : ∀ x ∈ Icc a b, Summable (fun i ↦ f i x))
    {u v : Fin n → ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    jointIncrement (fun x ↦ ∑' i, f i x) u v = ∑' i, jointIncrement (f i) u v := by
  simp only [jointIncrement]
  have hmem : ∀ s : Finset (Fin n), (fun k ↦ if k ∈ s then v k else u k) ∈ Icc a b :=
    fun s ↦ ⟨fun k ↦ by dsimp only; split_ifs <;> [exact hv.1 k; exact hu.1 k],
      fun k ↦ by dsimp only; split_ifs <;> [exact hv.2 k; exact hu.2 k]⟩
  have hterm : ∀ s : Finset (Fin n),
      (-1 : ℝ) ^ (n + s.card) * (∑' i, f i (fun k ↦ if k ∈ s then v k else u k)) =
        ∑' i, (-1 : ℝ) ^ (n + s.card) * f i (fun k ↦ if k ∈ s then v k else u k) :=
    fun s ↦ (tsum_mul_left).symm
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun s _ ↦ (hsum _ (hmem s)).mul_left _)]

/-- Two functions agreeing on `Icc a b` (with `a ≤ b`) have the same joint increment over `[a, b]`.
-/
theorem jointIncrement_congr {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hab : a ≤ b) (hfg : EqOn f g (Icc a b)) :
    jointIncrement f a b = jointIncrement g a b := by
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : (fun i ↦ if i ∈ s then b i else a i) ∈ Icc a b :=
    ⟨fun i ↦ by dsimp only; split_ifs <;> [exact hab i; exact le_rfl],
     fun i ↦ by dsimp only; split_ifs <;> [exact le_rfl; exact hab i]⟩
  rw [hfg hs]

/-- If `a i = b i` in at least one coordinate `i`, then `jointIncrement f a b = 0`. -/
theorem jointIncrement_eq_zero_of_eq {n : ℕ} (f : (Fin n → ℝ) → ℝ) {a b : Fin n → ℝ}
    {i : Fin n} (h : a i = b i) :
    jointIncrement f a b = 0 := by
  refine sum_finset_mem_cancels i _ fun s _ ↦ ?_
  congr 1; ext j
  by_cases hj : j = i
  · subst hj; simp [h]
  · simp [Finset.mem_insert, hj]

/-- Coordinatewise splitting of `jointIncrement` along hyperplane `x k = c`. -/
theorem jointIncrement_split_coord (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) (k : Fin n) (c : ℝ) :
    jointIncrement f a b =
      jointIncrement f a (Function.update b k c) +
        jointIncrement f (Function.update a k c) b := by
  classical
  simp only [jointIncrement]
  rw [sum_finset_split_coord k, sum_finset_split_coord k, sum_finset_split_coord k,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hk : k ∉ s := (Finset.mem_filter.mp hs).2
  have h1 : (fun i ↦ if i ∈ insert k s then Function.update b k c i else a i) =
      fun i ↦ if i ∈ s then b i else Function.update a k c i := by
    ext i; by_cases hi : i = k <;> simp [hi, hk]
  have h2 : (fun i ↦ if i ∈ s then Function.update b k c i else a i) =
      fun i ↦ if i ∈ s then b i else a i := by
    ext i; by_cases hi : i = k <;> simp [hi, hk]
  have h3 : (fun i ↦ if i ∈ insert k s then b i else Function.update a k c i) =
      fun i ↦ if i ∈ insert k s then b i else a i := by
    ext i; by_cases hi : i = k <;> simp [hi]
  rw [h1, h2, h3]; ring

/-- Coordinatewise reparametrization commutes with `jointIncrement`. -/
theorem jointIncrement_comp_coord {n : ℕ} (f : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ → ℝ)
    (a b : Fin n → ℝ) :
    jointIncrement (fun x ↦ f (fun i ↦ p i (x i))) a b =
      jointIncrement f (fun i ↦ p i (a i)) (fun i ↦ p i (b i)) := by
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  exact congrArg f (funext fun i ↦ apply_ite (p i) _ _ _)

/-- Iterating `jointIncrement` with fixed left endpoint `a` leaves `jointIncrement` invariant:
`jointIncrement (fun y ↦ jointIncrement f a y) u v = jointIncrement f u v`. -/
theorem jointIncrement_jointIncrement_left {n : ℕ} (f : (Fin n → ℝ) → ℝ) (a u v : Fin n → ℝ) :
    jointIncrement (fun y ↦ jointIncrement f a y) u v = jointIncrement f u v := by
  classical
  simp only [jointIncrement, Finset.mul_sum]
  rw [Finset.sum_comm,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Finset.univ : Finset (Fin n)))]
  have hmain :
      (∑ s : Finset (Fin n), (-1 : ℝ) ^ (n + s.card) *
        ((-1 : ℝ) ^ (n + (Finset.univ : Finset (Fin n)).card) *
          f (fun i ↦ if i ∈ (Finset.univ : Finset (Fin n))
            then (if i ∈ s then v i else u i) else a i))) =
      ∑ s : Finset (Fin n), (-1 : ℝ) ^ (n + s.card) * f (fun i ↦ if i ∈ s then v i else u i) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp
  have hrest :
      (∑ t ∈ Finset.univ.erase (Finset.univ : Finset (Fin n)),
        ∑ s : Finset (Fin n), (-1 : ℝ) ^ (n + s.card) *
          ((-1 : ℝ) ^ (n + t.card) *
            f (fun i ↦ if i ∈ t then (if i ∈ s then v i else u i) else a i))) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    obtain ⟨k, hk⟩ : ∃ k : Fin n, k ∉ t := by
      by_contra h; push Not at h
      exact (Finset.mem_erase.mp ht).1 (Finset.eq_univ_iff_forall.mpr h)
    refine sum_finset_mem_cancels k _ fun s _ ↦ ?_
    congr 2; ext i
    by_cases hit : i ∈ t
    · have hik : i ≠ k := fun h ↦ hk (h ▸ hit)
      simp [hit, hik]
    · simp [hit]
  rw [hmain, hrest, add_zero]

end JointIncrement

section JointMonotone

variable {n : ℕ}

/-! ### Joint monotonicity -/

/-- A function `f : (Fin n → ℝ) → ℝ` is jointly monotone increasing on `s` if
`0 ≤ jointIncrement f x y` for every `x, y ∈ s` with `x ≤ y`. -/
def IsJointMonotoneOn (f : (Fin n → ℝ) → ℝ) (s : Set (Fin n → ℝ)) : Prop :=
  ∀ ⦃x y : Fin n → ℝ⦄, x ∈ s → y ∈ s → x ≤ y → 0 ≤ jointIncrement f x y

theorem isJointMonotoneOn_def (f : (Fin n → ℝ) → ℝ) (s : Set (Fin n → ℝ)) :
    IsJointMonotoneOn f s ↔
      ∀ ⦃x y : Fin n → ℝ⦄, x ∈ s → y ∈ s → x ≤ y → 0 ≤ jointIncrement f x y := Iff.rfl

@[simp, grind =]
theorem isJointMonotoneOn_iff (f : (Fin n → ℝ) → ℝ) (s : Set (Fin n → ℝ)) :
    IsJointMonotoneOn f s ↔
      ∀ ⦃x y : Fin n → ℝ⦄, x ∈ s → y ∈ s → x ≤ y → 0 ≤ jointIncrement f x y := Iff.rfl

/-- Evaluation of `IsJointMonotoneOn` on an ordered pair `x ≤ y` in `s`. -/
theorem IsJointMonotoneOn.nonneg {f : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    (hf : IsJointMonotoneOn f s) {x y : Fin n → ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) :
    0 ≤ jointIncrement f x y :=
  hf hx hy hxy

/-- Joint monotonicity restricts to subsets. -/
theorem IsJointMonotoneOn.mono {f : (Fin n → ℝ) → ℝ} {s t : Set (Fin n → ℝ)}
    (hf : IsJointMonotoneOn f s) (hst : t ⊆ s) : IsJointMonotoneOn f t :=
  fun _ _ hx hy hxy ↦ hf (hst hx) (hst hy) hxy

/-- The sum of two jointly monotone functions on `s` is jointly monotone on `s`. -/
theorem IsJointMonotoneOn.add {f g : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    (hf : IsJointMonotoneOn f s) (hg : IsJointMonotoneOn g s) :
    IsJointMonotoneOn (f + g) s := by
  intro x y hx hy hxy; rw [jointIncrement_add]; exact add_nonneg (hf hx hy hxy) (hg hx hy hxy)

/-- Nonnegative scalar multiplication preserves joint monotonicity on `s`. -/
theorem IsJointMonotoneOn.smul_nonneg {f : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    (hf : IsJointMonotoneOn f s) {c : ℝ} (hc : 0 ≤ c) : IsJointMonotoneOn (c • f) s := by
  intro x y hx hy hxy; rw [jointIncrement_smul]; exact mul_nonneg hc (hf hx hy hxy)

/-- Pointwise summable series of jointly monotone functions are jointly monotone. -/
theorem IsJointMonotoneOn.tsum {ι : Type*} {f : ι → (Fin n → ℝ) → ℝ}
    {s : Set (Fin n → ℝ)} (hf : ∀ i, IsJointMonotoneOn (f i) s)
    (hsum : ∀ x, Summable (fun i ↦ f i x)) : IsJointMonotoneOn (fun x ↦ ∑' i, f i x) s := by
  intro x y hx hy hxy; rw [jointIncrement_tsum f hsum]; exact tsum_nonneg fun i ↦ hf i hx hy hxy

/-- Series of jointly monotone functions summable on `Icc a b` are jointly monotone on `Icc a b`.
-/
theorem IsJointMonotoneOn.tsum_Icc {ι : Type*} {f : ι → (Fin n → ℝ) → ℝ}
    {a b : Fin n → ℝ} (hf : ∀ i, IsJointMonotoneOn (f i) (Icc a b))
    (hsum : ∀ x ∈ Icc a b, Summable (fun i ↦ f i x)) :
    IsJointMonotoneOn (fun x ↦ ∑' i, f i x) (Icc a b) := by
  intro x y hx hy hxy; rw [jointIncrement_tsum_Icc f hsum hx hy]
  exact tsum_nonneg fun i ↦ hf i hx hy hxy

end JointMonotone

section BoxBridge

variable {n : ℕ}

/-! ### Box-additive map bridge and finite-grid/subbox inequalities -/

/-- `jointIncrement f` packaged as a global box-additive map `Fin n →ᵇᵃ ℝ`. -/
def jointIncrementBoxMap (f : (Fin n → ℝ) → ℝ) : Fin n →ᵇᵃ ℝ :=
  BoxIntegral.BoxAdditiveMap.ofMapSplitAdd
    (fun J : BoxIntegral.Box (Fin n) ↦ jointIncrement f J.lower J.upper) ⊤
    (by
      classical
      intro J _ i x hx
      rw [BoxIntegral.Box.splitLower_def hx, BoxIntegral.Box.splitUpper_def hx]
      exact (jointIncrement_split_coord f J.lower J.upper i x).symm)

@[simp, grind =]
theorem jointIncrementBoxMap_apply (f : (Fin n → ℝ) → ℝ) (J : BoxIntegral.Box (Fin n)) :
    jointIncrementBoxMap f J = jointIncrement f J.lower J.upper := by
  rw [jointIncrementBoxMap]; rfl

/-- Summing `jointIncrement` over a partition equals `jointIncrement` on the ambient box. -/
theorem sum_jointIncrement_partition (f : (Fin n → ℝ) → ℝ)
    {I : BoxIntegral.Box (Fin n)} {π : BoxIntegral.Prepartition I} (hπ : π.IsPartition) :
    ∑ J ∈ π.boxes, jointIncrement f J.lower J.upper = jointIncrement f I.lower I.upper := by
  simpa using (jointIncrementBoxMap f).sum_partition_boxes
    (le_top : (I : WithTop (BoxIntegral.Box (Fin n))) ≤ ⊤) hπ

/-- Additivity of `jointIncrement` over a prepartition and its complement. -/
theorem sum_jointIncrement_prepartition_add_compl (f : (Fin n → ℝ) → ℝ)
    {I : BoxIntegral.Box (Fin n)} (π : BoxIntegral.Prepartition I) :
    ∑ J ∈ π.boxes, jointIncrement f J.lower J.upper +
      ∑ J ∈ π.compl.boxes, jointIncrement f J.lower J.upper =
      jointIncrement f I.lower I.upper := by
  have hdisj : Disjoint π.iUnion π.compl.iUnion := (π.iUnion_compl).symm ▸ disjoint_sdiff_self_right
  have hpart := BoxIntegral.Prepartition.isPartitionDisjUnionOfEqDiff (π.iUnion_compl)
  have hsum := sum_jointIncrement_partition f hpart
  rw [BoxIntegral.Prepartition.disjUnion_boxes,
    BoxIntegral.Prepartition.sum_disj_union_boxes hdisj] at hsum
  exact hsum

/-- For a jointly monotone function on `s ⊇ Icc I.lower I.upper`, the prepartition sum is at most
`jointIncrement f I.lower I.upper`. -/
theorem sum_jointIncrement_le_of_prepartition {f : (Fin n → ℝ) → ℝ}
    {I : BoxIntegral.Box (Fin n)} {s : Set (Fin n → ℝ)} (hf : IsJointMonotoneOn f s)
    (hs : Icc I.lower I.upper ⊆ s) (π : BoxIntegral.Prepartition I) :
    ∑ J ∈ π.boxes, jointIncrement f J.lower J.upper ≤ jointIncrement f I.lower I.upper := by
  have hcompl : 0 ≤ ∑ J ∈ π.compl.boxes, jointIncrement f J.lower J.upper := by
    refine Finset.sum_nonneg fun J hJ ↦ ?_
    have hIcc : BoxIntegral.Box.Icc J ⊆ BoxIntegral.Box.Icc I :=
      BoxIntegral.Box.le_iff_Icc.mp (π.compl.le_of_mem hJ)
    exact hf (hs (hIcc J.lower_mem_Icc)) (hs (hIcc J.upper_mem_Icc)) J.lower_le_upper
  linarith [sum_jointIncrement_prepartition_add_compl f π]

private lemma sum_fin_succ_sub {N : ℕ} (Φ : Fin (N + 1) → ℝ) :
    ∑ m : Fin N, (Φ m.succ - Φ m.castSucc) = Φ (Fin.last N) - Φ 0 := by
  induction N with
  | zero => simp [Fin.last_zero]
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun r ↦ Φ r.castSucc)
    change (∑ m : Fin N, (Φ m.succ.castSucc - Φ m.castSucc.castSucc)) +
      (Φ (Fin.last (N + 1)) - Φ (Fin.last N).castSucc) = Φ (Fin.last (N + 1)) - Φ 0
    rw [h, Fin.castSucc_zero]; ring

/-- Telescoping identity for `jointIncrement` over a finite coordinate grid
`Fin n → Fin (N + 1) → ℝ`. -/
theorem jointIncrement_eq_sum_grid {n N : ℕ} (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → Fin (N + 1) → ℝ) :
    jointIncrement f (fun i ↦ x i 0) (fun i ↦ x i (Fin.last N)) =
      ∑ k : Fin n → Fin N,
        jointIncrement f (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ) := by
  induction n with
  | zero =>
    have huniq : (Finset.univ : Finset (Fin 0 → Fin N)) = {fun i ↦ i.elim0} := by
      ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext i; exact i.elim0
    rw [huniq, Finset.sum_singleton]; congr 1 <;> exact Subsingleton.elim _ _
  | succ n ih =>
    rw [jointIncrement_succ]
    let e : (Fin (n + 1) → Fin N) ≃ (Fin n → Fin N) × Fin N :=
      { toFun := fun k ↦ (Fin.init k, k (Fin.last n))
        invFun := fun p ↦ Fin.snoc (α := fun _ ↦ Fin N) p.1 p.2
        left_inv := fun k ↦ Fin.snoc_init_self k
        right_inv := fun p ↦ by ext <;> simp }
    rw [Fintype.sum_equiv e _
      (fun p ↦ jointIncrement f
        (fun i ↦ x i (Fin.castSucc (Fin.snoc (α := fun _ ↦ Fin N) p.1 p.2 i)))
        (fun i ↦ x i (Fin.succ (Fin.snoc (α := fun _ ↦ Fin N) p.1 p.2 i))))
      (fun k ↦ by simp [e]), Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ m : Fin N,
        (∑ k' : Fin n → Fin N,
          jointIncrement f
            (fun i ↦ x i (Fin.castSucc (Fin.snoc (α := fun _ ↦ Fin N) k' m i)))
            (fun i ↦ x i (Fin.succ (Fin.snoc (α := fun _ ↦ Fin N) k' m i)))) =
          jointIncrement (fun y ↦ f (Fin.snoc y (x (Fin.last n) m.succ)))
            (Fin.init (fun i ↦ x i 0)) (Fin.init (fun i ↦ x i (Fin.last N))) -
          jointIncrement (fun y ↦ f (Fin.snoc y (x (Fin.last n) m.castSucc)))
            (Fin.init (fun i ↦ x i 0)) (Fin.init (fun i ↦ x i (Fin.last N))) := by
      intro m
      have hterm : ∀ k' : Fin n → Fin N,
          jointIncrement f
            (fun i ↦ x i (Fin.castSucc (Fin.snoc (α := fun _ ↦ Fin N) k' m i)))
            (fun i ↦ x i (Fin.succ (Fin.snoc (α := fun _ ↦ Fin N) k' m i))) =
            jointIncrement (fun y ↦ f (Fin.snoc y (x (Fin.last n) m.succ)))
              (fun j ↦ (Fin.init x) j (k' j).castSucc)
              (fun j ↦ (Fin.init x) j (k' j).succ) -
            jointIncrement (fun y ↦ f (Fin.snoc y (x (Fin.last n) m.castSucc)))
              (fun j ↦ (Fin.init x) j (k' j).castSucc)
              (fun j ↦ (Fin.init x) j (k' j).succ) := by
        intro k'; rw [jointIncrement_succ]
        congr 2 <;> [ext y; ext j; ext j; ext y; ext j; ext j] <;>
          simp [Fin.init_def, Fin.snoc_last, Fin.snoc_castSucc]
      simp_rw [hterm, Finset.sum_sub_distrib]
      rw [← ih (fun y ↦ f (Fin.snoc y (x (Fin.last n) m.succ))) (Fin.init x),
        ← ih (fun y ↦ f (Fin.snoc y (x (Fin.last n) m.castSucc))) (Fin.init x)]
      rfl
    simp_rw [hinner]
    exact (sum_fin_succ_sub fun r ↦
      jointIncrement (fun y ↦ f (Fin.snoc y (x (Fin.last n) r)))
        (Fin.init (fun i ↦ x i 0)) (Fin.init (fun i ↦ x i (Fin.last N)))).symm

/-- Pairwise disjointness of interiors of closed boxes implies pairwise disjointness of the
corresponding `BoxIntegral.Box` sets. -/
theorem pairwise_disjoint_box_of_interior {κ : Type*} (B : κ → BoxIntegral.Box (Fin n))
    (hdisj : Pairwise (Disjoint on fun k ↦ interior (Icc (B k).lower (B k).upper))) :
    Pairwise (Disjoint on fun k ↦ (B k : Set (Fin n → ℝ))) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  have hmid : ∀ i : Fin n,
      max ((B k₁).lower i) ((B k₂).lower i) < min ((B k₁).upper i) ((B k₂).upper i) :=
    fun i ↦ lt_min (lt_of_lt_of_le (max_lt (hx₁ i).1 (hx₂ i).1) (hx₁ i).2)
      (lt_of_lt_of_le (max_lt (hx₁ i).1 (hx₂ i).1) (hx₂ i).2)
  let y : Fin n → ℝ :=
    fun i ↦ (max ((B k₁).lower i) ((B k₂).lower i) + min ((B k₁).upper i) ((B k₂).upper i)) / 2
  have hy_int : ∀ {k : κ}, (∀ i, y i ∈ Ioo ((B k).lower i) ((B k).upper i)) →
      y ∈ interior (Icc (B k).lower (B k).upper) := by
    intro k hy; rw [← pi_univ_Icc, interior_pi_set Set.finite_univ]
    intro i _; dsimp only; rw [interior_Icc]; exact hy i
  have hy₁ := hy_int (k := k₁) fun i ↦ by
    have hm := hmid i; dsimp only [y]
    constructor <;> linarith [le_max_left ((B k₁).lower i) ((B k₂).lower i),
      min_le_left ((B k₁).upper i) ((B k₂).upper i)]
  have hy₂ := hy_int (k := k₂) fun i ↦ by
    have hm := hmid i; dsimp only [y]
    constructor <;> linarith [le_max_right ((B k₁).lower i) ((B k₂).lower i),
      min_le_right ((B k₁).upper i) ((B k₂).upper i)]
  exact (hdisj hne).le_bot ⟨hy₁, hy₂⟩

/-- For a jointly monotone function on `s`, the sum of `jointIncrement` over finitely many
sub-rectangles inside `Icc a b ⊆ s` with pairwise disjoint interiors is bounded by
`jointIncrement f a b`. -/
theorem IsJointMonotoneOn.sum_box_le_of_pairwiseDisjoint_interior {κ : Type*} [Fintype κ]
    {f : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)} (hf : IsJointMonotoneOn f s)
    {a b : Fin n → ℝ} (hab : a ≤ b) (hs : Icc a b ⊆ s) {c d : κ → Fin n → ℝ}
    (hcd : ∀ k, c k ≤ d k) (hsub : ∀ k, Icc (c k) (d k) ⊆ Icc a b)
    (hdisj : Pairwise (Disjoint on fun k ↦ interior (Icc (c k) (d k)))) :
    ∑ k, jointIncrement f (c k) (d k) ≤ jointIncrement f a b := by
  classical
  by_cases hab_lt : ∀ i, a i < b i
  · let I : BoxIntegral.Box (Fin n) := ⟨a, b, hab_lt⟩
    let posK := Finset.univ.filter fun k : κ ↦ ∀ i, c k i < d k i
    have hsplit_sum :
        (∑ k : κ, jointIncrement f (c k) (d k)) = ∑ k ∈ posK, jointIncrement f (c k) (d k) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : κ ↦ ∀ i, c k i < d k i)]
      have hdeg : ∑ k ∈ Finset.univ.filter (fun k : κ ↦ ¬∀ i, c k i < d k i),
          jointIncrement f (c k) (d k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rcases (by simpa using hk : ∃ i, d k i ≤ c k i) with ⟨i, hi⟩
        exact jointIncrement_eq_zero_of_eq f (le_antisymm (hcd k i) hi)
      rw [hdeg, add_zero]
    let B : {k : κ // k ∈ posK} → BoxIntegral.Box (Fin n) := fun k ↦
      ⟨c k.1, d k.1, (Finset.mem_filter.mp k.2).2⟩
    have hB_disj := pairwise_disjoint_box_of_interior B
      (hdisj.comp_of_injective Subtype.coe_injective)
    have hB_inj : Function.Injective B := fun k₁ k₂ hB_eq ↦ by_contra fun hne ↦ by
      have hd := hB_disj hne; rw [Function.onFun, hB_eq] at hd
      exact (B k₂).coe_ne_empty (disjoint_self.mp hd)
    let π : BoxIntegral.Prepartition I :=
      { boxes := Finset.univ.image B
        le_of_mem' := fun J hJ ↦ by
          rcases Finset.mem_image.mp hJ with ⟨k, _, rfl⟩
          exact BoxIntegral.Box.le_iff_Icc.mpr (hsub k.1)
        pairwiseDisjoint := fun J₁ h₁ J₂ h₂ hne ↦ by
          rcases Finset.mem_image.mp h₁ with ⟨k₁, _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨k₂, _, rfl⟩
          exact hB_disj (fun h ↦ hne (congrArg B h)) }
    have hsum_eq : ∑ k ∈ posK, jointIncrement f (c k) (d k) =
        ∑ J ∈ π.boxes, jointIncrement f J.lower J.upper := by
      rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hB_inj h),
        ← Finset.sum_attach posK (fun k ↦ jointIncrement f (c k) (d k))]; rfl
    rw [hsplit_sum, hsum_eq]; exact sum_jointIncrement_le_of_prepartition hf hs π
  · push Not at hab_lt
    rcases hab_lt with ⟨i₀, hi₀⟩
    have hrhs := jointIncrement_eq_zero_of_eq f (le_antisymm (hab i₀) hi₀)
    have hlhs : ∑ k : κ, jointIncrement f (c k) (d k) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hc := hsub k (left_mem_Icc.mpr (hcd k))
      have hd := hsub k (right_mem_Icc.mpr (hcd k))
      exact jointIncrement_eq_zero_of_eq f
        ((le_antisymm ((hc.2 i₀).trans hi₀) (hc.1 i₀)).trans
          (le_antisymm ((hd.2 i₀).trans hi₀) (hd.1 i₀)).symm)
    rw [hlhs, hrhs]

end BoxBridge

end Papers.arxiv_2505_01300
