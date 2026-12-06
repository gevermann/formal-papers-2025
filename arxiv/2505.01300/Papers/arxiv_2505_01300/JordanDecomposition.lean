module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianrui Zhang, "Differentiation theorems for
   BV functions of several variables, and applications", arXiv:2505.01300 (October 2025 revision),
   https://arxiv.org/abs/2505.01300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import Papers.arxiv_2505_01300.VariationProperties

/-!
# Domain-Splitting Additivity and Jordan Decomposition Theorem

This module proves full `2^n`-orthant splitting additivity of Hardy-Krause total variation at an
interior point `c ∈ Icc a b` and derives the multivariate Jordan decomposition theorem: a function
on `[a, b]` (`a ≤ b`) is of Hardy-Krause bounded variation if and only if it is the difference of
two jointly monotone increasing functions on `[a, b]`.

## Main declarations

* `Papers.arxiv_2505_01300.eTotalVariation_split_point`,
  `Papers.arxiv_2505_01300.isJointBVOn_split_point_iff`,
  `Papers.arxiv_2505_01300.totalVariation_split_point`.
* `Papers.arxiv_2505_01300.jointIncrement_totalVariation_left`,
  `Papers.arxiv_2505_01300.isJointMonotoneOn_totalVariation_left`,
  `Papers.arxiv_2505_01300.isJointMonotoneOn_totalVariation_sub`,
  `Papers.arxiv_2505_01300.isJointBVOn_iff_exists_isJointMonotoneOn_sub`.

## Source correspondence

Formalized from `main.tex` (Section 1, Theorem 1.4 at
lines 151–156; Section 2.4, Lemma 2.3 and Proof of Theorem 1.4 at lines 632–701).
-/

public section

open Filter Set MeasureTheory
open scoped Topology ENNReal Function

namespace Papers.arxiv_2505_01300

section PointAdditivity

variable {n : ℕ}

/-! ### Full `2^n`-orthant splitting additivity at a point -/

/-- Full `2^n`-subrectangle additivity of `eTotalVariation` at any point `c ∈ Icc a b`. -/
theorem eTotalVariation_split_point (f : (Fin n → ℝ) → ℝ) {a b c : Fin n → ℝ}
    (hab : a ≤ b) (hc : c ∈ Icc a b) :
    eTotalVariation f a b =
      ∑ ε : Fin n → Bool,
        eTotalVariation f (fun i ↦ if ε i then c i else a i)
          (fun i ↦ if ε i then b i else c i) := by
  classical
  let S : ℕ → Finset (Fin n) := fun k ↦ Finset.univ.filter fun i : Fin n ↦ i.1 < k
  let lo : Finset (Fin n) → Fin n → ℝ := fun t i ↦ if i ∈ t then c i else a i
  let hi : ℕ → Finset (Fin n) → Fin n → ℝ :=
    fun k t i ↦ if i ∈ t then b i else if i.1 < k then c i else b i
  have hstep : ∀ k ≤ n,
      ∑ t ∈ (S k).powerset, eTotalVariation f (lo t) (hi k t) = eTotalVariation f a b := by
    intro k hk
    induction k with
    | zero =>
      have hS0 : S 0 = ∅ := by ext i; simp [S]
      rw [hS0, Finset.powerset_empty, Finset.sum_singleton]
      have hlo0 : lo ∅ = a := by ext i; simp [lo]
      have hhi0 : hi 0 ∅ = b := by ext i; simp [hi]
      rw [hlo0, hhi0]
    | succ k ih =>
      let j : Fin n := ⟨k, hk⟩
      have hjS : j ∉ S k := by simp [S, j]
      have hS_succ : S (k + 1) = insert j (S k) := by
        ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi_lt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with h | h
          · exact Or.inr h
          · exact Or.inl (Fin.ext h)
        · rintro (rfl | hi_lt)
          · exact Nat.lt_succ_self k
          · exact Nat.lt_succ_of_lt hi_lt
      have hdisj : Disjoint (S k).powerset ((S k).powerset.image (insert j)) := by
        refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
        rcases Finset.mem_image.mp ht₂ with ⟨u, _, rfl⟩
        exact hjS (Finset.mem_powerset.mp ht₁ (Finset.mem_insert_self j u))
      have hinj : Set.InjOn (insert j) ((S k).powerset : Set (Finset (Fin n))) := by
        intro u hu v hv huv
        have hju : j ∉ u := fun h ↦ hjS (Finset.mem_powerset.mp hu h)
        have hjv : j ∉ v := fun h ↦ hjS (Finset.mem_powerset.mp hv h)
        have := congrArg (fun s ↦ s.erase j) huv
        simpa [Finset.erase_insert hju, Finset.erase_insert hjv] using this
      have hsplit_sum : ∀ t ∈ (S k).powerset,
          eTotalVariation f (lo t) (hi k t) =
            eTotalVariation f (lo t) (hi (k + 1) t) +
              eTotalVariation f (lo (insert j t)) (hi (k + 1) (insert j t)) := by
        intro t ht
        have hjt : j ∉ t := fun h ↦ hjS (Finset.mem_powerset.mp ht h)
        have hle : lo t ≤ hi k t := fun i ↦ by
          dsimp only [lo, hi]
          split_ifs
          · exact hc.2 i
          · exact hc.1 i
          · exact hab i
        have hcj : c j ∈ Icc (lo t j) (hi k t j) := by
          have hj_nlt : ¬ j.1 < k := by simp [j]
          simpa [lo, hi, hjt, hj_nlt] using ⟨hc.1 j, hc.2 j⟩
        have hsplit := eTotalVariation_split_coord f hle j hcj
        have hhi_eq : Function.update (hi k t) j (c j) = hi (k + 1) t := by
          ext i; by_cases hij : i = j
          · subst hij; simp [hi, hjt, j]
          · have hij' : i.1 ≠ k := fun h ↦ hij (Fin.ext h)
            simp [hi, hij, show i.1 < k + 1 ↔ i.1 < k by omega]
        have hlo_eq : Function.update (lo t) j (c j) = lo (insert j t) := by
          ext i; by_cases hij : i = j
          · subst hij; simp [lo]
          · simp [lo, hij]
        have hhi_ins : hi k t = hi (k + 1) (insert j t) := by
          ext i; by_cases hij : i = j
          · subst hij; simp [hi, hjt, j]
          · have hij' : i.1 ≠ k := fun h ↦ hij (Fin.ext h)
            simp [hi, hij, show i.1 < k + 1 ↔ i.1 < k by omega]
        rw [hsplit, hhi_eq, hlo_eq, ← hhi_ins]
      rw [hS_succ, Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
        ← Finset.sum_add_distrib, ← Finset.sum_congr rfl hsplit_sum]
      exact ih (Nat.le_of_lt hk)
  have hSn : S n = Finset.univ := by ext i; simp [S]
  have hfull := hstep n le_rfl
  rw [hSn, Finset.powerset_univ] at hfull
  rw [← hfull]
  refine (Fintype.sum_equiv
    ({ toFun := fun ε ↦ Finset.univ.filter fun i ↦ ε i = true
       invFun := fun t i ↦ decide (i ∈ t)
       left_inv := fun ε ↦ by ext i; cases hε : ε i <;> simp [hε]
       right_inv := fun t ↦ by ext i; simp } : (Fin n → Bool) ≃ Finset (Fin n))
    _ _ fun ε ↦ ?_).symm
  have hlo : lo (Finset.univ.filter fun i ↦ ε i = true) =
      fun i ↦ if ε i then c i else a i := by ext i; simp [lo]
  have hhi : hi n (Finset.univ.filter fun i ↦ ε i = true) =
      fun i ↦ if ε i then b i else c i := by
    ext i; simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and, i.isLt, ↓reduceIte]
  simp only [Equiv.coe_fn_mk]
  rw [hlo, hhi]

/-- Characterization of `IsJointBVOn` under splitting at `c ∈ Icc a b` into `2^n` orthants. -/
theorem isJointBVOn_split_point_iff (f : (Fin n → ℝ) → ℝ) {a b c : Fin n → ℝ}
    (hab : a ≤ b) (hc : c ∈ Icc a b) :
    IsJointBVOn f a b ↔
      ∀ ε : Fin n → Bool,
        IsJointBVOn f (fun i ↦ if ε i then c i else a i)
          (fun i ↦ if ε i then b i else c i) := by
  simp only [isJointBVOn_iff, eTotalVariation_split_point f hab hc, ENNReal.sum_lt_top,
    Finset.mem_univ, forall_true_left]

/-- Full `2^n`-subrectangle additivity of `totalVariation` at `c ∈ Icc a b` under `IsJointBVOn`. -/
theorem totalVariation_split_point {f : (Fin n → ℝ) → ℝ} {a b c : Fin n → ℝ}
    (hf : IsJointBVOn f a b) (hab : a ≤ b) (hc : c ∈ Icc a b) :
    totalVariation f a b =
      ∑ ε : Fin n → Bool,
        totalVariation f (fun i ↦ if ε i then c i else a i)
          (fun i ↦ if ε i then b i else c i) := by
  have hbv := (isJointBVOn_split_point_iff f hab hc).mp hf
  simp only [totalVariation_def, eTotalVariation_split_point f hab hc]
  exact ENNReal.toReal_sum fun ε _ ↦ (hbv ε).eTotalVariation_ne_top

end PointAdditivity

section JordanDecomposition

variable {n : ℕ}

/-! ### Jordan decomposition theorem -/

/-- On `[u, v] ⊆ [a, b]` where `f` is of bounded variation on `[a, b]`, the joint increment of
`x ↦ totalVariation f a x` over `[u, v]` equals `totalVariation f u v`. -/
theorem jointIncrement_totalVariation_left {f : (Fin n → ℝ) → ℝ} {a b u v : Fin n → ℝ}
    (hf : IsJointBVOn f a b) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    jointIncrement (fun x ↦ totalVariation f a x) u v = totalVariation f u v := by
  classical
  let T : ℕ → Finset (Fin n) := fun k ↦ Finset.univ.filter fun i : Fin n ↦ i.1 < k
  let R : ℕ → Finset (Fin n) := fun k ↦ Finset.univ.filter fun i : Fin n ↦ k ≤ i.1
  let basePt : ℕ → Fin n → ℝ := fun k i ↦ if i.1 < k then u i else a i
  let upPt : Finset (Fin n) → Fin n → ℝ := fun s i ↦ if i ∈ s then v i else u i
  have hstep : ∀ d k : ℕ, k + d = n →
      ∑ t ∈ (R k).powerset,
        (-1 : ℝ) ^ (n + (T k ∪ t).card) * totalVariation f (basePt k) (upPt (T k ∪ t)) =
      totalVariation f u v := by
    intro d
    induction d with
    | zero =>
      intro k hk
      obtain rfl : k = n := by omega
      have hRn : R k = ∅ := by ext i; simp [R, i.isLt.not_ge]
      have hTn : T k = Finset.univ := by ext i; simp [T]
      rw [hRn, Finset.powerset_empty, Finset.sum_singleton, hTn, Finset.union_empty,
        Finset.card_univ, Fintype.card_fin]
      have hpow : (-1 : ℝ) ^ (k + k) = 1 := by
        rw [← two_mul, pow_mul]; simp
      have hbase : basePt k = u := by ext i; simp [basePt, i.isLt]
      have hup : upPt Finset.univ = v := by ext i; simp [upPt]
      rw [hpow, one_mul, hbase, hup]
    | succ d ih =>
      intro k hk
      have hk_lt : k < n := by omega
      let j : Fin n := ⟨k, hk_lt⟩
      have hjT : j ∉ T k := by simp [T, j]
      have hjR : j ∉ R (k + 1) := by simp [R, j]
      have hRk : R k = insert j (R (k + 1)) := by
        ext i; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          rcases eq_or_lt_of_le hi with h | h
          · exact Or.inl (Fin.ext h.symm)
          · exact Or.inr h
        · rintro (rfl | hi)
          · exact le_rfl
          · exact Nat.le_of_lt hi
      have hT_succ : T (k + 1) = insert j (T k) := by
        ext i; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
          · exact Or.inr h
          · exact Or.inl (Fin.ext h)
        · rintro (rfl | hi)
          · exact Nat.lt_succ_self k
          · exact Nat.lt_succ_of_lt hi
      have hdisj : Disjoint (R (k + 1)).powerset ((R (k + 1)).powerset.image (insert j)) := by
        refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
        rcases Finset.mem_image.mp ht₂ with ⟨t', _, rfl⟩
        exact hjR (Finset.mem_powerset.mp ht₁ (Finset.mem_insert_self j t'))
      have hinj : Set.InjOn (insert j) ((R (k + 1)).powerset : Set (Finset (Fin n))) := by
        intro t₁ ht₁ t₂ ht₂ h
        have hj1 : j ∉ t₁ := fun hmem ↦ hjR (Finset.mem_powerset.mp ht₁ hmem)
        have hj2 : j ∉ t₂ := fun hmem ↦ hjR (Finset.mem_powerset.mp ht₂ hmem)
        have := congrArg (fun s ↦ s.erase j) h
        simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using this
      have hpair : ∀ t ∈ (R (k + 1)).powerset,
          (-1 : ℝ) ^ (n + (T k ∪ t).card) * totalVariation f (basePt k) (upPt (T k ∪ t)) +
            (-1 : ℝ) ^ (n + (T k ∪ insert j t).card) *
              totalVariation f (basePt k) (upPt (T k ∪ insert j t)) =
          (-1 : ℝ) ^ (n + (T (k + 1) ∪ t).card) *
            totalVariation f (basePt (k + 1)) (upPt (T (k + 1) ∪ t)) := by
        intro t ht
        have hjt : j ∉ t := fun hmem ↦ hjR (Finset.mem_powerset.mp ht hmem)
        have hj_not : j ∉ T k ∪ t := by simp [hjT, hjt]
        have hset_eq : T k ∪ insert j t = T (k + 1) ∪ t := by
          rw [hT_succ, Finset.union_insert, Finset.insert_union]
        have hcard : (T (k + 1) ∪ t).card = (T k ∪ t).card + 1 := by
          rw [hT_succ, Finset.insert_union, Finset.card_insert_of_notMem hj_not]
        have hbase_le : basePt k ≤ upPt (T (k + 1) ∪ t) := fun i ↦ by
          dsimp only [basePt, upPt]
          split_ifs
          · exact huv i
          · exact le_rfl
          · exact (hau i).trans (huv i)
          · exact hau i
        have hbv : IsJointBVOn f (basePt k) (upPt (T (k + 1) ∪ t)) := by
          refine hf.mono_rect (fun i ↦ ?_) (fun i ↦ ?_)
          · dsimp only [basePt]; split_ifs <;> [exact hau i; exact le_rfl]
          · dsimp only [upPt]; split_ifs <;> [exact hvb i; exact (huv i).trans (hvb i)]
        have hcj : u j ∈ Icc (basePt k j) (upPt (T (k + 1) ∪ t) j) := by
          have hmem : j ∈ T (k + 1) ∪ t := by rw [hT_succ]; simp
          have hj_nlt : ¬ j.1 < k := by simp [j]
          simpa [basePt, upPt, hj_nlt, hmem] using ⟨hau j, huv j⟩
        have hsplit := totalVariation_split_coord hbv hbase_le j hcj
        have hup_eq : Function.update (upPt (T (k + 1) ∪ t)) j (u j) = upPt (T k ∪ t) := by
          ext i; by_cases hij : i = j
          · subst hij; simp [upPt, hj_not]
          · simp [upPt, hij, hT_succ]
        have hbase_eq : Function.update (basePt k) j (u j) = basePt (k + 1) := by
          ext i; by_cases hij : i = j
          · subst hij; simp [basePt, j]
          · have hij' : i.1 ≠ k := fun h ↦ hij (Fin.ext h)
            simp [basePt, hij, show i.1 < k + 1 ↔ i.1 < k by omega]
        rw [hup_eq, hbase_eq] at hsplit
        rw [hset_eq, hcard, ← add_assoc, pow_succ, mul_neg_one, hsplit]
        ring
      rw [hRk, Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
        ← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl hpair]
      exact ih (k + 1) (by omega)
  have hR0 : R 0 = Finset.univ := by ext i; simp [R]
  have hT0 : T 0 = ∅ := by ext i; simp [T]
  have h0 := hstep n 0 (zero_add n)
  rw [hR0, Finset.powerset_univ, hT0] at h0
  simp only [Finset.empty_union, basePt, Nat.not_lt_zero, ↓reduceIte, upPt] at h0
  rw [jointIncrement_def]
  exact h0

/-- If `f` is of bounded variation on `[a, b]`, then `x ↦ totalVariation f a x` is jointly
monotone increasing on `Icc a b`. -/
theorem isJointMonotoneOn_totalVariation_left {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) :
    IsJointMonotoneOn (fun x ↦ totalVariation f a x) (Icc a b) := by
  rw [isJointMonotoneOn_iff]
  intro u v hu hv huv
  rw [jointIncrement_totalVariation_left hf hu.1 huv hv.2]
  exact totalVariation_nonneg f u v

/-- If `f` is of bounded variation on `[a, b]`, then `x ↦ totalVariation f a x - f x` is jointly
monotone increasing on `Icc a b`. -/
theorem isJointMonotoneOn_totalVariation_sub {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) :
    IsJointMonotoneOn (fun x ↦ totalVariation f a x - f x) (Icc a b) := by
  rw [isJointMonotoneOn_iff]
  intro u v hu hv huv
  have hsub : (fun x ↦ totalVariation f a x - f x) = (fun x ↦ totalVariation f a x) - f := rfl
  rw [hsub, jointIncrement_sub, jointIncrement_totalVariation_left hf hu.1 huv hv.2, sub_nonneg]
  have hbv : IsJointBVOn f u v := hf.mono_rect hu.1 hv.2
  exact (le_abs_self _).trans (jointIncrement_abs_le_totalVariation hbv huv)

/-- **Jordan decomposition theorem**: on `[a, b]` with `a ≤ b`, `f` is of bounded variation if
and only if `f` can be written on `Icc a b` as the difference `g - h` of two jointly monotone
increasing functions on `Icc a b`. -/
theorem isJointBVOn_iff_exists_isJointMonotoneOn_sub {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hab : a ≤ b) :
    IsJointBVOn f a b ↔
      ∃ g h : (Fin n → ℝ) → ℝ,
        IsJointMonotoneOn g (Icc a b) ∧ IsJointMonotoneOn h (Icc a b) ∧
          ∀ x ∈ Icc a b, f x = g x - h x := by
  constructor
  · intro hf
    refine ⟨fun x ↦ totalVariation f a x, fun x ↦ totalVariation f a x - f x,
      isJointMonotoneOn_totalVariation_left hf,
      isJointMonotoneOn_totalVariation_sub hf, fun x _ ↦ by ring⟩
  · rintro ⟨g, h, hg, hh, hfg⟩
    have hbv_g : IsJointBVOn g a b := hg.isJointBVOn hab Subset.rfl
    have hbv_h : IsJointBVOn h a b := hh.isJointBVOn hab Subset.rfl
    exact (hbv_g.sub hbv_h).congr fun x hx ↦ (hfg x hx).symm

end JordanDecomposition

end Papers.arxiv_2505_01300
