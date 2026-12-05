module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marthe Bonamy, Cyril Gavoille, Timothé
   Picavet, Alexandra Wesolek, "Distributed Approximation Algorithms for Minimum Dominating Set
   in Locally Nice Graphs", arXiv:2507.04960, https://arxiv.org/abs/2507.04960. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04960.EulerGenus
import Mathlib.Data.Fin.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-!
# Flag-Map Face Triangulation

This module defines single-chord insertion `flagInsertChord` into any face of degree `≥ 4` of a
`CombinatorialMap.FlagMap`, splitting the face into a triangle (degree `3`) and a face of degree
`d - 1` while preserving the vertex set, connectivity, underlying graph edges, and Euler
characteristic (`ΔV = 0, ΔE = +1, ΔF = +1`). Iterating on the excess face-degree potential
`∑ f, (M.faceDegree f - 3)` yields `exists_triangulated_flagMap`.
-/

namespace Papers.arxiv_2507_04960

open CombinatorialMap CombinatorialMap.FlagMap

public section

/-! ### 1. Face-cycle indexing helpers -/

private lemma facePerm_pow_apply_eq_iterate (M : FlagMap.{0}) (x : M.Fl) (k : ℕ) :
    ((M.facePerm ^ k) x) = (M.facePerm^[k]) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]

private lemma facePerm_pow_minimalPeriod (M : FlagMap.{0}) (x : M.Fl) :
    (M.facePerm ^ M.faceDegree (M.faceOf x)) x = x := by
  rw [facePerm_pow_apply_eq_iterate, M.faceDegree_faceOf_eq_minimalPeriod]
  exact Function.iterate_minimalPeriod

private lemma facePerm_pow_inj (M : FlagMap.{0}) (x : M.Fl) {i j : ℕ}
    (hi : i < M.faceDegree (M.faceOf x)) (hj : j < M.faceDegree (M.faceOf x))
    (heq : (M.facePerm ^ i) x = (M.facePerm ^ j) x) : i = j := by
  rw [facePerm_pow_apply_eq_iterate, facePerm_pow_apply_eq_iterate] at heq
  rw [M.faceDegree_faceOf_eq_minimalPeriod] at hi hj
  exact Function.iterate_injOn_Iio_minimalPeriod hi hj heq

private lemma τ₁_facePerm_pow (M : FlagMap.{0}) (x : M.Fl) (k : ℕ) :
    M.τ₁ ((M.facePerm ^ (k + 1)) x) = M.τ₀ ((M.facePerm ^ k) x) := by
  rw [pow_succ', Equiv.Perm.mul_apply, M.facePerm_def, Equiv.Perm.mul_apply, M.τ₁_apply_apply]

private lemma τ₁_facePerm_zero (M : FlagMap.{0}) (x : M.Fl) :
    M.τ₁ x = M.τ₀ ((M.facePerm ^ (M.faceDegree (M.faceOf x) - 1)) x) := by
  have hpos : 0 < M.faceDegree (M.faceOf x) := M.faceDegree_pos _
  have h1 : M.faceDegree (M.faceOf x) - 1 + 1 = M.faceDegree (M.faceOf x) := by omega
  have h2 := τ₁_facePerm_pow M x (M.faceDegree (M.faceOf x) - 1)
  rw [h1, facePerm_pow_minimalPeriod] at h2
  exact h2

private lemma sameCycle_facePerm_iff_exists_lt (M : FlagMap.{0}) (x y : M.Fl) :
    M.facePerm.SameCycle x y ↔ ∃ k < M.faceDegree (M.faceOf x), (M.facePerm ^ k) x = y := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    have hd : 0 < M.faceDegree (M.faceOf x) := M.faceDegree_pos _
    refine ⟨m % M.faceDegree (M.faceOf x), Nat.mod_lt m hd, ?_⟩
    rw [facePerm_pow_apply_eq_iterate, ← hm, facePerm_pow_apply_eq_iterate,
      M.faceDegree_faceOf_eq_minimalPeriod]
    exact Function.iterate_mod_minimalPeriod_eq (f := M.facePerm) (x := x) (n := m)
  · rintro ⟨k, _, rfl⟩
    exact ⟨(k : ℤ), by simp⟩

private lemma sameCycle_facePerm_τ₀_iff_exists_lt (M : FlagMap.{0}) (x y : M.Fl) :
    M.facePerm.SameCycle (M.τ₀ x) y ↔
      ∃ k < M.faceDegree (M.faceOf x), M.τ₀ ((M.facePerm ^ k) x) = y := by
  constructor
  · intro h
    have h' : M.facePerm.SameCycle x (M.τ₀ y) :=
      M.sameCycle_facePerm_τ₀_iff.mp (by rwa [M.τ₀_apply_apply])
    obtain ⟨k, hk, heq⟩ := (sameCycle_facePerm_iff_exists_lt M x (M.τ₀ y)).mp h'
    exact ⟨k, hk, by rw [heq, M.τ₀_apply_apply]⟩
  · rintro ⟨k, _, rfl⟩
    rw [M.sameCycle_facePerm_τ₀_iff]
    exact ⟨(k : ℤ), by simp⟩

private lemma facePerm_cycles_disj (M : FlagMap.{0}) (x u v : M.Fl)
    (hu : M.facePerm.SameCycle x u) (hv : M.facePerm.SameCycle (M.τ₀ x) v) : u ≠ v := by
  intro heq; subst heq; exact M.not_sameCycle_facePerm_τ₀ x (hu.trans hv.symm)

private lemma τ₁_b₀ (M : FlagMap.{0}) (x : M.Fl) :
    M.τ₁ (M.τ₀ (M.facePerm x)) = (M.facePerm ^ 2) x := by
  rw [pow_two, Equiv.Perm.mul_apply, M.facePerm_def, Equiv.Perm.mul_apply]; rfl

private lemma τ₁_b₁ (M : FlagMap.{0}) (x : M.Fl) :
    M.τ₁ ((M.facePerm ^ 2) x) = M.τ₀ (M.facePerm x) := by
  rw [← τ₁_b₀ M x, M.τ₁_apply_apply]

/-! ### 2. Single-chord insertion across a face of degree `≥ 4` -/

private def chordTau0Fun (M : FlagMap.{0}) : M.Fl ⊕ Fin 4 → M.Fl ⊕ Fin 4
  | Sum.inl y => Sum.inl (M.τ₀ y)
  | Sum.inr 0 => Sum.inr 2 | Sum.inr 1 => Sum.inr 3
  | Sum.inr 2 => Sum.inr 0 | Sum.inr 3 => Sum.inr 1

private def chordTau0 (M : FlagMap.{0}) : Equiv.Perm (M.Fl ⊕ Fin 4) :=
  ⟨chordTau0Fun M, chordTau0Fun M,
    fun | Sum.inl _ => by simp [chordTau0Fun] | Sum.inr i => by fin_cases i <;> rfl,
    fun | Sum.inl _ => by simp [chordTau0Fun] | Sum.inr i => by fin_cases i <;> rfl⟩

private def chordTau2Fun (M : FlagMap.{0}) : M.Fl ⊕ Fin 4 → M.Fl ⊕ Fin 4
  | Sum.inl y => Sum.inl (M.τ₂ y)
  | Sum.inr 0 => Sum.inr 1 | Sum.inr 1 => Sum.inr 0
  | Sum.inr 2 => Sum.inr 3 | Sum.inr 3 => Sum.inr 2

private def chordTau2 (M : FlagMap.{0}) : Equiv.Perm (M.Fl ⊕ Fin 4) :=
  ⟨chordTau2Fun M, chordTau2Fun M,
    fun | Sum.inl _ => by simp [chordTau2Fun] | Sum.inr i => by fin_cases i <;> rfl,
    fun | Sum.inl _ => by simp [chordTau2Fun] | Sum.inr i => by fin_cases i <;> rfl⟩

private def chordTau1Fun (M : FlagMap.{0}) (x : M.Fl) : M.Fl ⊕ Fin 4 → M.Fl ⊕ Fin 4
  | Sum.inl y =>
      if y = x then Sum.inr 0
      else if y = M.τ₁ x then Sum.inr 1
      else if y = M.τ₀ (M.facePerm x) then Sum.inr 2
      else if y = (M.facePerm ^ 2) x then Sum.inr 3
      else Sum.inl (M.τ₁ y)
  | Sum.inr 0 => Sum.inl x
  | Sum.inr 1 => Sum.inl (M.τ₁ x)
  | Sum.inr 2 => Sum.inl (M.τ₀ (M.facePerm x))
  | Sum.inr 3 => Sum.inl ((M.facePerm ^ 2) x)

private lemma chord_four_distinct (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) :
    x ≠ M.τ₁ x ∧ x ≠ M.τ₀ (M.facePerm x) ∧ x ≠ (M.facePerm ^ 2) x ∧
      M.τ₁ x ≠ M.τ₀ (M.facePerm x) ∧ M.τ₁ x ≠ (M.facePerm ^ 2) x ∧
      M.τ₀ (M.facePerm x) ≠ (M.facePerm ^ 2) x := by
  have ha0b1 : x ≠ (M.facePerm ^ 2) x := by
    intro h
    have h02 := facePerm_pow_inj M x (i := 0) (j := 2) (by omega) (by omega) (by simpa using h)
    omega
  have ha1_sc : M.facePerm.SameCycle (M.τ₀ x) (M.τ₁ x) := by
    rw [sameCycle_facePerm_τ₀_iff_exists_lt]
    exact ⟨M.faceDegree (M.faceOf x) - 1, by omega, (τ₁_facePerm_zero M x).symm⟩
  have hb0_sc : M.facePerm.SameCycle (M.τ₀ x) (M.τ₀ (M.facePerm x)) := by
    rw [sameCycle_facePerm_τ₀_iff_exists_lt]
    exact ⟨1, by omega, by simp⟩
  have ha0_sc : M.facePerm.SameCycle x x := Equiv.Perm.SameCycle.refl _ _
  have hb1_sc : M.facePerm.SameCycle x ((M.facePerm ^ 2) x) := ⟨2, by simp⟩
  refine ⟨facePerm_cycles_disj M x _ _ ha0_sc ha1_sc,
    facePerm_cycles_disj M x _ _ ha0_sc hb0_sc, ha0b1, ?_,
    (facePerm_cycles_disj M x _ _ hb1_sc ha1_sc).symm,
    (facePerm_cycles_disj M x _ _ hb1_sc hb0_sc).symm⟩
  intro h
  have := congrArg M.τ₁ h
  rw [M.τ₁_apply_apply, τ₁_b₀] at this
  exact ha0b1 this

private lemma chordTau1Fun_involutive (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) :
    Function.Involutive (chordTau1Fun M x) := by
  have ⟨h01, h02, h03, h12, h13, h23⟩ := chord_four_distinct M x hdeg
  rintro (y | i)
  · simp only [chordTau1Fun]
    split_ifs with h1 h2 h3 h4
    · subst h1; rfl
    · subst h2; rfl
    · subst h3; rfl
    · subst h4; rfl
    · have hn1 : M.τ₁ y ≠ x := fun h => h2 (by rw [← h, M.τ₁_apply_apply])
      have hn2 : M.τ₁ y ≠ M.τ₁ x := fun h => h1 (M.τ₁.injective h)
      have hn3 : M.τ₁ y ≠ M.τ₀ (M.facePerm x) := fun h =>
        h4 (by rw [← τ₁_b₀, ← h, M.τ₁_apply_apply])
      have hn4 : M.τ₁ y ≠ (M.facePerm ^ 2) x := fun h =>
        h3 (by rw [← τ₁_b₁, ← h, M.τ₁_apply_apply])
      simp [hn1, hn2, hn3, hn4]
  · fin_cases i
    · simp [chordTau1Fun]
    · simp [chordTau1Fun, h01.symm]
    · simp [chordTau1Fun, h02.symm, h12.symm]
    · simp [chordTau1Fun, h03.symm, h13.symm, h23.symm]

private def chordTau1 (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) : Equiv.Perm (M.Fl ⊕ Fin 4) :=
  (chordTau1Fun_involutive M x hdeg).toPerm (chordTau1Fun M x)

private def chordVertProj (M : FlagMap.{0}) (x : M.Fl) : M.Fl ⊕ Fin 4 → M.Fl
  | Sum.inl y => y
  | Sum.inr 0 => M.τ₂ x
  | Sum.inr 1 => M.τ₂ (M.τ₁ x)
  | Sum.inr 2 => M.τ₂ (M.τ₀ (M.facePerm x))
  | Sum.inr 3 => M.τ₂ ((M.facePerm ^ 2) x)

private lemma chordVertProj_step (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) (z : M.Fl ⊕ Fin 4) :
    M.vertPerm.SameCycle (chordVertProj M x z)
      (chordVertProj M x ((chordTau1 M x hdeg * chordTau2 M) z)) := by
  rcases z with y | i
  · change M.vertPerm.SameCycle y (chordVertProj M x (chordTau1Fun M x (Sum.inl (M.τ₂ y))))
    simp only [chordTau1Fun]
    split_ifs with h1 h2 h3 h4
    · simp only [chordVertProj, ← h1, M.τ₂_apply_apply]; exact Equiv.Perm.SameCycle.refl _ _
    · simp only [chordVertProj, ← h2, M.τ₂_apply_apply]; exact Equiv.Perm.SameCycle.refl _ _
    · simp only [chordVertProj, ← h3, M.τ₂_apply_apply]; exact Equiv.Perm.SameCycle.refl _ _
    · simp only [chordVertProj, ← h4, M.τ₂_apply_apply]; exact Equiv.Perm.SameCycle.refl _ _
    · simp only [chordVertProj]
      exact ⟨1, by simp [M.vertPerm_def]⟩
  · fin_cases i
    · change M.vertPerm.SameCycle (M.τ₂ x) (M.τ₁ x)
      exact ⟨1, by simp [M.vertPerm_def]⟩
    · change M.vertPerm.SameCycle (M.τ₂ (M.τ₁ x)) x
      exact ⟨1, by simp [M.vertPerm_def]⟩
    · change M.vertPerm.SameCycle (M.τ₂ (M.τ₀ (M.facePerm x))) ((M.facePerm ^ 2) x)
      exact ⟨1, by simp [M.vertPerm_def, τ₁_b₀]⟩
    · change M.vertPerm.SameCycle (M.τ₂ ((M.facePerm ^ 2) x)) (M.τ₀ (M.facePerm x))
      exact ⟨1, by simp [M.vertPerm_def, τ₁_b₁]⟩

private lemma chordVertProj_τ₂ (M : FlagMap.{0}) (x : M.Fl) (z : M.Fl ⊕ Fin 4) :
    M.vertPerm.SameCycle (M.τ₂ (chordVertProj M x z))
      (chordVertProj M x (chordTau2 M z)) := by
  rcases z with y | i
  · exact Equiv.Perm.SameCycle.refl _ _
  · fin_cases i
    · change M.vertPerm.SameCycle (M.τ₂ (M.τ₂ x)) (M.τ₂ (M.τ₁ x))
      rw [M.τ₂_apply_apply]
      exact (Equiv.Perm.SameCycle.symm ⟨1, by simp [M.vertPerm_def]⟩)
    · change M.vertPerm.SameCycle (M.τ₂ (M.τ₂ (M.τ₁ x))) (M.τ₂ x)
      rw [M.τ₂_apply_apply]
      exact (Equiv.Perm.SameCycle.symm ⟨1, by simp [M.vertPerm_def]⟩)
    · change M.vertPerm.SameCycle (M.τ₂ (M.τ₂ (M.τ₀ (M.facePerm x))))
        (M.τ₂ ((M.facePerm ^ 2) x))
      rw [M.τ₂_apply_apply]
      exact (Equiv.Perm.SameCycle.symm ⟨1, by simp [M.vertPerm_def, τ₁_b₁]⟩)
    · change M.vertPerm.SameCycle (M.τ₂ (M.τ₂ ((M.facePerm ^ 2) x)))
        (M.τ₂ (M.τ₀ (M.facePerm x)))
      rw [M.τ₂_apply_apply]
      exact (Equiv.Perm.SameCycle.symm ⟨1, by simp [M.vertPerm_def, τ₁_b₀]⟩)

/-! ### 3. Face-zone classifier and its characterizations -/

private def chordFaceZone (M : FlagMap.{0}) (x : M.Fl) : M.Fl ⊕ Fin 4 → Fin 5
  | Sum.inl y =>
      if y = x ∨ y = M.facePerm x then 0
      else if y = M.τ₀ x ∨ y = M.τ₀ (M.facePerm x) then 1
      else if M.facePerm.SameCycle x y then 2
      else if M.facePerm.SameCycle (M.τ₀ x) y then 3
      else 4
  | Sum.inr 0 => 1
  | Sum.inr 1 => 2
  | Sum.inr 2 => 0
  | Sum.inr 3 => 3

private lemma chordFaceZone_inl_zero_iff (M : FlagMap.{0}) (x y : M.Fl) :
    chordFaceZone M x (Sum.inl y) = 0 ↔ y = x ∨ y = M.facePerm x := by
  simp only [chordFaceZone]
  split_ifs with h0 h1 h2 h3 <;> simp [h0]

private lemma chordFaceZone_inl_one_iff (M : FlagMap.{0}) (x y : M.Fl) :
    chordFaceZone M x (Sum.inl y) = 1 ↔ y = M.τ₀ x ∨ y = M.τ₀ (M.facePerm x) := by
  have hdisj : ¬ ((y = x ∨ y = M.facePerm x) ∧ (y = M.τ₀ x ∨ y = M.τ₀ (M.facePerm x))) := by
    rintro ⟨h0, h1⟩
    have hsc0 : M.facePerm.SameCycle x y := by
      rcases h0 with rfl | rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, by simp⟩
    have hsc1 : M.facePerm.SameCycle (M.τ₀ x) y := by
      rcases h1 with rfl | rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact M.sameCycle_facePerm_τ₀_iff.mpr ⟨1, by simp⟩
    exact M.not_sameCycle_facePerm_τ₀ x (hsc0.trans hsc1.symm)
  simp only [chordFaceZone]
  split_ifs with h0 h1 h2 h3
  · exact iff_of_false (by decide) (fun hy => hdisj ⟨h0, hy⟩)
  · exact iff_of_true rfl h1
  · exact iff_of_false (by decide) h1
  · exact iff_of_false (by decide) h1
  · exact iff_of_false (by decide) h1

private lemma chordFaceZone_inl_two_iff (M : FlagMap.{0}) (x y : M.Fl) :
    chordFaceZone M x (Sum.inl y) = 2 ↔
      M.facePerm.SameCycle x y ∧ ¬ (y = x ∨ y = M.facePerm x) := by
  simp only [chordFaceZone]
  split_ifs with h0 h1 h2 h3
  · exact iff_of_false (by decide) (fun h => h.2 h0)
  · constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨hsc, _⟩
      have hsc1 : M.facePerm.SameCycle (M.τ₀ x) y := by
        rcases h1 with rfl | rfl
        · exact Equiv.Perm.SameCycle.refl _ _
        · exact M.sameCycle_facePerm_τ₀_iff.mpr ⟨1, by simp⟩
      exact absurd (hsc.trans hsc1.symm) (M.not_sameCycle_facePerm_τ₀ x)
  · exact iff_of_true rfl ⟨h2, h0⟩
  · exact iff_of_false (by decide) (fun h => h2 h.1)
  · exact iff_of_false (by decide) (fun h => h2 h.1)

private lemma chordFaceZone_inl_three_iff (M : FlagMap.{0}) (x y : M.Fl) :
    chordFaceZone M x (Sum.inl y) = 3 ↔
      M.facePerm.SameCycle (M.τ₀ x) y ∧ ¬ (y = M.τ₀ x ∨ y = M.τ₀ (M.facePerm x)) := by
  simp only [chordFaceZone]
  split_ifs with h0 h1 h2 h3
  · constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨hsc, _⟩
      have hsc0 : M.facePerm.SameCycle x y := by
        rcases h0 with rfl | rfl
        · exact Equiv.Perm.SameCycle.refl _ _
        · exact ⟨1, by simp⟩
      exact absurd (hsc0.trans hsc.symm) (M.not_sameCycle_facePerm_τ₀ x)
  · exact iff_of_false (by decide) (fun h => h.2 h1)
  · exact iff_of_false (by decide) (fun h => M.not_sameCycle_facePerm_τ₀ x (h2.trans h.1.symm))
  · exact iff_of_true rfl ⟨h3, h1⟩
  · exact iff_of_false (by decide) (fun h => h3 h.1)

private lemma chordFaceZone_inl_four_iff (M : FlagMap.{0}) (x y : M.Fl) :
    chordFaceZone M x (Sum.inl y) = 4 ↔ M.faceOf y ≠ M.faceOf x := by
  have hiff : M.faceOf y = M.faceOf x ↔
      M.facePerm.SameCycle x y ∨ M.facePerm.SameCycle (M.τ₀ x) y := by
    rw [eq_comm, M.faceOf_eq_faceOf_iff]
  simp only [chordFaceZone, ne_eq, hiff, not_or]
  split_ifs with h0 h1 h2 h3
  · have hsc : M.facePerm.SameCycle x y := by
      rcases h0 with rfl | rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, by simp⟩
    exact iff_of_false (by decide) (fun h => h.1 hsc)
  · have hsc : M.facePerm.SameCycle (M.τ₀ x) y := by
      rcases h1 with rfl | rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact M.sameCycle_facePerm_τ₀_iff.mpr ⟨1, by simp⟩
    exact iff_of_false (by decide) (fun h => h.2 hsc)
  · exact iff_of_false (by decide) (fun h => h.1 h2)
  · exact iff_of_false (by decide) (fun h => h.2 h3)
  · exact iff_of_true rfl ⟨h2, h3⟩

private lemma chordFaceStep_other (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) {w : M.Fl} (hw : M.faceOf w ≠ M.faceOf x) :
    (chordTau1 M x hdeg * chordTau0 M) (Sum.inl w) = Sum.inl (M.facePerm w) := by
  have hw0 : M.faceOf (M.τ₀ w) ≠ M.faceOf x := by rwa [M.faceOf_τ₀]
  change chordTau1Fun M x (Sum.inl (M.τ₀ w)) = Sum.inl (M.facePerm w)
  have h1 : M.τ₀ w ≠ x := fun h => hw0 (by rw [h])
  have h2 : M.τ₀ w ≠ M.τ₁ x := fun h => hw0 (by rw [h, M.faceOf_τ₁])
  have h3 : M.τ₀ w ≠ M.τ₀ (M.facePerm x) := fun h =>
    hw0 (by rw [h, M.faceOf_τ₀, M.faceOf_facePerm])
  have h4 : M.τ₀ w ≠ (M.facePerm ^ 2) x := fun h =>
    hw0 (by rw [h, pow_two, Equiv.Perm.mul_apply, M.faceOf_facePerm, M.faceOf_facePerm])
  simp only [chordTau1Fun, h1, h2, h3, h4, ↓reduceIte]
  rfl

private lemma chordFacePow_other (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) (k : ℕ) {w : M.Fl} (hw : M.faceOf w ≠ M.faceOf x) :
    ((chordTau1 M x hdeg * chordTau0 M) ^ k) (Sum.inl w) = Sum.inl ((M.facePerm ^ k) w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    have hwf : M.faceOf ((M.facePerm ^ k) w) ≠ M.faceOf x := by
      intro h
      exact hw ((M.faceOf_eq_faceOf_iff.mpr (Or.inl ⟨(k : ℤ), by simp⟩)).trans h)
    exact chordFaceStep_other M x hdeg hwf

private lemma fin5_cases (c : Fin 5) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by
  fin_cases c <;> simp

private lemma chordFaceZone_step (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) (z : M.Fl ⊕ Fin 4) :
    chordFaceZone M x ((chordTau1 M x hdeg * chordTau0 M) z) = chordFaceZone M x z := by
  set d := M.faceDegree (M.faceOf x)
  have ⟨h01, h02, h03, h12, h13, h23⟩ := chord_four_distinct M x hdeg
  have hsc_x : M.facePerm.SameCycle x x := Equiv.Perm.SameCycle.refl _ _
  have hsc_fx : M.facePerm.SameCycle x (M.facePerm x) := ⟨1, by simp⟩
  have hsc_f2x : M.facePerm.SameCycle x ((M.facePerm ^ 2) x) := ⟨2, by simp⟩
  have hsc_tx : M.facePerm.SameCycle (M.τ₀ x) (M.τ₀ x) := Equiv.Perm.SameCycle.refl _ _
  have hsc_tfx : M.facePerm.SameCycle (M.τ₀ x) (M.τ₀ (M.facePerm x)) := by
    rw [sameCycle_facePerm_τ₀_iff_exists_lt]; exact ⟨1, by omega, by simp⟩
  have hsc_t1x : M.facePerm.SameCycle (M.τ₀ x) (M.τ₁ x) := by
    rw [sameCycle_facePerm_τ₀_iff_exists_lt]; exact ⟨d - 1, by omega, (τ₁_facePerm_zero M x).symm⟩
  have hne_tx_t1x : M.τ₀ x ≠ M.τ₁ x := by
    intro h
    have h' : M.τ₀ x = M.τ₀ ((M.facePerm ^ (d - 1)) x) := by rwa [← τ₁_facePerm_zero M x]
    have h0 := facePerm_pow_inj M x (i := 0) (j := d - 1) (by omega) (by omega)
      (by simpa [pow_zero] using M.τ₀.injective h')
    omega
  have hne_tx_tfx : M.τ₀ x ≠ M.τ₀ (M.facePerm x) := fun h =>
    have h01' := facePerm_pow_inj M x (i := 0) (j := 1) (by omega) (by omega)
      (by simpa [pow_one] using M.τ₀.injective h)
    by omega
  have hne_fx_x : M.facePerm x ≠ x := fun h =>
    have h10 := facePerm_pow_inj M x (i := 1) (j := 0) (by omega) (by omega)
      (by simpa [pow_one] using h)
    by omega
  have hne_fx_f2x : M.facePerm x ≠ (M.facePerm ^ 2) x := fun h =>
    have h12' := facePerm_pow_inj M x (i := 1) (j := 2) (by omega) (by omega)
      (by simpa [pow_one] using h)
    by omega
  rcases z with y | i
  · rcases fin5_cases (chordFaceZone M x (Sum.inl y)) with hcz | hcz | hcz | hcz | hcz
    · rw [hcz]
      rw [chordFaceZone_inl_zero_iff] at hcz
      rcases hcz with hy | hy
      · rw [hy]
        have hstep : (chordTau1 M x hdeg * chordTau0 M) (Sum.inl x) = Sum.inl (M.facePerm x) := by
          change chordTau1Fun M x (Sum.inl (M.τ₀ x)) = Sum.inl (M.facePerm x)
          have h4 : M.τ₀ x ≠ (M.facePerm ^ 2) x :=
            (facePerm_cycles_disj M x _ _ hsc_f2x hsc_tx).symm
          simp only [chordTau1Fun, M.τ₀_ne x, hne_tx_t1x, hne_tx_tfx, h4, ↓reduceIte]
          rfl
        rw [hstep, chordFaceZone_inl_zero_iff]; exact Or.inr rfl
      · rw [hy]
        have hstep : (chordTau1 M x hdeg * chordTau0 M) (Sum.inl (M.facePerm x)) = Sum.inr 2 := by
          change chordTau1Fun M x (Sum.inl (M.τ₀ (M.facePerm x))) = Sum.inr 2
          simp only [chordTau1Fun, h02.symm, h12.symm, ↓reduceIte]
        rw [hstep]; rfl
    · rw [hcz]
      rw [chordFaceZone_inl_one_iff] at hcz
      rcases hcz with rfl | rfl
      · have hstep : (chordTau1 M x hdeg * chordTau0 M) (Sum.inl (M.τ₀ x)) = Sum.inr 0 := by
          change chordTau1Fun M x (Sum.inl (M.τ₀ (M.τ₀ x))) = Sum.inr 0
          simp only [M.τ₀_apply_apply, chordTau1Fun, ↓reduceIte]
        rw [hstep]; rfl
      · have hstep : (chordTau1 M x hdeg * chordTau0 M) (Sum.inl (M.τ₀ (M.facePerm x))) =
            Sum.inl (M.τ₀ x) := by
          change chordTau1Fun M x (Sum.inl (M.τ₀ (M.τ₀ (M.facePerm x)))) = Sum.inl (M.τ₀ x)
          have h2 : M.facePerm x ≠ M.τ₁ x := facePerm_cycles_disj M x _ _ hsc_fx hsc_t1x
          have h3 : M.facePerm x ≠ M.τ₀ (M.facePerm x) :=
            facePerm_cycles_disj M x _ _ hsc_fx hsc_tfx
          have hfp : M.τ₁ (M.facePerm x) = M.τ₀ x := by
            rw [M.facePerm_def, Equiv.Perm.mul_apply, M.τ₁_apply_apply]
          simp only [M.τ₀_apply_apply, chordTau1Fun, hne_fx_x, h2, h3, hne_fx_f2x, ↓reduceIte, hfp]
        rw [hstep, chordFaceZone_inl_one_iff]; exact Or.inl rfl
    · rw [hcz]
      obtain ⟨hsc, hnot0⟩ := (chordFaceZone_inl_two_iff M x y).mp hcz
      obtain ⟨k, hk, rfl⟩ := (sameCycle_facePerm_iff_exists_lt M x y).mp hsc
      have hk2 : 2 ≤ k := by
        by_contra hlt; push Not at hlt; interval_cases k
        · exact hnot0 (Or.inl (by simp))
        · exact hnot0 (Or.inr (by simp))
      by_cases hkd : k = d - 1
      · subst hkd
        have hstep : (chordTau1 M x hdeg * chordTau0 M) (Sum.inl ((M.facePerm ^ (d - 1)) x)) =
            Sum.inr 1 := by
          change chordTau1Fun M x (Sum.inl (M.τ₀ ((M.facePerm ^ (d - 1)) x))) = Sum.inr 1
          rw [← τ₁_facePerm_zero M x]
          simp only [chordTau1Fun, h01.symm, ↓reduceIte]
        rw [hstep]; rfl
      · have hstep : (chordTau1 M x hdeg * chordTau0 M) (Sum.inl ((M.facePerm ^ k) x)) =
            Sum.inl ((M.facePerm ^ (k + 1)) x) := by
          change chordTau1Fun M x (Sum.inl (M.τ₀ ((M.facePerm ^ k) x))) = _
          have hsc_k : M.facePerm.SameCycle (M.τ₀ x) (M.τ₀ ((M.facePerm ^ k) x)) := by
            rw [sameCycle_facePerm_τ₀_iff_exists_lt]; exact ⟨k, hk, rfl⟩
          have h1 : M.τ₀ ((M.facePerm ^ k) x) ≠ x := (facePerm_cycles_disj M x _ _ hsc_x hsc_k).symm
          have h2 : M.τ₀ ((M.facePerm ^ k) x) ≠ M.τ₁ x := by
            intro h; rw [τ₁_facePerm_zero M x] at h
            exact hkd (facePerm_pow_inj M x hk (by omega) (M.τ₀.injective h))
          have h3 : M.τ₀ ((M.facePerm ^ k) x) ≠ M.τ₀ (M.facePerm x) := by
            intro h
            have h' : (M.facePerm ^ k) x = (M.facePerm ^ 1) x := by
              rw [pow_one]; exact M.τ₀.injective h
            have hk1 := facePerm_pow_inj M x hk (by omega) h'
            omega
          have h4 : M.τ₀ ((M.facePerm ^ k) x) ≠ (M.facePerm ^ 2) x :=
            (facePerm_cycles_disj M x _ _ hsc_f2x hsc_k).symm
          simp only [chordTau1Fun, h1, h2, h3, h4, ↓reduceIte]
          congr 1
          rw [pow_succ', Equiv.Perm.mul_apply]; rfl
        rw [hstep, chordFaceZone_inl_two_iff]
        refine ⟨⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩, ?_⟩
        rintro (h | h)
        · have hk0 := facePerm_pow_inj M x (i := k + 1) (j := 0) (by omega) (by omega)
            (by simpa [pow_zero] using h)
          omega
        · have hk1 := facePerm_pow_inj M x (i := k + 1) (j := 1) (by omega) (by omega)
            (by simpa [pow_one] using h)
          omega
    · rw [hcz]
      obtain ⟨hsc, hnot1⟩ := (chordFaceZone_inl_three_iff M x y).mp hcz
      obtain ⟨k, hk, rfl⟩ := (sameCycle_facePerm_τ₀_iff_exists_lt M x y).mp hsc
      have hk2 : 2 ≤ k := by
        by_contra hlt; push Not at hlt; interval_cases k
        · exact hnot1 (Or.inl (by simp))
        · exact hnot1 (Or.inr (by simp))
      by_cases hk_eq2 : k = 2
      · subst hk_eq2
        have hstep : (chordTau1 M x hdeg * chordTau0 M) (Sum.inl (M.τ₀ ((M.facePerm ^ 2) x))) =
            Sum.inr 3 := by
          change chordTau1Fun M x (Sum.inl (M.τ₀ (M.τ₀ ((M.facePerm ^ 2) x)))) = Sum.inr 3
          simp only [M.τ₀_apply_apply, chordTau1Fun, h03.symm, h13.symm, h23.symm, ↓reduceIte]
        rw [hstep]; rfl
      · have hstep : (chordTau1 M x hdeg * chordTau0 M) (Sum.inl (M.τ₀ ((M.facePerm ^ k) x))) =
            Sum.inl (M.τ₀ ((M.facePerm ^ (k - 1)) x)) := by
          change chordTau1Fun M x (Sum.inl (M.τ₀ (M.τ₀ ((M.facePerm ^ k) x)))) = _
          have hsc_k : M.facePerm.SameCycle x ((M.facePerm ^ k) x) := ⟨(k : ℤ), by simp⟩
          have h1 : (M.facePerm ^ k) x ≠ x := by
            intro h
            have h' : (M.facePerm ^ k) x = (M.facePerm ^ 0) x := by simpa [pow_zero] using h
            have hk0 := facePerm_pow_inj M x hk (by omega) h'
            omega
          have h2 : (M.facePerm ^ k) x ≠ M.τ₁ x := facePerm_cycles_disj M x _ _ hsc_k hsc_t1x
          have h3 : (M.facePerm ^ k) x ≠ M.τ₀ (M.facePerm x) :=
            facePerm_cycles_disj M x _ _ hsc_k hsc_tfx
          have h4 : (M.facePerm ^ k) x ≠ (M.facePerm ^ 2) x := fun h =>
            hk_eq2 (facePerm_pow_inj M x hk (by omega) h)
          have ht1 : M.τ₁ ((M.facePerm ^ k) x) = M.τ₀ ((M.facePerm ^ (k - 1)) x) := by
            have h' := τ₁_facePerm_pow M x (k - 1)
            rwa [show k - 1 + 1 = k by omega] at h'
          simp only [M.τ₀_apply_apply, chordTau1Fun, h1, h2, h3, h4, ↓reduceIte, ht1]
        rw [hstep, chordFaceZone_inl_three_iff]
        refine ⟨by rw [sameCycle_facePerm_τ₀_iff_exists_lt]; exact ⟨k - 1, by omega, rfl⟩, ?_⟩
        rintro (h | h)
        · have hk0 := facePerm_pow_inj M x (i := k - 1) (j := 0) (by omega) (by omega)
            (by simpa [pow_zero] using M.τ₀.injective h)
          omega
        · have hk1 := facePerm_pow_inj M x (i := k - 1) (j := 1) (by omega) (by omega)
            (by simpa [pow_one] using M.τ₀.injective h)
          omega
    · rw [hcz]
      rw [chordFaceZone_inl_four_iff] at hcz
      rw [chordFaceStep_other M x hdeg hcz, chordFaceZone_inl_four_iff, M.faceOf_facePerm]
      exact hcz
  · fin_cases i
    · change chordFaceZone M x (Sum.inl (M.τ₀ (M.facePerm x))) = 1
      rw [chordFaceZone_inl_one_iff]; exact Or.inr rfl
    · change chordFaceZone M x (Sum.inl ((M.facePerm ^ 2) x)) = 2
      rw [chordFaceZone_inl_two_iff]
      refine ⟨hsc_f2x, ?_⟩
      rintro (h | h)
      · exact h03 h.symm
      · exact hne_fx_f2x h.symm
    · change chordFaceZone M x (Sum.inl x) = 0
      rw [chordFaceZone_inl_zero_iff]; exact Or.inl rfl
    · change chordFaceZone M x (Sum.inl (M.τ₁ x)) = 3
      rw [chordFaceZone_inl_three_iff]
      refine ⟨hsc_t1x, ?_⟩
      rintro (h | h)
      · exact hne_tx_t1x h.symm
      · exact h12 h

private lemma chordFaceZone_τ₀ (M : FlagMap.{0}) (x : M.Fl) (z : M.Fl ⊕ Fin 4) :
    chordFaceZone M x (chordTau0 M z) =
      match chordFaceZone M x z with
      | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 4 := by
  rcases z with y | i
  · change chordFaceZone M x (Sum.inl (M.τ₀ y)) = _
    rcases fin5_cases (chordFaceZone M x (Sum.inl y)) with hcz | hcz | hcz | hcz | hcz
    · rw [hcz]
      rw [chordFaceZone_inl_zero_iff] at hcz
      change chordFaceZone M x (Sum.inl (M.τ₀ y)) = 1
      rw [chordFaceZone_inl_one_iff]
      rcases hcz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rw [hcz]
      rw [chordFaceZone_inl_one_iff] at hcz
      change chordFaceZone M x (Sum.inl (M.τ₀ y)) = 0
      rw [chordFaceZone_inl_zero_iff]
      rcases hcz with rfl | rfl
      · exact Or.inl (M.τ₀_apply_apply _)
      · exact Or.inr (M.τ₀_apply_apply _)
    · rw [hcz]
      obtain ⟨hsc, hnot0⟩ := (chordFaceZone_inl_two_iff M x y).mp hcz
      change chordFaceZone M x (Sum.inl (M.τ₀ y)) = 3
      rw [chordFaceZone_inl_three_iff]
      refine ⟨M.sameCycle_facePerm_τ₀_iff.mpr hsc, ?_⟩
      rintro (h | h)
      · exact hnot0 (Or.inl (M.τ₀.injective h))
      · exact hnot0 (Or.inr (M.τ₀.injective h))
    · rw [hcz]
      obtain ⟨hsc, hnot1⟩ := (chordFaceZone_inl_three_iff M x y).mp hcz
      change chordFaceZone M x (Sum.inl (M.τ₀ y)) = 2
      rw [chordFaceZone_inl_two_iff]
      refine ⟨M.sameCycle_facePerm_τ₀_iff.mp (by rwa [M.τ₀_apply_apply]), ?_⟩
      rintro (h | h)
      · exact hnot1 (Or.inl (by rw [← h, M.τ₀_apply_apply]))
      · exact hnot1 (Or.inr (by rw [← h, M.τ₀_apply_apply]))
    · rw [hcz]
      rw [chordFaceZone_inl_four_iff] at hcz
      change chordFaceZone M x (Sum.inl (M.τ₀ y)) = 4
      rw [chordFaceZone_inl_four_iff, M.faceOf_τ₀]
      exact hcz
  · fin_cases i <;> rfl

/-! ### 4. `flagInsertChord` definition and invariants -/

private lemma chordTau0_pm (M : FlagMap.{0}) : TauCeti.IsPerfectMatching (chordTau0 M) :=
  TauCeti.isPerfectMatching_iff.mpr ⟨(chordTau0 M).left_inv, by
    rintro (y | i)
    · exact Sum.inl_injective.ne (M.τ₀_ne y)
    · fin_cases i <;> simp [chordTau0, chordTau0Fun]⟩

private lemma chordTau1_pm (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) : TauCeti.IsPerfectMatching (chordTau1 M x hdeg) :=
  TauCeti.isPerfectMatching_iff.mpr ⟨chordTau1Fun_involutive M x hdeg, by
    rintro (y | i)
    · change chordTau1Fun M x (Sum.inl y) ≠ Sum.inl y
      simp only [chordTau1Fun]
      split_ifs
      · exact Sum.inr_ne_inl
      · exact Sum.inr_ne_inl
      · exact Sum.inr_ne_inl
      · exact Sum.inr_ne_inl
      · exact Sum.inl_injective.ne (M.τ₁_ne y)
    · fin_cases i <;> exact Sum.inl_ne_inr⟩

private lemma chordTau2_pm (M : FlagMap.{0}) : TauCeti.IsPerfectMatching (chordTau2 M) :=
  TauCeti.isPerfectMatching_iff.mpr ⟨(chordTau2 M).left_inv, by
    rintro (y | i)
    · exact Sum.inl_injective.ne (M.τ₂_ne y)
    · fin_cases i <;> simp [chordTau2, chordTau2Fun]⟩

/-- Insert a chord edge across a face of degree `≥ 4` of a `FlagMap.{0}`, splitting the face
into a triangle and a face of degree `d - 1`. -/
private def flagInsertChord (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) : FlagMap.{0} where
  Fl := M.Fl ⊕ Fin 4
  fintypeFl := inferInstance
  decidableEqFl := inferInstance
  τ₀ := chordTau0 M
  τ₁ := chordTau1 M x hdeg
  τ₂ := chordTau2 M
  isPerfectMatching_τ₀ := chordTau0_pm M
  isPerfectMatching_τ₁ := chordTau1_pm M x hdeg
  isPerfectMatching_τ₂ := chordTau2_pm M
  τ₀_mul_τ₂ := by
    ext (y | i)
    · simp [chordTau0, chordTau2, chordTau0Fun, chordTau2Fun, M.τ₀_τ₂_apply]
    · fin_cases i <;> rfl
  τ₀_ne_τ₂ := by
    rintro (y | i)
    · exact Sum.inl_injective.ne (M.τ₀_ne_τ₂ y)
    · fin_cases i <;> simp [chordTau0, chordTau2, chordTau0Fun, chordTau2Fun]
  vert_no_refl := fun z n h =>
    ((chordTau1_pm M x hdeg).not_sameCycle_self_apply (chordTau2_pm M) z
      (Equiv.Perm.SameCycle.symm ⟨(n : ℤ), by simpa using h⟩)).elim
  face_no_refl := fun z n h =>
    ((chordTau1_pm M x hdeg).not_sameCycle_self_apply (chordTau0_pm M) z
      (Equiv.Perm.SameCycle.symm ⟨(n : ℤ), by simpa using h⟩)).elim

/-- Canonical equivalence `(flagInsertChord M x hdeg).Fl ≃ M.Fl ⊕ Fin 4`. -/
private def chordFlEquiv (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) :
    (flagInsertChord M x hdeg).Fl ≃ M.Fl ⊕ Fin 4 :=
  Equiv.refl _

/-- Vertex bijection between `flagInsertChord M x hdeg` and `M`. -/
private def flagInsertChordVertexEquiv (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) :
    (flagInsertChord M x hdeg).Vertex ≃ M.Vertex where
  toFun := Quotient.lift (fun z : (flagInsertChord M x hdeg).Fl =>
      M.vertexOf (chordVertProj M x (chordFlEquiv M x hdeg z))) (by
    intro z₁ z₂ hrel
    have hpow : ∀ (k : ℕ) (w : (flagInsertChord M x hdeg).Fl),
        M.vertPerm.SameCycle (chordVertProj M x (chordFlEquiv M x hdeg w))
          (chordVertProj M x (chordFlEquiv M x hdeg
            (((flagInsertChord M x hdeg).vertPerm ^ k) w))) := by
      intro k
      induction k with
      | zero => intro w; exact Equiv.Perm.SameCycle.refl _ _
      | succ k ih =>
        intro w
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (ih w).trans (chordVertProj_step M x hdeg _)
    have hsc : ∀ w₁ w₂ : (flagInsertChord M x hdeg).Fl,
        (flagInsertChord M x hdeg).vertPerm.SameCycle w₁ w₂ →
        M.vertPerm.SameCycle (chordVertProj M x (chordFlEquiv M x hdeg w₁))
          (chordVertProj M x (chordFlEquiv M x hdeg w₂)) := by
      intro w₁ w₂ h
      obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
      exact hpow k w₁
    have hrel' : (flagInsertChord M x hdeg).vertexOf z₁ =
        (flagInsertChord M x hdeg).vertexOf z₂ := Quotient.sound hrel
    rw [FlagMap.vertexOf_eq_vertexOf_iff] at hrel'
    rw [FlagMap.vertexOf_eq_vertexOf_iff]
    rcases hrel' with h | h
    · exact Or.inl (hsc _ _ h)
    · exact Or.inr ((chordVertProj_τ₂ M x (chordFlEquiv M x hdeg z₁)).trans (hsc _ _ h)))
  invFun := Quotient.lift (fun y =>
      (flagInsertChord M x hdeg).vertexOf ((chordFlEquiv M x hdeg).symm (Sum.inl y))) (by
    intro y₁ y₂ hrel
    let e := (chordFlEquiv M x hdeg).symm
    have hstep : ∀ y : M.Fl,
        (flagInsertChord M x hdeg).vertPerm.SameCycle (e (Sum.inl y))
          (e (Sum.inl (M.vertPerm y))) := by
      intro y
      change (flagInsertChord M x hdeg).vertPerm.SameCycle (e (Sum.inl y))
        (e (Sum.inl (M.τ₁ (M.τ₂ y))))
      have ⟨h01, h02, h03, h12, h13, h23⟩ := chord_four_distinct M x hdeg
      by_cases h1 : M.τ₂ y = x
      · refine ⟨2, ?_⟩
        rw [zpow_two, Equiv.Perm.mul_apply]
        change chordTau1Fun M x (chordTau2 M (chordTau1Fun M x (Sum.inl (M.τ₂ y)))) = _
        have hv : chordTau1Fun M x (Sum.inl (M.τ₂ y)) = Sum.inr 0 := by simp [chordTau1Fun, h1]
        rw [hv, h1]; rfl
      · by_cases h2 : M.τ₂ y = M.τ₁ x
        · refine ⟨2, ?_⟩
          rw [zpow_two, Equiv.Perm.mul_apply]
          change chordTau1Fun M x (chordTau2 M (chordTau1Fun M x (Sum.inl (M.τ₂ y)))) = _
          have hv : chordTau1Fun M x (Sum.inl (M.τ₂ y)) = Sum.inr 1 := by
            rw [h2]; simp [chordTau1Fun, h01.symm]
          rw [hv, h2, M.τ₁_apply_apply]; rfl
        · by_cases h3 : M.τ₂ y = M.τ₀ (M.facePerm x)
          · refine ⟨2, ?_⟩
            rw [zpow_two, Equiv.Perm.mul_apply]
            change chordTau1Fun M x (chordTau2 M (chordTau1Fun M x (Sum.inl (M.τ₂ y)))) = _
            have hv : chordTau1Fun M x (Sum.inl (M.τ₂ y)) = Sum.inr 2 := by
              rw [h3]; simp [chordTau1Fun, h02.symm, h12.symm]
            rw [hv, h3, τ₁_b₀]; rfl
          · by_cases h4 : M.τ₂ y = (M.facePerm ^ 2) x
            · refine ⟨2, ?_⟩
              rw [zpow_two, Equiv.Perm.mul_apply]
              change chordTau1Fun M x (chordTau2 M (chordTau1Fun M x (Sum.inl (M.τ₂ y)))) = _
              have hv : chordTau1Fun M x (Sum.inl (M.τ₂ y)) = Sum.inr 3 := by
                rw [h4]; simp [chordTau1Fun, h03.symm, h13.symm, h23.symm]
              rw [hv, h4, τ₁_b₁]; rfl
            · refine ⟨1, ?_⟩
              rw [zpow_one]
              change chordTau1Fun M x (Sum.inl (M.τ₂ y)) = _
              simp only [chordTau1Fun, h1, h2, h3, h4, ↓reduceIte]; rfl
    have hpow : ∀ (k : ℕ) (y : M.Fl),
        (flagInsertChord M x hdeg).vertPerm.SameCycle (e (Sum.inl y))
          (e (Sum.inl ((M.vertPerm ^ k) y))) := by
      intro k
      induction k with
      | zero => intro y; exact Equiv.Perm.SameCycle.refl _ _
      | succ k ih =>
        intro y
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (ih y).trans (hstep _)
    have hrel' : M.vertexOf y₁ = M.vertexOf y₂ := Quotient.sound hrel
    rw [FlagMap.vertexOf_eq_vertexOf_iff] at hrel' ⊢
    rcases hrel' with h | h
    · obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
      exact Or.inl (hpow k y₁)
    · obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
      exact Or.inr (hpow k (M.τ₂ y₁)))
  left_inv := by
    intro v
    obtain ⟨z, rfl⟩ := (flagInsertChord M x hdeg).vertexOf_surjective v
    let e := (chordFlEquiv M x hdeg).symm
    obtain ⟨w, rfl⟩ := e.surjective z
    rcases w with y | i
    · rfl
    · have ⟨h01, h02, h03, h12, h13, h23⟩ := chord_four_distinct M x hdeg
      fin_cases i
      · change (flagInsertChord M x hdeg).vertexOf (e (Sum.inl (M.τ₂ x))) =
          (flagInsertChord M x hdeg).vertexOf (e (Sum.inr 0))
        rw [FlagMap.vertexOf_eq_vertexOf_iff]
        refine Or.inl ⟨1, ?_⟩
        rw [zpow_one]
        change chordTau1Fun M x (Sum.inl (M.τ₂ (M.τ₂ x))) = Sum.inr 0
        simp [chordTau1Fun]
      · change (flagInsertChord M x hdeg).vertexOf (e (Sum.inl (M.τ₂ (M.τ₁ x)))) =
          (flagInsertChord M x hdeg).vertexOf (e (Sum.inr 1))
        rw [FlagMap.vertexOf_eq_vertexOf_iff]
        refine Or.inl ⟨1, ?_⟩
        rw [zpow_one]
        change chordTau1Fun M x (Sum.inl (M.τ₂ (M.τ₂ (M.τ₁ x)))) = Sum.inr 1
        simp [chordTau1Fun, h01.symm]
      · change (flagInsertChord M x hdeg).vertexOf (e (Sum.inl (M.τ₂ (M.τ₀ (M.facePerm x))))) =
          (flagInsertChord M x hdeg).vertexOf (e (Sum.inr 2))
        rw [FlagMap.vertexOf_eq_vertexOf_iff]
        refine Or.inl ⟨1, ?_⟩
        rw [zpow_one]
        change chordTau1Fun M x (Sum.inl (M.τ₂ (M.τ₂ (M.τ₀ (M.facePerm x))))) = Sum.inr 2
        simp [chordTau1Fun, h02.symm, h12.symm]
      · change (flagInsertChord M x hdeg).vertexOf (e (Sum.inl (M.τ₂ ((M.facePerm ^ 2) x)))) =
          (flagInsertChord M x hdeg).vertexOf (e (Sum.inr 3))
        rw [FlagMap.vertexOf_eq_vertexOf_iff]
        refine Or.inl ⟨1, ?_⟩
        rw [zpow_one]
        change chordTau1Fun M x (Sum.inl (M.τ₂ (M.τ₂ ((M.facePerm ^ 2) x)))) = Sum.inr 3
        simp [chordTau1Fun, h03.symm, h13.symm, h23.symm]
  right_inv := by
    intro v
    obtain ⟨y, rfl⟩ := M.vertexOf_surjective v
    rfl

private lemma flagInsertChordVertexEquiv_inl (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) (y : M.Fl) :
    flagInsertChordVertexEquiv M x hdeg
      ((flagInsertChord M x hdeg).vertexOf ((chordFlEquiv M x hdeg).symm (Sum.inl y))) =
      M.vertexOf y := by
  rfl

private lemma flagInsertChord_vertexCount (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) :
    (flagInsertChord M x hdeg).vertexCount = M.vertexCount := by
  rw [FlagMap.vertexCount_def, FlagMap.vertexCount_def]
  exact Fintype.card_congr (flagInsertChordVertexEquiv M x hdeg)

private lemma flagInsertChord_edgeCount (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) :
    (flagInsertChord M x hdeg).edgeCount = M.edgeCount + 1 := by
  have h1 := (flagInsertChord M x hdeg).four_mul_edgeCount
  have h2 := M.four_mul_edgeCount
  have hcard : Fintype.card (flagInsertChord M x hdeg).Fl = Fintype.card M.Fl + 4 := by
    rw [Fintype.card_congr (chordFlEquiv M x hdeg)]; simp
  omega

private lemma flagInsertChord_isConnected (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) (hconn : flagIsConnected M) :
    flagIsConnected (flagInsertChord M x hdeg) := by
  let M' := flagInsertChord M x hdeg
  let e : M.Fl ⊕ Fin 4 ≃ M'.Fl := (chordFlEquiv M x hdeg).symm
  have hτ₁_old : ∀ y : M.Fl,
      (flagGraph M').Reachable (e (Sum.inl y)) (e (Sum.inl (M.τ₁ y))) := by
    intro y
    by_cases h1 : y = x
    · subst h1
      have r1 : (flagGraph M').Adj (e (Sum.inl y)) (e (Sum.inr 0)) :=
        (flagGraph_adj M').mpr (Or.inr (Or.inl (by
          change (Sum.inr 0 : M.Fl ⊕ Fin 4) = chordTau1Fun M y (Sum.inl y)
          simp [chordTau1Fun])))
      have r2 : (flagGraph M').Adj (e (Sum.inr 0)) (e (Sum.inr 1)) :=
        (flagGraph_adj M').mpr (Or.inr (Or.inr rfl))
      have r3 : (flagGraph M').Adj (e (Sum.inr 1)) (e (Sum.inl (M.τ₁ y))) :=
        (flagGraph_adj M').mpr (Or.inr (Or.inl rfl))
      exact (r1.reachable.trans r2.reachable).trans r3.reachable
    · by_cases h2 : y = M.τ₁ x
      · subst h2
        have r1 : (flagGraph M').Adj (e (Sum.inl (M.τ₁ x))) (e (Sum.inr 1)) :=
          (flagGraph_adj M').mpr (Or.inr (Or.inl (by
            change (Sum.inr 1 : M.Fl ⊕ Fin 4) = chordTau1Fun M x (Sum.inl (M.τ₁ x))
            simp [chordTau1Fun, h1])))
        have r2 : (flagGraph M').Adj (e (Sum.inr 1)) (e (Sum.inr 0)) :=
          (flagGraph_adj M').mpr (Or.inr (Or.inr rfl))
        have r3 : (flagGraph M').Adj (e (Sum.inr 0)) (e (Sum.inl x)) :=
          (flagGraph_adj M').mpr (Or.inr (Or.inl rfl))
        simpa [M.τ₁_apply_apply] using (r1.reachable.trans r2.reachable).trans r3.reachable
      · by_cases h3 : y = M.τ₀ (M.facePerm x)
        · subst h3
          have r1 : (flagGraph M').Adj (e (Sum.inl (M.τ₀ (M.facePerm x)))) (e (Sum.inr 2)) :=
            (flagGraph_adj M').mpr (Or.inr (Or.inl (by
              change (Sum.inr 2 : M.Fl ⊕ Fin 4) = chordTau1Fun M x (Sum.inl (M.τ₀ (M.facePerm x)))
              simp [chordTau1Fun, h1, h2])))
          have r2 : (flagGraph M').Adj (e (Sum.inr 2)) (e (Sum.inr 3)) :=
            (flagGraph_adj M').mpr (Or.inr (Or.inr rfl))
          have r3 : (flagGraph M').Adj (e (Sum.inr 3)) (e (Sum.inl ((M.facePerm ^ 2) x))) :=
            (flagGraph_adj M').mpr (Or.inr (Or.inl rfl))
          rw [τ₁_b₀]
          exact (r1.reachable.trans r2.reachable).trans r3.reachable
        · by_cases h4 : y = (M.facePerm ^ 2) x
          · subst h4
            have r1 : (flagGraph M').Adj (e (Sum.inl ((M.facePerm ^ 2) x))) (e (Sum.inr 3)) :=
              (flagGraph_adj M').mpr (Or.inr (Or.inl (by
                change (Sum.inr 3 : M.Fl ⊕ Fin 4) =
                  chordTau1Fun M x (Sum.inl ((M.facePerm ^ 2) x))
                simp [chordTau1Fun, h1, h2, h3])))
            have r2 : (flagGraph M').Adj (e (Sum.inr 3)) (e (Sum.inr 2)) :=
              (flagGraph_adj M').mpr (Or.inr (Or.inr rfl))
            have r3 : (flagGraph M').Adj (e (Sum.inr 2)) (e (Sum.inl (M.τ₀ (M.facePerm x)))) :=
              (flagGraph_adj M').mpr (Or.inr (Or.inl rfl))
            rw [τ₁_b₁]
            exact (r1.reachable.trans r2.reachable).trans r3.reachable
          · exact ((flagGraph_adj M').mpr (Or.inr (Or.inl (by
              change Sum.inl (M.τ₁ y) = chordTau1Fun M x (Sum.inl y)
              simp [chordTau1Fun, h1, h2, h3, h4])))).reachable
  have hlift : ∀ u v : M.Fl, (flagGraph M).Reachable u v →
      (flagGraph M').Reachable (e (Sum.inl u)) (e (Sum.inl v)) := by
    intro u v ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      rcases (flagGraph_adj M).mp hab with rfl | rfl | rfl
      · exact ((flagGraph_adj M').mpr (Or.inl rfl)).reachable
      · exact hτ₁_old a
      · exact ((flagGraph_adj M').mpr (Or.inr (Or.inr rfl))).reachable
  have hinr : ∀ i : Fin 4, ∃ y : M.Fl,
    (flagGraph M').Reachable (e (Sum.inr i)) (e (Sum.inl y)) := by
    intro i
    fin_cases i
    · exact ⟨x, ((flagGraph_adj M').mpr (Or.inr (Or.inl rfl))).reachable⟩
    · exact ⟨M.τ₁ x, ((flagGraph_adj M').mpr (Or.inr (Or.inl rfl))).reachable⟩
    · exact ⟨M.τ₀ (M.facePerm x), ((flagGraph_adj M').mpr (Or.inr (Or.inl rfl))).reachable⟩
    · exact ⟨(M.facePerm ^ 2) x, ((flagGraph_adj M').mpr (Or.inr (Or.inl rfl))).reachable⟩
  rw [flagIsConnected_iff]
  have hpre := ((flagIsConnected_iff M).mp hconn).2.preconnected
  refine ⟨⟨e (Sum.inl x)⟩, @SimpleGraph.Connected.mk _ _ (fun z₁ z₂ => ?_) ⟨e (Sum.inl x)⟩⟩
  obtain ⟨w₁, rfl⟩ := e.surjective z₁
  obtain ⟨w₂, rfl⟩ := e.surjective z₂
  rcases w₁ with y₁ | i₁ <;> rcases w₂ with y₂ | i₂
  · exact hlift y₁ y₂ (hpre y₁ y₂)
  · obtain ⟨y₂, hr₂⟩ := hinr i₂
    exact (hlift y₁ y₂ (hpre y₁ y₂)).trans hr₂.symm
  · obtain ⟨y₁, hr₁⟩ := hinr i₁
    exact hr₁.trans (hlift y₁ y₂ (hpre y₁ y₂))
  · obtain ⟨y₁, hr₁⟩ := hinr i₁
    obtain ⟨y₂, hr₂⟩ := hinr i₂
    exact (hr₁.trans (hlift y₁ y₂ (hpre y₁ y₂))).trans hr₂.symm

/-- Raw face classifier `M.Fl ⊕ Fin 4 → Option M.Face`. -/
private def chordFaceToOpt (M : FlagMap.{0}) (x : M.Fl) (z : M.Fl ⊕ Fin 4) : Option M.Face :=
  if chordFaceZone M x z = 0 ∨ chordFaceZone M x z = 1 then none
  else if chordFaceZone M x z = 2 ∨ chordFaceZone M x z = 3 then some (M.faceOf x)
  else match z with
    | Sum.inl y => some (M.faceOf y)
    | Sum.inr _ => none

private lemma chordFaceToOpt_step (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) (z : (flagInsertChord M x hdeg).Fl) :
    chordFaceToOpt M x (chordFlEquiv M x hdeg ((flagInsertChord M x hdeg).facePerm z)) =
      chordFaceToOpt M x (chordFlEquiv M x hdeg z) := by
  let w : M.Fl ⊕ Fin 4 := chordFlEquiv M x hdeg z
  have hcz : chordFaceZone M x (chordFlEquiv M x hdeg ((flagInsertChord M x hdeg).facePerm z)) =
      chordFaceZone M x w := chordFaceZone_step M x hdeg w
  change chordFaceToOpt M x (chordFlEquiv M x hdeg ((flagInsertChord M x hdeg).facePerm z)) =
    chordFaceToOpt M x w
  by_cases h01 : chordFaceZone M x w = 0 ∨ chordFaceZone M x w = 1
  · simp [chordFaceToOpt, hcz, h01]
  · by_cases h23 : chordFaceZone M x w = 2 ∨ chordFaceZone M x w = 3
    · simp [chordFaceToOpt, hcz, h01, h23]
    · rcases hw : w with y | i
      · have h4 : chordFaceZone M x (Sum.inl y) = 4 := by
          rcases fin5_cases (chordFaceZone M x (Sum.inl y)) with h | h | h | h | h
          · exact absurd (Or.inl (hw ▸ h)) h01
          · exact absurd (Or.inr (hw ▸ h)) h01
          · exact absurd (Or.inl (hw ▸ h)) h23
          · exact absurd (Or.inr (hw ▸ h)) h23
          · exact h
        have hnotf : M.faceOf y ≠ M.faceOf x := (chordFaceZone_inl_four_iff M x y).mp h4
        have hstep : chordFlEquiv M x hdeg ((flagInsertChord M x hdeg).facePerm z) =
            Sum.inl (M.facePerm y) := by
          change (chordTau1 M x hdeg * chordTau0 M) w = Sum.inl (M.facePerm y)
          rw [hw]
          exact chordFaceStep_other M x hdeg hnotf
        have hcz' : chordFaceZone M x (Sum.inl (M.facePerm y)) = 4 := by
          rw [← hstep, hcz, hw, h4]
        simp [chordFaceToOpt, hstep, hcz', h4, M.faceOf_facePerm]
      · rw [hw] at h01 h23
        fin_cases i <;> simp [chordFaceZone] at h01 h23

private lemma chordFaceToOpt_τ₀ (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) (z : (flagInsertChord M x hdeg).Fl) :
    chordFaceToOpt M x (chordFlEquiv M x hdeg ((flagInsertChord M x hdeg).τ₀ z)) =
      chordFaceToOpt M x (chordFlEquiv M x hdeg z) := by
  let w : M.Fl ⊕ Fin 4 := chordFlEquiv M x hdeg z
  have hcz : chordFaceZone M x (chordTau0 M w) =
      match chordFaceZone M x w with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 4 :=
    chordFaceZone_τ₀ M x w
  change chordFaceToOpt M x (chordTau0 M w) = chordFaceToOpt M x w
  rcases fin5_cases (chordFaceZone M x w) with hc | hc | hc | hc | hc
  · rw [hc] at hcz; simp [chordFaceToOpt, hc, hcz]
  · rw [hc] at hcz; simp [chordFaceToOpt, hc, hcz]
  · rw [hc] at hcz; simp [chordFaceToOpt, hc, hcz]
  · rw [hc] at hcz; simp [chordFaceToOpt, hc, hcz]
  · rw [hc] at hcz
    rcases hw : w with y | i
    · change chordFaceToOpt M x (Sum.inl (M.τ₀ y)) = chordFaceToOpt M x (Sum.inl y)
      rw [hw] at hc hcz
      have hcz' : chordFaceZone M x (Sum.inl (M.τ₀ y)) = 4 := hcz
      simp [chordFaceToOpt, hc, hcz', M.faceOf_τ₀]
    · rw [hw] at hc
      fin_cases i <;> simp [chordFaceZone] at hc

/-- Face bijection `(flagInsertChord M x hdeg).Face ≃ Option M.Face`. -/
private noncomputable def flagInsertChordFaceEquiv (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) :
    (flagInsertChord M x hdeg).Face ≃ Option M.Face := by
  let M' := flagInsertChord M x hdeg
  let e : M.Fl ⊕ Fin 4 ≃ M'.Fl := (chordFlEquiv M x hdeg).symm
  set d := M.faceDegree (M.faceOf x)
  have ⟨h01, h02, _, h12, _, _⟩ := chord_four_distinct M x hdeg
  have hsc_x : M.facePerm.SameCycle x x := Equiv.Perm.SameCycle.refl _ _
  have hsc_f2x : M.facePerm.SameCycle x ((M.facePerm ^ 2) x) := ⟨2, by simp⟩
  have hsc_tx : M.facePerm.SameCycle (M.τ₀ x) (M.τ₀ x) := Equiv.Perm.SameCycle.refl _ _
  have htri_all : ∀ w : M.Fl ⊕ Fin 4,
      (chordFaceZone M x w = 0 ∨ chordFaceZone M x w = 1) →
      M'.faceOf (e w) = M'.faceOf (e (Sum.inl x)) := by
    have hfp_x : M'.facePerm (e (Sum.inl x)) = e (Sum.inl (M.facePerm x)) := by
      change chordTau1Fun M x (Sum.inl (M.τ₀ x)) = Sum.inl (M.facePerm x)
      have h2 : M.τ₀ x ≠ M.τ₁ x := by
        intro h
        have h' : M.τ₀ x = M.τ₀ ((M.facePerm ^ (d - 1)) x) := by rwa [← τ₁_facePerm_zero M x]
        have h0 := facePerm_pow_inj M x (i := 0) (j := d - 1) (by omega) (by omega)
          (by simpa [pow_zero] using M.τ₀.injective h')
        omega
      have h3 : M.τ₀ x ≠ M.τ₀ (M.facePerm x) := fun h =>
        have h01' := facePerm_pow_inj M x (i := 0) (j := 1) (by omega) (by omega)
          (by simpa [pow_one] using M.τ₀.injective h)
        by omega
      have h4 : M.τ₀ x ≠ (M.facePerm ^ 2) x := (facePerm_cycles_disj M x _ _ hsc_f2x hsc_tx).symm
      simp only [chordTau1Fun, M.τ₀_ne x, h2, h3, h4, ↓reduceIte]; rfl
    have hfp_fx : M'.facePerm (e (Sum.inl (M.facePerm x))) = e (Sum.inr 2) := by
      change chordTau1Fun M x (Sum.inl (M.τ₀ (M.facePerm x))) = Sum.inr 2
      simp only [chordTau1Fun, h02.symm, h12.symm, ↓reduceIte]
    have h2_eq : M'.faceOf (e (Sum.inr 2)) = M'.faceOf (e (Sum.inl x)) := by
      rw [← hfp_fx, M'.faceOf_facePerm, ← hfp_x, M'.faceOf_facePerm]
    intro w hz
    rcases w with y | i
    · rcases hz with h0 | h1
      · rcases (chordFaceZone_inl_zero_iff M x y).mp h0 with rfl | rfl
        · rfl
        · rw [← hfp_x, M'.faceOf_facePerm]
      · rcases (chordFaceZone_inl_one_iff M x y).mp h1 with rfl | rfl
        · exact M'.faceOf_τ₀ (e (Sum.inl x))
        · exact (M'.faceOf_τ₀ (e (Sum.inl (M.facePerm x)))).trans
            (by rw [← hfp_x, M'.faceOf_facePerm])
    · fin_cases i
      · exact (M'.faceOf_τ₀ (e (Sum.inr 2))).trans h2_eq
      · simp [chordFaceZone] at hz
      · exact h2_eq
      · simp [chordFaceZone] at hz
  have hrem_p : ∀ k : ℕ, 2 ≤ k → k < d →
      M'.faceOf (e (Sum.inl ((M.facePerm ^ k) x))) = M'.faceOf (e (Sum.inr 1)) := by
    have hstep_p : ∀ j : ℕ, 2 ≤ j → j + 1 < d →
        M'.facePerm (e (Sum.inl ((M.facePerm ^ j) x))) =
          e (Sum.inl ((M.facePerm ^ (j + 1)) x)) := by
      intro j hj2 hjd
      change chordTau1Fun M x (Sum.inl (M.τ₀ ((M.facePerm ^ j) x))) = _
      have hsc_j : M.facePerm.SameCycle (M.τ₀ x) (M.τ₀ ((M.facePerm ^ j) x)) := by
        rw [sameCycle_facePerm_τ₀_iff_exists_lt]; exact ⟨j, by omega, rfl⟩
      have h1 : M.τ₀ ((M.facePerm ^ j) x) ≠ x := (facePerm_cycles_disj M x _ _ hsc_x hsc_j).symm
      have h2 : M.τ₀ ((M.facePerm ^ j) x) ≠ M.τ₁ x := by
        intro h; rw [τ₁_facePerm_zero M x] at h
        have hj := facePerm_pow_inj M x (i := j) (j := d - 1) (by omega) (by omega)
          (M.τ₀.injective h)
        omega
      have h3 : M.τ₀ ((M.facePerm ^ j) x) ≠ M.τ₀ (M.facePerm x) := by
        intro h
        have hj1 := facePerm_pow_inj M x (i := j) (j := 1) (by omega) (by omega)
          (by simpa [pow_one] using M.τ₀.injective h)
        omega
      have h4 : M.τ₀ ((M.facePerm ^ j) x) ≠ (M.facePerm ^ 2) x :=
        (facePerm_cycles_disj M x _ _ hsc_f2x hsc_j).symm
      simp only [chordTau1Fun, h1, h2, h3, h4, ↓reduceIte]
      congr 1; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
    have h1_to_2 : M'.facePerm (e (Sum.inr 1)) = e (Sum.inl ((M.facePerm ^ 2) x)) := rfl
    have hreach : ∀ m : ℕ, 2 + m < d →
        M'.faceOf (e (Sum.inl ((M.facePerm ^ (2 + m)) x))) = M'.faceOf (e (Sum.inr 1)) := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [Nat.add_zero, ← h1_to_2, M'.faceOf_facePerm]
      | succ m ih =>
        intro hm
        have hs := hstep_p (2 + m) (by omega) (by omega)
        rw [show 2 + (m + 1) = 2 + m + 1 by omega, ← hs, M'.faceOf_facePerm]
        exact ih (by omega)
    intro k hk2 hkd
    simpa [show 2 + (k - 2) = k by omega] using hreach (k - 2) (by omega)
  have hrem_all : ∀ w : M.Fl ⊕ Fin 4,
      (chordFaceZone M x w = 2 ∨ chordFaceZone M x w = 3) →
      M'.faceOf (e w) = M'.faceOf (e (Sum.inr 1)) := by
    intro w hz
    rcases w with y | i
    · rcases hz with h2 | h3
      · obtain ⟨hsc, hnot0⟩ := (chordFaceZone_inl_two_iff M x y).mp h2
        obtain ⟨k, hk, rfl⟩ := (sameCycle_facePerm_iff_exists_lt M x y).mp hsc
        have hk2 : 2 ≤ k := by
          by_contra hlt; push Not at hlt; interval_cases k
          · exact hnot0 (Or.inl (by simp))
          · exact hnot0 (Or.inr (by simp))
        exact hrem_p k hk2 hk
      · obtain ⟨hsc, hnot1⟩ := (chordFaceZone_inl_three_iff M x y).mp h3
        obtain ⟨k, hk, rfl⟩ := (sameCycle_facePerm_τ₀_iff_exists_lt M x y).mp hsc
        have hk2 : 2 ≤ k := by
          by_contra hlt; push Not at hlt; interval_cases k
          · exact hnot1 (Or.inl (by simp))
          · exact hnot1 (Or.inr (by simp))
        exact (M'.faceOf_τ₀ (e (Sum.inl ((M.facePerm ^ k) x)))).trans (hrem_p k hk2 hk)
    · fin_cases i
      · simp [chordFaceZone] at hz
      · rfl
      · simp [chordFaceZone] at hz
      · exact M'.faceOf_τ₀ (e (Sum.inr 1))
  have hwell : ∀ z₁ z₂ : M'.Fl, M'.faceOf z₁ = M'.faceOf z₂ →
      chordFaceToOpt M x (chordFlEquiv M x hdeg z₁) =
        chordFaceToOpt M x (chordFlEquiv M x hdeg z₂) := by
    intro z₁ z₂ hf
    have hpow : ∀ (k : ℕ) (z : M'.Fl),
        chordFaceToOpt M x (chordFlEquiv M x hdeg ((M'.facePerm ^ k) z)) =
          chordFaceToOpt M x (chordFlEquiv M x hdeg z) := by
      intro k
      induction k with
      | zero => intro z; rfl
      | succ k ih =>
        intro z
        rw [pow_succ', Equiv.Perm.mul_apply, chordFaceToOpt_step M x hdeg, ih]
    rcases M'.faceOf_eq_faceOf_iff.mp hf with hsc | hsc
    · obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq
      exact (hpow k z₁).symm
    · obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq
      exact ((hpow k (M'.τ₀ z₁)).trans (chordFaceToOpt_τ₀ M x hdeg z₁)).symm
  let toF : M'.Face → Option M.Face :=
    Quotient.lift (fun z : M'.Fl => chordFaceToOpt M x (chordFlEquiv M x hdeg z))
      (fun a b h => hwell a b (Quotient.sound h))
  let ofF : Option M.Face → M'.Face
    | none => M'.faceOf (e (Sum.inl x))
    | some f =>
        if f = M.faceOf x then M'.faceOf (e (Sum.inr 1))
        else M'.faceOf (e (Sum.inl (Classical.choose (M.faceOf_surjective f))))
  refine ⟨toF, ofF, ?_, ?_⟩
  · intro f'
    obtain ⟨z, rfl⟩ := M'.faceOf_surjective f'
    obtain ⟨w, rfl⟩ := e.surjective z
    change ofF (chordFaceToOpt M x w) = M'.faceOf (e w)
    by_cases h01z : chordFaceZone M x w = 0 ∨ chordFaceZone M x w = 1
    · simp only [chordFaceToOpt, h01z, ↓reduceIte, ofF]
      exact (htri_all w h01z).symm
    · by_cases h23z : chordFaceZone M x w = 2 ∨ chordFaceZone M x w = 3
      · simp only [chordFaceToOpt, h01z, h23z, ↓reduceIte, ofF]
        exact (hrem_all w h23z).symm
      · rcases w with y | i
        · have h4 : chordFaceZone M x (Sum.inl y) = 4 := by
            rcases fin5_cases (chordFaceZone M x (Sum.inl y)) with h | h | h | h | h
            · exact absurd (Or.inl h) h01z
            · exact absurd (Or.inr h) h01z
            · exact absurd (Or.inl h) h23z
            · exact absurd (Or.inr h) h23z
            · exact h
          have hnotf : M.faceOf y ≠ M.faceOf x := (chordFaceZone_inl_four_iff M x y).mp h4
          simp only [chordFaceToOpt, h01z, h23z, ↓reduceIte, ofF, hnotf]
          set u := Classical.choose (M.faceOf_surjective (M.faceOf y))
          have hu : M.faceOf u = M.faceOf y :=
            Classical.choose_spec (M.faceOf_surjective (M.faceOf y))
          have hu_ne : M.faceOf u ≠ M.faceOf x := hu ▸ hnotf
          rw [M'.faceOf_eq_faceOf_iff]
          rcases M.faceOf_eq_faceOf_iff.mp hu with hsc | hsc
          · obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
            left
            refine ⟨(k : ℤ), ?_⟩
            rw [zpow_natCast, ← hk]
            change ((chordTau1 M x hdeg * chordTau0 M) ^ k) (Sum.inl u) =
              Sum.inl ((M.facePerm ^ k) u)
            exact chordFacePow_other M x hdeg k hu_ne
          · obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
            right
            refine ⟨(k : ℤ), ?_⟩
            rw [zpow_natCast, ← hk]
            change ((chordTau1 M x hdeg * chordTau0 M) ^ k) (Sum.inl (M.τ₀ u)) =
              Sum.inl ((M.facePerm ^ k) (M.τ₀ u))
            exact chordFacePow_other M x hdeg k (w := M.τ₀ u) (by rwa [M.faceOf_τ₀])
        · fin_cases i <;> simp [chordFaceZone] at h01z h23z
  · rintro (_ | f)
    · change chordFaceToOpt M x (Sum.inl x) = none
      simp [chordFaceToOpt, chordFaceZone]
    · by_cases hfx : f = M.faceOf x
      · subst hfx
        simp only [ofF, ↓reduceIte]
        change chordFaceToOpt M x (Sum.inr 1) = some (M.faceOf x)
        simp [chordFaceToOpt, chordFaceZone]
      · simp only [ofF, hfx, ↓reduceIte]
        set u := Classical.choose (M.faceOf_surjective f)
        have hu : M.faceOf u = f := Classical.choose_spec (M.faceOf_surjective f)
        have hcz : chordFaceZone M x (Sum.inl u) = 4 :=
          (chordFaceZone_inl_four_iff M x u).mpr (hu ▸ hfx)
        change chordFaceToOpt M x (Sum.inl u) = some f
        simp [chordFaceToOpt, hcz, hu]

private lemma flagInsertChord_faceCount (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) :
    (flagInsertChord M x hdeg).faceCount = M.faceCount + 1 := by
  rw [FlagMap.faceCount_def, FlagMap.faceCount_def]
  simpa using Fintype.card_congr (flagInsertChordFaceEquiv M x hdeg)

private lemma flagInsertChord_eulerChar (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) :
    flagEulerChar (flagInsertChord M x hdeg) = flagEulerChar M := by
  rw [flagEulerChar_eq, flagEulerChar_eq, flagInsertChord_vertexCount, flagInsertChord_edgeCount,
    flagInsertChord_faceCount]
  omega

private def faceExcess (M : FlagMap.{0}) : ℕ :=
  ∑ f : M.Face, (M.faceDegree f - 3)

private lemma flagInsertChord_faceExcess_lt (M : FlagMap.{0}) (x : M.Fl)
    (hdeg : 4 ≤ M.faceDegree (M.faceOf x)) :
    faceExcess (flagInsertChord M x hdeg) < faceExcess M := by
  let M' := flagInsertChord M x hdeg
  let eF := flagInsertChordFaceEquiv M x hdeg
  have hcard_f : ∀ f' : M'.Face,
      2 * M'.faceDegree f' =
        match eF f' with
        | none => 6
        | some f =>
            if f = M.faceOf x then 2 * M.faceDegree (M.faceOf x) - 2
            else 2 * M.faceDegree f := by
    intro f'
    rw [← M'.card_face_fiber f']
    have hfib : (Finset.univ.filter fun z : M'.Fl => M'.faceOf z = f').card =
        (Finset.univ.filter fun w : M.Fl ⊕ Fin 4 => chordFaceToOpt M x w = eF f').card := by
      refine Finset.card_bij (fun z _ => chordFlEquiv M x hdeg z) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rw [← hz]; rfl
      · intro z₁ _ z₂ _ h; exact (chordFlEquiv M x hdeg).injective h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨(chordFlEquiv M x hdeg).symm w, ?_, (chordFlEquiv M x hdeg).apply_symm_apply w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact eF.injective hw
    rw [hfib]
    have hsc_x : M.facePerm.SameCycle x x := Equiv.Perm.SameCycle.refl _ _
    have hsc_fx : M.facePerm.SameCycle x (M.facePerm x) := ⟨1, by simp⟩
    have hsc_tx : M.facePerm.SameCycle (M.τ₀ x) (M.τ₀ x) := Equiv.Perm.SameCycle.refl _ _
    have hsc_tfx : M.facePerm.SameCycle (M.τ₀ x) (M.τ₀ (M.facePerm x)) := by
      rw [sameCycle_facePerm_τ₀_iff_exists_lt]; exact ⟨1, by omega, by simp⟩
    have hne_xfx : x ≠ M.facePerm x := fun h =>
      have h01 := facePerm_pow_inj M x (i := 0) (j := 1) (by omega) (by omega)
        (by simpa [pow_one] using h)
      by omega
    rcases he : eF f' with _ | f
    · have hset : (Finset.univ.filter fun z : M.Fl ⊕ Fin 4 => chordFaceToOpt M x z = none) =
          {Sum.inl x, Sum.inl (M.facePerm x), Sum.inr 2,
           Sum.inl (M.τ₀ x), Sum.inl (M.τ₀ (M.facePerm x)), Sum.inr 0} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        have hcond : chordFaceToOpt M x z = none ↔
            chordFaceZone M x z = 0 ∨ chordFaceZone M x z = 1 := by
          simp only [chordFaceToOpt]
          split_ifs with h1 h2
          · exact iff_of_true rfl h1
          · exact iff_of_false (by simp) h1
          · rcases z with y | i
            · exact iff_of_false (by simp) h1
            · fin_cases i <;> simp [chordFaceZone] at h1 h2
        rw [hcond]
        rcases z with y | i
        · rw [chordFaceZone_inl_zero_iff, chordFaceZone_inl_one_iff]
          constructor
          · rintro ((rfl | rfl) | (rfl | rfl))
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · rintro (h | h | h | h | h | h) <;> cases h
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
        · fin_cases i <;> simp [chordFaceZone]
      rw [hset]
      have h1 : Sum.inl x ∉ ({Sum.inl (M.facePerm x), Sum.inr 2, Sum.inl (M.τ₀ x),
          Sum.inl (M.τ₀ (M.facePerm x)), Sum.inr 0} : Finset (M.Fl ⊕ Fin 4)) := by
        simp [hne_xfx, (M.τ₀_ne x).symm, facePerm_cycles_disj M x _ _ hsc_x hsc_tfx]
      have h2 : Sum.inl (M.facePerm x) ∉ ({Sum.inr 2, Sum.inl (M.τ₀ x),
          Sum.inl (M.τ₀ (M.facePerm x)), Sum.inr 0} : Finset (M.Fl ⊕ Fin 4)) := by
        simp [facePerm_cycles_disj M x _ _ hsc_fx hsc_tx,
          facePerm_cycles_disj M x _ _ hsc_fx hsc_tfx]
      have h3 : (Sum.inr 2 : M.Fl ⊕ Fin 4) ∉ ({Sum.inl (M.τ₀ x),
          Sum.inl (M.τ₀ (M.facePerm x)), Sum.inr 0} : Finset (M.Fl ⊕ Fin 4)) := by simp
      have h4 : Sum.inl (M.τ₀ x) ∉ ({Sum.inl (M.τ₀ (M.facePerm x)),
          Sum.inr 0} : Finset (M.Fl ⊕ Fin 4)) := by
        simp [M.τ₀.injective.ne hne_xfx]
      have h5 : Sum.inl (M.τ₀ (M.facePerm x)) ∉ ({Sum.inr 0} : Finset (M.Fl ⊕ Fin 4)) := by simp
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
        Finset.card_insert_of_notMem h5, Finset.card_singleton]
    · by_cases hfx : f = M.faceOf x
      · subst hfx
        simp only [↓reduceIte]
        have hcond : ∀ z : M.Fl ⊕ Fin 4, chordFaceToOpt M x z = some (M.faceOf x) ↔
            chordFaceZone M x z = 2 ∨ chordFaceZone M x z = 3 := by
          intro z
          simp only [chordFaceToOpt]
          split_ifs with h1 h2
          · exact iff_of_false (by simp) (by rcases h1 with h | h <;> simp [h])
          · exact iff_of_true rfl h2
          · rcases z with y | i
            · constructor
              · intro heq
                exfalso
                have h4 : chordFaceZone M x (Sum.inl y) = 4 := by
                  rcases fin5_cases (chordFaceZone M x (Sum.inl y)) with h | h | h | h | h
                  · exact absurd (Or.inl h) h1
                  · exact absurd (Or.inr h) h1
                  · exact absurd (Or.inl h) h2
                  · exact absurd (Or.inr h) h2
                  · exact h
                exact (chordFaceZone_inl_four_iff M x y).mp h4 (Option.some.inj heq)
              · intro h; exact absurd h h2
            · fin_cases i <;> simp [chordFaceZone] at h1 h2
        let S_old : Finset M.Fl := Finset.univ.filter fun y => M.faceOf y = M.faceOf x
        let S_4 : Finset M.Fl := {x, M.facePerm x, M.τ₀ x, M.τ₀ (M.facePerm x)}
        have hsub : S_4 ⊆ S_old := by
          intro y hy
          simp only [S_4, Finset.mem_insert, Finset.mem_singleton] at hy
          simp only [S_old, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hy with rfl | rfl | rfl | rfl
          · rfl
          · exact M.faceOf_facePerm x
          · exact M.faceOf_τ₀ x
          · exact (M.faceOf_τ₀ _).trans (M.faceOf_facePerm x)
        have hS4_card : S_4.card = 4 := by
          have h1 : x ∉ ({M.facePerm x, M.τ₀ x, M.τ₀ (M.facePerm x)} : Finset M.Fl) := by
            simp [hne_xfx, (M.τ₀_ne x).symm, facePerm_cycles_disj M x _ _ hsc_x hsc_tfx]
          have h2 : M.facePerm x ∉ ({M.τ₀ x, M.τ₀ (M.facePerm x)} : Finset M.Fl) := by
            simp [facePerm_cycles_disj M x _ _ hsc_fx hsc_tx,
              facePerm_cycles_disj M x _ _ hsc_fx hsc_tfx]
          have h3 : M.τ₀ x ∉ ({M.τ₀ (M.facePerm x)} : Finset M.Fl) := by
            simp [M.τ₀.injective.ne hne_xfx]
          rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
            Finset.card_insert_of_notMem h3, Finset.card_singleton]
        have hdecomp : (Finset.univ.filter fun z : M.Fl ⊕ Fin 4 =>
              chordFaceToOpt M x z = some (M.faceOf x)) =
            (S_old \ S_4).image Sum.inl ∪ {Sum.inr 1, Sum.inr 3} := by
          ext z
          rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
            Finset.mem_singleton]
          simp only [Finset.mem_univ, true_and, hcond]
          rcases z with y | i
          · rw [chordFaceZone_inl_two_iff, chordFaceZone_inl_three_iff]
            constructor
            · intro hy
              left
              refine ⟨y, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, rfl⟩
              · simp only [S_old, Finset.mem_filter, Finset.mem_univ, true_and]
                rcases hy with ⟨hsc, _⟩ | ⟨hsc, _⟩
                · exact (M.faceOf_eq_faceOf_iff.mpr (Or.inl hsc)).symm
                · exact (M.faceOf_eq_faceOf_iff.mpr (Or.inr hsc)).symm
              · simp only [S_4, Finset.mem_insert, Finset.mem_singleton]
                rintro (hy' | hy' | hy' | hy') <;> rw [hy'] at hy
                · rcases hy with ⟨_, h⟩ | ⟨hsc, _⟩
                  · exact h (Or.inl rfl)
                  · exact M.not_sameCycle_facePerm_τ₀ x hsc.symm
                · rcases hy with ⟨_, h⟩ | ⟨hsc, _⟩
                  · exact h (Or.inr rfl)
                  · exact M.not_sameCycle_facePerm_τ₀ x (hsc_fx.trans hsc.symm)
                · rcases hy with ⟨hsc, _⟩ | ⟨_, h⟩
                  · exact M.not_sameCycle_facePerm_τ₀ x hsc
                  · exact h (Or.inl rfl)
                · rcases hy with ⟨hsc, _⟩ | ⟨_, h⟩
                  · exact M.not_sameCycle_facePerm_τ₀ x (hsc.trans hsc_tfx.symm)
                  · exact h (Or.inr rfl)
            · rintro (⟨w, hw, hw_eq⟩ | h | h)
              · cases Sum.inl.inj hw_eq
                obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.mp hw
                simp only [S_old, Finset.mem_filter, Finset.mem_univ, true_and] at hw1
                simp only [S_4, Finset.mem_insert, Finset.mem_singleton, not_or] at hw2
                obtain ⟨hn1, hn2, hn3, hn4⟩ := hw2
                rcases M.faceOf_eq_faceOf_iff.mp hw1.symm with hsc | hsc
                · exact Or.inl ⟨hsc, by rintro (rfl | rfl) <;> contradiction⟩
                · exact Or.inr ⟨hsc, by rintro (rfl | rfl) <;> contradiction⟩
              · cases h
              · cases h
          · fin_cases i <;> simp [chordFaceZone]
        have hdisj_u : Disjoint ((S_old \ S_4).image Sum.inl)
            ({Sum.inr 1, Sum.inr 3} : Finset (M.Fl ⊕ Fin 4)) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
          simp at hz2
        rw [hdecomp, Finset.card_union_of_disjoint hdisj_u,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_sdiff_of_subset hsub, hS4_card,
          Finset.card_pair (Sum.inr_injective.ne (by decide : (1 : Fin 4) ≠ 3))]
        have hSold : S_old.card = 2 * M.faceDegree (M.faceOf x) := M.card_face_fiber (M.faceOf x)
        omega
      · simp only [hfx, ↓reduceIte]
        have hdecomp : (Finset.univ.filter fun z : M.Fl ⊕ Fin 4 =>
              chordFaceToOpt M x z = some f) =
            (Finset.univ.filter fun y : M.Fl => M.faceOf y = f).image Sum.inl := by
          ext z
          rw [Finset.mem_filter, Finset.mem_image]
          simp only [Finset.mem_univ, true_and, Finset.mem_filter]
          rcases z with y | i
          · constructor
            · intro heq
              rcases fin5_cases (chordFaceZone M x (Sum.inl y)) with hcz | hcz | hcz | hcz | hcz
              · simp [chordFaceToOpt, hcz] at heq
              · simp [chordFaceToOpt, hcz] at heq
              · simp [chordFaceToOpt, hcz] at heq; exact absurd heq.symm hfx
              · simp [chordFaceToOpt, hcz] at heq; exact absurd heq.symm hfx
              · have hyf : M.faceOf y = f := by simpa [chordFaceToOpt, hcz] using heq
                exact ⟨y, hyf, rfl⟩
            · rintro ⟨w, hw, hw_eq⟩
              have hwy : w = y := Sum.inl.inj hw_eq
              subst hwy
              have hcz : chordFaceZone M x (Sum.inl w) = 4 :=
                (chordFaceZone_inl_four_iff M x w).mpr (hw ▸ hfx)
              simp [chordFaceToOpt, hcz, hw]
          · constructor
            · intro heq
              fin_cases i <;> simp [chordFaceToOpt, chordFaceZone] at heq
              · exact absurd heq.symm hfx
              · exact absurd heq.symm hfx
            · rintro ⟨_, _, h⟩; cases h
        rw [hdecomp, Finset.card_image_of_injective _ Sum.inl_injective, M.card_face_fiber f]
  have hdeg_eq : ∀ f' : M'.Face,
      M'.faceDegree f' - 3 =
        match eF f' with
        | none => 0
        | some f =>
            if f = M.faceOf x then M.faceDegree (M.faceOf x) - 4
            else M.faceDegree f - 3 := by
    intro f'
    have h := hcard_f f'
    rcases he : eF f' with _ | f
    · rw [he] at h; dsimp only at h ⊢; omega
    · rw [he] at h; dsimp only at h ⊢
      by_cases hfx : f = M.faceOf x
      · simp only [hfx, ↓reduceIte] at h ⊢; omega
      · simp only [hfx, ↓reduceIte] at h ⊢; omega
  have hsum : faceExcess M' =
      ∑ o : Option M.Face,
        match o with
        | none => 0
        | some f =>
            if f = M.faceOf x then M.faceDegree (M.faceOf x) - 4
            else M.faceDegree f - 3 := by
    unfold faceExcess
    rw [Finset.sum_congr rfl (fun f' _ => hdeg_eq f')]
    exact Fintype.sum_equiv eF _ _ (fun _ => rfl)
  rw [hsum, Fintype.sum_option, zero_add]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun f : M.Face => if f = M.faceOf x then M.faceDegree (M.faceOf x) - 4
      else M.faceDegree f - 3)
    (Finset.mem_univ (M.faceOf x))
  have hsplitM := Finset.add_sum_erase Finset.univ
    (fun f : M.Face => M.faceDegree f - 3) (Finset.mem_univ (M.faceOf x))
  have herase : ∑ f ∈ Finset.univ.erase (M.faceOf x),
      (if f = M.faceOf x then M.faceDegree (M.faceOf x) - 4 else M.faceDegree f - 3) =
      ∑ f ∈ Finset.univ.erase (M.faceOf x), (M.faceDegree f - 3) := by
    refine Finset.sum_congr rfl (fun f hf => ?_)
    simp [(Finset.mem_erase.mp hf).1]
  unfold faceExcess
  rw [← hsplit, ← hsplitM, herase]
  simp only [↓reduceIte]
  omega

/-- **Flag-map triangulation**: every connected finite `FlagMap.{0}` `M` admits a connected
triangulated super-map `M' : FlagMap.{0}` (`∀ f, M'.faceDegree f ≤ 3`) on the same vertex set
(`e : M.Vertex ≃ M'.Vertex`) preserving all edges of `flagUnderlyingGraph M` and preserving the
Euler characteristic (`flagEulerChar M' = flagEulerChar M`). -/
theorem exists_triangulated_flagMap (M : FlagMap.{0}) (hconn : flagIsConnected M) :
    ∃ (M' : FlagMap.{0}) (e : M.Vertex ≃ M'.Vertex),
      flagIsConnected M' ∧
      flagEulerChar M' = flagEulerChar M ∧
      (∀ f : M'.Face, M'.faceDegree f ≤ 3) ∧
      (∀ u v : M.Vertex, (flagUnderlyingGraph M).Adj u v →
        (flagUnderlyingGraph M').Adj (e u) (e v)) := by
  suffices h : ∀ k : ℕ, ∀ M : FlagMap.{0}, faceExcess M = k → flagIsConnected M →
      ∃ (M' : FlagMap.{0}) (e : M.Vertex ≃ M'.Vertex),
        flagIsConnected M' ∧
        flagEulerChar M' = flagEulerChar M ∧
        (∀ f : M'.Face, M'.faceDegree f ≤ 3) ∧
        (∀ u v : M.Vertex, (flagUnderlyingGraph M).Adj u v →
          (flagUnderlyingGraph M').Adj (e u) (e v)) from
    h (faceExcess M) M rfl hconn
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro M hk hconn
    by_cases hall : ∀ f : M.Face, M.faceDegree f ≤ 3
    · exact ⟨M, Equiv.refl _, hconn, rfl, hall, fun _ _ h => h⟩
    · push Not at hall
      obtain ⟨f, hf⟩ := hall
      obtain ⟨x, rfl⟩ := M.faceOf_surjective f
      have hdeg : 4 ≤ M.faceDegree (M.faceOf x) := by omega
      let M₁ := flagInsertChord M x hdeg
      let e₁ : M.Vertex ≃ M₁.Vertex := (flagInsertChordVertexEquiv M x hdeg).symm
      have hlt : faceExcess M₁ < k := hk ▸ flagInsertChord_faceExcess_lt M x hdeg
      obtain ⟨M', e₂, hconn', hchi', htri', hadj'⟩ :=
        ih (faceExcess M₁) hlt M₁ rfl (flagInsertChord_isConnected M x hdeg hconn)
      refine ⟨M', e₁.trans e₂, hconn', hchi'.trans (flagInsertChord_eulerChar M x hdeg),
        htri', fun u v huv => ?_⟩
      apply hadj'
      obtain ⟨hne, y, hyu, hyv⟩ := (flagUnderlyingGraph_adj M).mp huv
      rw [flagUnderlyingGraph_adj]
      refine ⟨e₁.injective.ne hne, (chordFlEquiv M x hdeg).symm (Sum.inl y), ?_, ?_⟩
      · exact (flagInsertChordVertexEquiv M x hdeg).injective (by
          rw [flagInsertChordVertexEquiv_inl, Equiv.apply_symm_apply, hyu])
      · exact (flagInsertChordVertexEquiv M x hdeg).injective (by
          change flagInsertChordVertexEquiv M x hdeg
            (M₁.vertexOf ((chordFlEquiv M x hdeg).symm (Sum.inl (M.τ₀ y)))) = _
          rw [flagInsertChordVertexEquiv_inl, Equiv.apply_symm_apply, hyv])

end

end Papers.arxiv_2507_04960
