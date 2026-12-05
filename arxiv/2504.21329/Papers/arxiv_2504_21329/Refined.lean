module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Chambers, Brittany Terese Fasy, Erfan
   Hosseini Sereshgi, Maarten Löffler, "Drawing Reeb Graphs", arXiv:2504.21329,
   https://arxiv.org/abs/2504.21329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21329.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_21329.StraightLine

/-!
# Constructing a Refined Reeb Graph

Formalizes Section 2.3 (Lemma "Constructing a Refined Reeb Graph", `main.tex:387-419`) of
Erin Chambers, Brittany Terese Fasy, Erfan Hosseini Sereshgi, and Maarten Löffler,
*Drawing Reeb Graphs* (`arXiv:2504.21329`, `main.tex`).

## Main definitions

* `Papers.arxiv_2504_21329.RefinedVert`: vertex type of the refined Reeb graph obtained from a
  generic Reeb graph by subdividing edges at intermediate levels.
* `Papers.arxiv_2504_21329.refineGeneric`: the refined Reeb graph constructed from a finite
  generic Reeb graph (`main.tex:396-405`).

## Main results

* `Papers.arxiv_2504_21329.refineGeneric_isRefined`: `refineGeneric R ord` satisfies
  `IsRefined`.
* `Papers.arxiv_2504_21329.exists_refined_crossingNumber_eq`: every finite generic Reeb graph
  admits a refined Reeb graph with the exact same Reeb crossing number (`main.tex:387-391`).
-/

public section

namespace Papers.arxiv_2504_21329

open Set

/-- Vertex type of the refined Reeb graph constructed from a generic Reeb graph whose vertices are
ordered by height via `ord : Fin n ≃ V` (`main.tex:398-405`). -/
inductive RefinedVert {V : Type*} (R : ReebGraph V) {n : ℕ} (ord : Fin n ≃ V) : Type
  /-- Original vertex `v_i'` at level `i`. -/
  | orig (i : Fin n) : RefinedVert R ord
  /-- Subdivision vertex `x_k` on edge `v_i v_j` (`i < k < j`) at level `k`. -/
  | sub (i j k : Fin n) (hadj : R.graph.Adj (ord i) (ord j)) (hik : i < k) (hkj : k < j) :
      RefinedVert R ord

namespace RefinedVert

variable {V : Type*} {R : ReebGraph V} {n : ℕ} {ord : Fin n ≃ V}

/-- The integer level `0, 1, ..., n - 1` of a refined vertex. -/
@[expose] def level : RefinedVert R ord → Fin n
  | orig i => i
  | sub _ _ k _ _ _ => k

/-- Vertex at level `k` (`i ≤ k ≤ j`) along the subdivided chain of edge `v_i v_j` (`i < j`). -/
def chainVert (i j : Fin n) (hadj : R.graph.Adj (ord i) (ord j))
    (k : Fin n) (hik : i ≤ k) (hkj : k ≤ j) : RefinedVert R ord :=
  if h1 : i = k then orig i
  else if h2 : k = j then orig j
  else sub i j k hadj (lt_of_le_of_ne hik h1) (lt_of_le_of_ne hkj h2)

theorem chainVert_level (i j : Fin n) (hadj : R.graph.Adj (ord i) (ord j))
    (k : Fin n) (hik : i ≤ k) (hkj : k ≤ j) :
    (chainVert (R := R) (ord := ord) i j hadj k hik hkj).level = k := by
  unfold chainVert
  split_ifs with h1 h2
  · simpa [level] using h1
  · simpa [level] using h2.symm
  · rfl

theorem chainVert_left (i j : Fin n) (hadj : R.graph.Adj (ord i) (ord j)) (hij : i ≤ j) :
    chainVert (R := R) (ord := ord) i j hadj i le_rfl hij = orig i := by
  simp [chainVert]

theorem chainVert_right (i j : Fin n) (hadj : R.graph.Adj (ord i) (ord j)) (hij : i < j) :
    chainVert (R := R) (ord := ord) i j hadj j hij.le le_rfl = orig j := by
  simp [chainVert, hij.ne]

theorem chainVert_sub (i j k : Fin n) (hadj : R.graph.Adj (ord i) (ord j))
    (hik : i < k) (hkj : k < j) :
    chainVert (R := R) (ord := ord) i j hadj k hik.le hkj.le = sub i j k hadj hik hkj := by
  simp [chainVert, hik.ne, hkj.ne]

/-- Directed consecutive-level edge relation of the refined Reeb graph. -/
def stepRel (a b : RefinedVert R ord) : Prop :=
  ∃ (i j k : Fin n) (hadj : R.graph.Adj (ord i) (ord j))
    (hik : i ≤ k) (hk1 : k.val + 1 < n) (hkj : (⟨k.val + 1, hk1⟩ : Fin n) ≤ j),
    a = chainVert i j hadj k hik (le_trans (Nat.le_succ k.val) hkj) ∧
    b = chainVert i j hadj ⟨k.val + 1, hk1⟩ (le_trans hik (Nat.le_succ k.val)) hkj

theorem stepRel_level {a b : RefinedVert R ord} (h : stepRel a b) :
    a.level.val + 1 = b.level.val := by
  rcases h with ⟨i, j, k, hadj, hik, hk1, hkj, rfl, rfl⟩
  rw [chainVert_level, chainVert_level]

end RefinedVert

/-- The **refined Reeb graph** constructed from a generic Reeb graph `R` sorted by height via
`ord : Fin n ≃ V` (`main.tex:396-405`). -/
def refineGeneric {V : Type*} (R : ReebGraph V) {n : ℕ} (ord : Fin n ≃ V) :
    ReebGraph (RefinedVert R ord) where
  graph := SimpleGraph.fromRel (RefinedVert.stepRel (R := R) (ord := ord))
  height v := (v.level.val : ℝ)
  height_ne_of_adj := by
    intro a b hab
    rcases hab.2 with hstep | hstep
    · have hlv := RefinedVert.stepRel_level hstep
      exact Nat.cast_injective.ne (by omega)
    · have hlv := RefinedVert.stepRel_level hstep
      exact Nat.cast_injective.ne (by omega)

private theorem finite_refinedVert {V : Type*} (R : ReebGraph V) {n : ℕ} (ord : Fin n ≃ V) :
    Finite (RefinedVert R ord) := by
  let f : RefinedVert R ord → Fin n ⊕ (Fin n × Fin n × Fin n)
    | .orig i => Sum.inl i
    | .sub i j k _ _ _ => Sum.inr (i, j, k)
  have hf : Function.Injective f := by
    intro a b hab
    cases a <;> cases b <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq] at hab
    · subst hab; rfl
    · rcases hab with ⟨rfl, rfl, rfl⟩; rfl
  exact Finite.of_injective f hf

private theorem refineGeneric_lo_hi {V : Type*} (R : ReebGraph V) {n : ℕ} (ord : Fin n ≃ V)
    {i j k : Fin n} (hadj : R.graph.Adj (ord i) (ord j))
    (hik : i ≤ k) (hk1 : k.val + 1 < n) (hkj : (⟨k.val + 1, hk1⟩ : Fin n) ≤ j) :
    (refineGeneric R ord).lo
      (RefinedVert.chainVert i j hadj k hik (le_trans (Nat.le_succ k.val) hkj))
      (RefinedVert.chainVert i j hadj ⟨k.val + 1, hk1⟩ (le_trans hik (Nat.le_succ k.val)) hkj) =
      (k.val : ℝ) ∧
    (refineGeneric R ord).hi
      (RefinedVert.chainVert i j hadj k hik (le_trans (Nat.le_succ k.val) hkj))
      (RefinedVert.chainVert i j hadj ⟨k.val + 1, hk1⟩ (le_trans hik (Nat.le_succ k.val)) hkj) =
      ((k.val + 1 : ℕ) : ℝ) := by
  have hle : (k.val : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k.val
  constructor
  · change min ((RefinedVert.chainVert i j hadj k hik _).level.val : ℝ)
        ((RefinedVert.chainVert i j hadj ⟨k.val + 1, hk1⟩ _ _).level.val : ℝ) = (k.val : ℝ)
    rw [RefinedVert.chainVert_level, RefinedVert.chainVert_level]
    exact min_eq_left hle
  · change max ((RefinedVert.chainVert i j hadj k hik _).level.val : ℝ)
        ((RefinedVert.chainVert i j hadj ⟨k.val + 1, hk1⟩ _ _).level.val : ℝ) =
      ((k.val + 1 : ℕ) : ℝ)
    rw [RefinedVert.chainVert_level, RefinedVert.chainVert_level]
    exact max_eq_right hle

/-- The constructed refined graph `refineGeneric R ord` satisfies `IsRefined`
(`main.tex:371-382, 396-405`). -/
theorem refineGeneric_isRefined {V : Type*} [Finite V] (R : ReebGraph V)
    (hGen : R.IsGeneric) {n : ℕ} (ord : Fin n ≃ V) (hord : StrictMono (R.height ∘ ord)) :
    (refineGeneric R ord).IsRefined := by
  classical
  have : Finite (RefinedVert R ord) := finite_refinedVert R ord
  rw [ReebGraph.isRefined_iff]
  refine ⟨?_, ?_⟩
  · intro a b hab
    rw [ReebGraph.consecutiveLevels_iff]
    refine ⟨(refineGeneric R ord).height_ne_of_adj hab, fun w ⟨hlo, hhi⟩ ↦ ?_⟩
    rcases hab.2 with hstep | hstep
    · have hlv := RefinedVert.stepRel_level hstep
      have hle : (a.level.val : ℝ) ≤ (b.level.val : ℝ) := by
        exact_mod_cast (by omega : a.level.val ≤ b.level.val)
      have hlo' : (a.level.val : ℝ) < (w.level.val : ℝ) := by
        simpa [refineGeneric, ReebGraph.lo_eq_min, min_eq_left hle] using hlo
      have hhi' : (w.level.val : ℝ) < (b.level.val : ℝ) := by
        simpa [refineGeneric, ReebGraph.hi_eq_max, max_eq_right hle] using hhi
      have h1 : a.level.val < w.level.val := Nat.cast_lt.mp hlo'
      have h2 : w.level.val < b.level.val := Nat.cast_lt.mp hhi'
      omega
    · have hlv := RefinedVert.stepRel_level hstep
      have hle : (b.level.val : ℝ) ≤ (a.level.val : ℝ) := by
        exact_mod_cast (by omega : b.level.val ≤ a.level.val)
      have hlo' : (b.level.val : ℝ) < (w.level.val : ℝ) := by
        simpa [refineGeneric, ReebGraph.lo_eq_min, min_eq_right hle] using hlo
      have hhi' : (w.level.val : ℝ) < (a.level.val : ℝ) := by
        simpa [refineGeneric, ReebGraph.hi_eq_max, max_eq_left hle] using hhi
      have h1 : b.level.val < w.level.val := Nat.cast_lt.mp hlo'
      have h2 : w.level.val < a.level.val := Nat.cast_lt.mp hhi'
      omega
  · intro v
    have hdeg_sum := (refineGeneric R ord).downDeg_add_upDeg v
    cases v with
    | orig m =>
      have hdn_le : (refineGeneric R ord).downDeg (.orig m) ≤ R.downDeg (ord m) := by
        let φ : RefinedVert R ord → V
          | .orig i => ord i
          | .sub i _ _ _ _ _ => ord i
        have hmaps : MapsTo φ ((refineGeneric R ord).downNeighbors (.orig m))
            (R.downNeighbors (ord m)) := by
          intro w hw
          rw [ReebGraph.mem_downNeighbors_iff] at hw ⊢
          rcases hw with ⟨hadj, hlt⟩
          have hstep : RefinedVert.stepRel w (.orig m) := by
            rcases hadj.2 with h | h
            · exfalso
              have hlv : m.val + 1 = w.level.val := RefinedVert.stepRel_level h
              have hlt' : w.level.val < m.val := Nat.cast_lt.mp hlt
              omega
            · exact h
          rcases hstep with ⟨i, j, k, hij_adj, hik, hk1, hkj, hw_eq, hm_eq⟩
          have hjm : j = m := by
            unfold RefinedVert.chainVert at hm_eq
            split_ifs at hm_eq with h1 h2
            · exfalso
              have : i.val ≤ k.val := hik
              have : i.val = k.val + 1 := congrArg Fin.val h1
              omega
            · cases hm_eq; rfl
          subst hjm
          have him : i < j := lt_of_le_of_lt hik (lt_of_lt_of_le (Nat.lt_succ_self k.val) hkj)
          have hφw : φ w = ord i := by
            rw [hw_eq]; unfold RefinedVert.chainVert
            split_ifs with h1 h2
            · rfl
            · exfalso; have : k.val = j.val := congrArg Fin.val h2
              have : k.val + 1 ≤ j.val := hkj; omega
            · rfl
          rw [hφw]
          exact ⟨hij_adj.symm, hord him⟩
        have hinj : InjOn φ ((refineGeneric R ord).downNeighbors (.orig m)) := by
          intro w₁ hw₁ w₂ hw₂ hφeq
          rw [ReebGraph.mem_downNeighbors_iff] at hw₁ hw₂
          have hstep₁ : RefinedVert.stepRel w₁ (.orig m) := by
            rcases hw₁.1.2 with h | h
            · exfalso
              have hlv : m.val + 1 = w₁.level.val := RefinedVert.stepRel_level h
              have hlt : w₁.level.val < m.val := Nat.cast_lt.mp hw₁.2; omega
            · exact h
          have hstep₂ : RefinedVert.stepRel w₂ (.orig m) := by
            rcases hw₂.1.2 with h | h
            · exfalso
              have hlv : m.val + 1 = w₂.level.val := RefinedVert.stepRel_level h
              have hlt : w₂.level.val < m.val := Nat.cast_lt.mp hw₂.2; omega
            · exact h
          rcases hstep₁ with ⟨i₁, j₁, k₁, hadj₁, hik₁, hk1₁, hkj₁, rfl, hm₁⟩
          rcases hstep₂ with ⟨i₂, j₂, k₂, hadj₂, hik₂, hk1₂, hkj₂, rfl, hm₂⟩
          have hj₁ : j₁ = m := by
            unfold RefinedVert.chainVert at hm₁
            split_ifs at hm₁ with h1 h2
            · exfalso; have : i₁.val ≤ k₁.val := hik₁
              have : i₁.val = k₁.val + 1 := congrArg Fin.val h1; omega
            · cases hm₁; rfl
          have hj₂ : j₂ = m := by
            unfold RefinedVert.chainVert at hm₂
            split_ifs at hm₂ with h1 h2
            · exfalso; have : i₂.val ≤ k₂.val := hik₂
              have : i₂.val = k₂.val + 1 := congrArg Fin.val h1; omega
            · cases hm₂; rfl
          subst j₁; subst j₂
          have hk₁_eq : k₁.val + 1 = m.val := by
            have h := congrArg RefinedVert.level hm₁
            rw [RefinedVert.chainVert_level] at h
            exact congrArg Fin.val h.symm
          have hk₂_eq : k₂.val + 1 = m.val := by
            have h := congrArg RefinedVert.level hm₂
            rw [RefinedVert.chainVert_level] at h
            exact congrArg Fin.val h.symm
          have hk_eq : k₁ = k₂ := Fin.ext (by omega)
          have hφ₁ : φ (RefinedVert.chainVert i₁ m hadj₁ k₁ hik₁ (le_trans (Nat.le_succ _) hkj₁)) =
              ord i₁ := by
            unfold RefinedVert.chainVert
            split_ifs with h1 h2
            · rfl
            · exfalso; have : k₁.val = m.val := congrArg Fin.val h2; omega
            · rfl
          have hφ₂ : φ (RefinedVert.chainVert i₂ m hadj₂ k₂ hik₂ (le_trans (Nat.le_succ _) hkj₂)) =
              ord i₂ := by
            unfold RefinedVert.chainVert
            split_ifs with h1 h2
            · rfl
            · exfalso; have : k₂.val = m.val := congrArg Fin.val h2; omega
            · rfl
          have hi_eq : i₁ = i₂ := ord.injective (by rw [← hφ₁, ← hφ₂, hφeq])
          subst hi_eq; subst hk_eq; rfl
        rw [ReebGraph.downDeg_eq_ncard, ReebGraph.downDeg_eq_ncard]
        exact Set.ncard_le_ncard_of_injOn φ hmaps hinj (Set.toFinite _)
      have hup_le : (refineGeneric R ord).upDeg (.orig m) ≤ R.upDeg (ord m) := by
        let ψ : RefinedVert R ord → V
          | .orig j => ord j
          | .sub _ j _ _ _ _ => ord j
        have hmaps : MapsTo ψ ((refineGeneric R ord).upNeighbors (.orig m))
            (R.upNeighbors (ord m)) := by
          intro w hw
          rw [ReebGraph.mem_upNeighbors_iff] at hw ⊢
          rcases hw with ⟨hadj, hlt⟩
          have hstep : RefinedVert.stepRel (.orig m) w := by
            rcases hadj.2 with h | h
            · exact h
            · exfalso
              have hlv : w.level.val + 1 = m.val := RefinedVert.stepRel_level h
              have : m.val < w.level.val := Nat.cast_lt.mp hlt
              omega
          rcases hstep with ⟨i, j, k, hij_adj, hik, hk1, hkj, hm_eq, hw_eq⟩
          have him : i = m := by
            unfold RefinedVert.chainVert at hm_eq
            split_ifs at hm_eq with h1 h2
            · cases hm_eq; rfl
            · exfalso; have : k.val = j.val := congrArg Fin.val h2
              have : k.val + 1 ≤ j.val := hkj; omega
          subst him
          have hij : i < j := lt_of_le_of_lt hik (lt_of_lt_of_le (Nat.lt_succ_self k.val) hkj)
          have hψw : ψ w = ord j := by
            rw [hw_eq]; unfold RefinedVert.chainVert
            split_ifs with h1 h2
            · exfalso; have : i.val ≤ k.val := hik
              have : i.val = k.val + 1 := congrArg Fin.val h1; omega
            · rfl
            · rfl
          rw [hψw]
          exact ⟨hij_adj, hord hij⟩
        have hinj : InjOn ψ ((refineGeneric R ord).upNeighbors (.orig m)) := by
          intro w₁ hw₁ w₂ hw₂ hψeq
          rw [ReebGraph.mem_upNeighbors_iff] at hw₁ hw₂
          have hstep₁ : RefinedVert.stepRel (.orig m) w₁ := by
            rcases hw₁.1.2 with h | h
            · exact h
            · exfalso
              have hlv : w₁.level.val + 1 = m.val := RefinedVert.stepRel_level h
              have : m.val < w₁.level.val := Nat.cast_lt.mp hw₁.2; omega
          have hstep₂ : RefinedVert.stepRel (.orig m) w₂ := by
            rcases hw₂.1.2 with h | h
            · exact h
            · exfalso
              have hlv : w₂.level.val + 1 = m.val := RefinedVert.stepRel_level h
              have : m.val < w₂.level.val := Nat.cast_lt.mp hw₂.2; omega
          rcases hstep₁ with ⟨i₁, j₁, k₁, hadj₁, hik₁, hk1₁, hkj₁, hm₁, rfl⟩
          rcases hstep₂ with ⟨i₂, j₂, k₂, hadj₂, hik₂, hk1₂, hkj₂, hm₂, rfl⟩
          have hi₁ : i₁ = m := by
            unfold RefinedVert.chainVert at hm₁
            split_ifs at hm₁ with h1 h2
            · cases hm₁; rfl
            · exfalso; have : k₁.val = j₁.val := congrArg Fin.val h2
              have : k₁.val + 1 ≤ j₁.val := hkj₁; omega
          have hi₂ : i₂ = m := by
            unfold RefinedVert.chainVert at hm₂
            split_ifs at hm₂ with h1 h2
            · cases hm₂; rfl
            · exfalso; have : k₂.val = j₂.val := congrArg Fin.val h2
              have : k₂.val + 1 ≤ j₂.val := hkj₂; omega
          subst i₁; subst i₂
          have hk₁_eq : k₁ = m := by
            have h := congrArg RefinedVert.level hm₁
            rw [RefinedVert.chainVert_level] at h
            exact h.symm
          have hk₂_eq : k₂ = m := by
            have h := congrArg RefinedVert.level hm₂
            rw [RefinedVert.chainVert_level] at h
            exact h.symm
          subst k₁; subst k₂
          have hψ₁ : ψ (RefinedVert.chainVert m j₁ hadj₁ ⟨m.val + 1, hk1₁⟩
              (Nat.le_succ _) hkj₁) = ord j₁ := by
            unfold RefinedVert.chainVert
            split_ifs with h1 h2
            · exfalso; have : m.val = m.val + 1 := congrArg Fin.val h1; omega
            · rfl
            · rfl
          have hψ₂ : ψ (RefinedVert.chainVert m j₂ hadj₂ ⟨m.val + 1, hk1₂⟩
              (Nat.le_succ _) hkj₂) = ord j₂ := by
            unfold RefinedVert.chainVert
            split_ifs with h1 h2
            · exfalso; have : m.val = m.val + 1 := congrArg Fin.val h1; omega
            · rfl
            · rfl
          have hj_eq : j₁ = j₂ := ord.injective (by rw [← hψ₁, ← hψ₂, hψeq])
          subst hj_eq; rfl
        rw [ReebGraph.upDeg_eq_ncard, ReebGraph.upDeg_eq_ncard]
        exact Set.ncard_le_ncard_of_injOn ψ hmaps hinj (Set.toFinite _)
      have hdeg_m : R.deg (ord m) ≤ 3 := by
        rcases hGen.deg_eq_one_or_three (ord m) with h1 | h3 <;> omega
      have hsum_R := R.downDeg_add_upDeg (ord m)
      exact ⟨le_trans hdn_le (hGen.downDeg_le_two (ord m)),
        le_trans hup_le (hGen.upDeg_le_two (ord m)), by omega⟩
    | sub i j k hadj hik hkj =>
      have hdn_sub :
          ((refineGeneric R ord).downNeighbors (.sub i j k hadj hik hkj)).Subsingleton := by
        intro w₁ hw₁ w₂ hw₂
        rw [ReebGraph.mem_downNeighbors_iff] at hw₁ hw₂
        have hstep₁ : RefinedVert.stepRel w₁ (.sub i j k hadj hik hkj) := by
          rcases hw₁.1.2 with h | h
          · exfalso
            have hlv : k.val + 1 = w₁.level.val := RefinedVert.stepRel_level h
            have hlt : w₁.level.val < k.val := Nat.cast_lt.mp hw₁.2; omega
          · exact h
        have hstep₂ : RefinedVert.stepRel w₂ (.sub i j k hadj hik hkj) := by
          rcases hw₂.1.2 with h | h
          · exfalso
            have hlv : k.val + 1 = w₂.level.val := RefinedVert.stepRel_level h
            have hlt : w₂.level.val < k.val := Nat.cast_lt.mp hw₂.2; omega
          · exact h
        rcases hstep₁ with ⟨i₁, j₁, k₁, hadj₁, hik₁, hk1₁, hkj₁, rfl, hsub₁⟩
        rcases hstep₂ with ⟨i₂, j₂, k₂, hadj₂, hik₂, hk1₂, hkj₂, rfl, hsub₂⟩
        unfold RefinedVert.chainVert at hsub₁ hsub₂
        split_ifs at hsub₁
        split_ifs at hsub₂
        injection hsub₁ with hi₁ hj₁ hk₁_fin
        injection hsub₂ with hi₂ hj₂ hk₂_fin
        have hk₁v : k₁.val + 1 = k.val := (congrArg Fin.val hk₁_fin).symm
        have hk₂v : k₂.val + 1 = k.val := (congrArg Fin.val hk₂_fin).symm
        subst hi₁; subst hj₁; subst hi₂; subst hj₂
        have hk_eq : k₁ = k₂ := Fin.ext (by omega)
        subst hk_eq; rfl
      have hup_sub :
          ((refineGeneric R ord).upNeighbors (.sub i j k hadj hik hkj)).Subsingleton := by
        intro w₁ hw₁ w₂ hw₂
        rw [ReebGraph.mem_upNeighbors_iff] at hw₁ hw₂
        have hstep₁ : RefinedVert.stepRel (.sub i j k hadj hik hkj) w₁ := by
          rcases hw₁.1.2 with h | h
          · exact h
          · exfalso
            have hlv : w₁.level.val + 1 = k.val := RefinedVert.stepRel_level h
            have hlt : k.val < w₁.level.val := Nat.cast_lt.mp hw₁.2; omega
        have hstep₂ : RefinedVert.stepRel (.sub i j k hadj hik hkj) w₂ := by
          rcases hw₂.1.2 with h | h
          · exact h
          · exfalso
            have hlv : w₂.level.val + 1 = k.val := RefinedVert.stepRel_level h
            have hlt : k.val < w₂.level.val := Nat.cast_lt.mp hw₂.2; omega
        rcases hstep₁ with ⟨i₁, j₁, k₁, hadj₁, hik₁, hk1₁, hkj₁, hsub₁, rfl⟩
        rcases hstep₂ with ⟨i₂, j₂, k₂, hadj₂, hik₂, hk1₂, hkj₂, hsub₂, rfl⟩
        unfold RefinedVert.chainVert at hsub₁ hsub₂
        split_ifs at hsub₁
        split_ifs at hsub₂
        cases hsub₁; cases hsub₂; rfl
      have hcard_le_one : ∀ {s : Set (RefinedVert R ord)}, s.Subsingleton → s.ncard ≤ 1 := by
        intro s hs
        rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
        · simp
        · have hEq : s = {x} :=
            Set.Subset.antisymm (fun y hy ↦ hs hy hx) (Set.singleton_subset_iff.mpr hx)
          simp [hEq]
      have hd1 : (refineGeneric R ord).downDeg (.sub i j k hadj hik hkj) ≤ 1 := by
        rw [ReebGraph.downDeg_eq_ncard]; exact hcard_le_one hdn_sub
      have hu1 : (refineGeneric R ord).upDeg (.sub i j k hadj hik hkj) ≤ 1 := by
        rw [ReebGraph.upDeg_eq_ncard]; exact hcard_le_one hup_sub
      exact ⟨by omega, by omega, by omega⟩

private noncomputable def levelToHeight {n : ℕ} (h_val : Fin n → ℝ) (y : ℝ) : ℝ :=
  if hn : n = 0 then y
  else
    let k := Nat.floor y
    if y < 0 then h_val ⟨0, Nat.pos_of_ne_zero hn⟩ + y
    else if hk2 : k + 1 < n then
      h_val ⟨k, lt_trans (Nat.lt_succ_self k) hk2⟩ +
        (y - (k : ℝ)) *
          (h_val ⟨k + 1, hk2⟩ - h_val ⟨k, lt_trans (Nat.lt_succ_self k) hk2⟩)
    else
      h_val ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) zero_lt_one⟩ + (y - ((n - 1 : ℕ) : ℝ))

private theorem levelToHeight_strip {n : ℕ} (h_val : Fin n → ℝ) {k : ℕ} (hk1 : k + 1 < n)
    {y : ℝ} (hy1 : (k : ℝ) ≤ y) (hy2 : y < ((k + 1 : ℕ) : ℝ)) :
    levelToHeight h_val y =
      h_val ⟨k, lt_trans (Nat.lt_succ_self k) hk1⟩ +
        (y - (k : ℝ)) *
          (h_val ⟨k + 1, hk1⟩ - h_val ⟨k, lt_trans (Nat.lt_succ_self k) hk1⟩) := by
  have hn : n ≠ 0 := by omega
  have hfloor : Nat.floor y = k := by
    rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hy1)]
    exact ⟨hy1, by simpa using hy2⟩
  have hnn : ¬ y < 0 := not_lt.mpr (le_trans (Nat.cast_nonneg k) hy1)
  unfold levelToHeight
  simp only [hn, ↓reduceDIte, hnn, ↓reduceIte, hfloor, hk1]

private theorem levelToHeight_nat {n : ℕ} (h_val : Fin n → ℝ) (k : Fin n) :
    levelToHeight h_val (k.val : ℝ) = h_val k := by
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 k))
  by_cases hk1 : k.val + 1 < n
  · rw [levelToHeight_strip h_val hk1 le_rfl (by exact_mod_cast Nat.lt_succ_self k.val)]
    simp
  · have hkeq : k.val = n - 1 := by omega
    have hnn : ¬ ((k.val : ℝ) < 0) := not_lt.mpr (Nat.cast_nonneg k.val)
    have hfl : Nat.floor (k.val : ℝ) = k.val := Nat.floor_natCast k.val
    unfold levelToHeight
    simp only [hn, ↓reduceDIte, hnn, ↓reduceIte, hfl, hk1]
    rw [hkeq, sub_self, add_zero]
    congr 1; exact Fin.ext hkeq.symm

private theorem levelToHeight_on_Icc {n : ℕ} (h_val : Fin n → ℝ) {k : ℕ} (hk1 : k + 1 < n)
    {y : ℝ} (hy : y ∈ Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :
    levelToHeight h_val y =
      h_val ⟨k, lt_trans (Nat.lt_succ_self k) hk1⟩ +
        (y - (k : ℝ)) *
          (h_val ⟨k + 1, hk1⟩ - h_val ⟨k, lt_trans (Nat.lt_succ_self k) hk1⟩) := by
  rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · rw [levelToHeight_nat h_val ⟨k + 1, hk1⟩]
    push_cast; ring
  · exact levelToHeight_strip h_val hk1 hy.1 hlt

private theorem owner_unique {V : Type*} {R : ReebGraph V} {n : ℕ} {ord : Fin n ≃ V}
    {a b : RefinedVert R ord} {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : R.graph.Adj (ord i₁) (ord j₁)) (h₂ : R.graph.Adj (ord i₂) (ord j₂))
    {k₁ k₂ : Fin n} (hik₁ : i₁ ≤ k₁) (hk1₁ : k₁.val + 1 < n)
    (hkj₁ : (⟨k₁.val + 1, hk1₁⟩ : Fin n) ≤ j₁)
    (hik₂ : i₂ ≤ k₂) (hk1₂ : k₂.val + 1 < n)
    (hkj₂ : (⟨k₂.val + 1, hk1₂⟩ : Fin n) ≤ j₂)
    (hs₁ : s(a, b) = s(RefinedVert.chainVert i₁ j₁ h₁ k₁ hik₁ (le_trans (Nat.le_succ _) hkj₁),
      RefinedVert.chainVert i₁ j₁ h₁ ⟨k₁.val + 1, hk1₁⟩ (le_trans hik₁ (Nat.le_succ _)) hkj₁))
    (hs₂ : s(a, b) = s(RefinedVert.chainVert i₂ j₂ h₂ k₂ hik₂ (le_trans (Nat.le_succ _) hkj₂),
      RefinedVert.chainVert i₂ j₂ h₂ ⟨k₂.val + 1, hk1₂⟩ (le_trans hik₂ (Nat.le_succ _)) hkj₂)) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  have heq := hs₁.symm.trans hs₂
  rcases Sym2.eq_iff.mp heq with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · have hk : k₁ = k₂ := by
      have := congrArg RefinedVert.level hl
      simpa [RefinedVert.chainVert_level] using this
    subst hk
    have hkj₁_ne : k₁ ≠ j₁ := fun h ↦ by
      have : k₁.val = j₁.val := congrArg Fin.val h
      have : k₁.val + 1 ≤ j₁.val := hkj₁; omega
    have hkj₂_ne : k₁ ≠ j₂ := fun h ↦ by
      have : k₁.val = j₂.val := congrArg Fin.val h
      have : k₁.val + 1 ≤ j₂.val := hkj₂; omega
    have hi₁_ne : i₁ ≠ ⟨k₁.val + 1, hk1₁⟩ := fun h ↦ by
      have : i₁.val = k₁.val + 1 := congrArg Fin.val h
      have : i₁.val ≤ k₁.val := hik₁; omega
    have hi₂_ne : i₂ ≠ ⟨k₁.val + 1, hk1₂⟩ := fun h ↦ by
      have : i₂.val = k₁.val + 1 := congrArg Fin.val h
      have : i₂.val ≤ k₁.val := hik₂; omega
    unfold RefinedVert.chainVert at hl hr
    simp only [hkj₁_ne, hkj₂_ne, hi₁_ne, hi₂_ne, ↓reduceDIte] at hl hr
    by_cases h1a : i₁ = k₁ <;> by_cases h2a : i₂ = k₁
    · simp only [h1a, h2a, ↓reduceDIte] at hl
      by_cases h1b : (⟨k₁.val + 1, hk1₁⟩ : Fin n) = j₁ <;>
        by_cases h2b : (⟨k₁.val + 1, hk1₂⟩ : Fin n) = j₂
      · exact ⟨h1a.trans h2a.symm, h1b.symm.trans h2b, rfl⟩
      · have hr1 : (if h2 : (⟨k₁.val + 1, hk1₁⟩ : Fin n) = j₁ then RefinedVert.orig j₁
            else RefinedVert.sub i₁ j₁ ⟨k₁.val + 1, hk1₁⟩ h₁
              (lt_of_le_of_ne (le_trans hik₁ (Nat.le_succ _)) hi₁_ne)
              (lt_of_le_of_ne hkj₁ h2)) = RefinedVert.orig j₁ := by simp only [h1b, ↓reduceDIte]
        have hr2 : (if h2 : (⟨k₁.val + 1, hk1₂⟩ : Fin n) = j₂ then RefinedVert.orig j₂
            else RefinedVert.sub i₂ j₂ ⟨k₁.val + 1, hk1₂⟩ h₂
              (lt_of_le_of_ne (le_trans hik₂ (Nat.le_succ _)) hi₂_ne)
              (lt_of_le_of_ne hkj₂ h2)) =
            RefinedVert.sub i₂ j₂ ⟨k₁.val + 1, hk1₂⟩ h₂
              (lt_of_le_of_ne (le_trans hik₂ (Nat.le_succ _)) hi₂_ne)
              (lt_of_le_of_ne hkj₂ h2b) := by simp only [h2b, ↓reduceDIte]
        rw [hr1, hr2] at hr; cases hr
      · have hr1 : (if h2 : (⟨k₁.val + 1, hk1₁⟩ : Fin n) = j₁ then RefinedVert.orig j₁
            else RefinedVert.sub i₁ j₁ ⟨k₁.val + 1, hk1₁⟩ h₁
              (lt_of_le_of_ne (le_trans hik₁ (Nat.le_succ _)) hi₁_ne)
              (lt_of_le_of_ne hkj₁ h2)) =
            RefinedVert.sub i₁ j₁ ⟨k₁.val + 1, hk1₁⟩ h₁
              (lt_of_le_of_ne (le_trans hik₁ (Nat.le_succ _)) hi₁_ne)
              (lt_of_le_of_ne hkj₁ h1b) := by simp only [h1b, ↓reduceDIte]
        have hr2 : (if h2 : (⟨k₁.val + 1, hk1₂⟩ : Fin n) = j₂ then RefinedVert.orig j₂
            else RefinedVert.sub i₂ j₂ ⟨k₁.val + 1, hk1₂⟩ h₂
              (lt_of_le_of_ne (le_trans hik₂ (Nat.le_succ _)) hi₂_ne)
              (lt_of_le_of_ne hkj₂ h2)) = RefinedVert.orig j₂ := by simp only [h2b, ↓reduceDIte]
        rw [hr1, hr2] at hr; cases hr
      · simp only [h1b, h2b, ↓reduceDIte] at hr
        cases hr; exact ⟨rfl, rfl, rfl⟩
    · simp only [h1a, h2a, ↓reduceDIte] at hl; cases hl
    · simp only [h1a, h2a, ↓reduceDIte] at hl; cases hl
    · simp only [h1a, h2a, ↓reduceDIte] at hl
      cases hl; exact ⟨rfl, rfl, rfl⟩
  · exfalso
    have h1 := congrArg RefinedVert.level hl
    have h2 := congrArg RefinedVert.level hr
    rw [RefinedVert.chainVert_level, RefinedVert.chainVert_level] at h1 h2
    have h1' := congrArg Fin.val h1
    have h2' := congrArg Fin.val h2
    dsimp only at h1' h2'
    omega

/-- **Lemma (Constructing a Refined Reeb Graph, `main.tex:387-391`):** Every finite generic Reeb
graph `R` admits a refined Reeb graph whose optimal drawing has the exact same number of
crossings as `R`. -/
theorem exists_refined_crossingNumber_eq {V : Type*} [Finite V] (R : ReebGraph V)
    (hGen : R.IsGeneric) :
    ∃ (W : Type) (_ : Finite W) (R' : ReebGraph W),
      R'.IsRefined ∧ R'.crossingNumber = R.crossingNumber := by
  classical
  let Vfin : Fintype V := Fintype.ofFinite V
  let hs : Finset ℝ := Finset.univ.image R.height
  have hcard : hs.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hGen.height_injective, Finset.card_univ]
  let n := Fintype.card V
  let eH : Fin n ≃o hs := hs.orderIsoOfFin hcard
  have hmem_v : ∀ i : Fin n, ∃ v : V, R.height v = (eH i).1 := fun i ↦
    let ⟨v, _, hv⟩ := Finset.mem_image.mp (eH i).2; ⟨v, hv⟩
  choose ordFun hordFun using hmem_v
  have hord_inj : Function.Injective ordFun := fun a b hab ↦
    eH.injective (Subtype.ext (by rw [← hordFun a, ← hordFun b, hab]))
  have hord_surj : Function.Surjective ordFun := by
    intro v
    have hv : R.height v ∈ hs := Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
    refine ⟨eH.symm ⟨R.height v, hv⟩, hGen.height_injective ?_⟩
    rw [hordFun]
    exact congrArg Subtype.val (eH.apply_symm_apply ⟨R.height v, hv⟩)
  let ord : Fin n ≃ V := Equiv.ofBijective ordFun ⟨hord_inj, hord_surj⟩
  have hord_mono : StrictMono (R.height ∘ ord) := by
    intro a b hab
    change R.height (ordFun a) < R.height (ordFun b)
    rw [hordFun a, hordFun b]
    exact eH.strictMono hab
  let R' := refineGeneric R ord
  have : Finite (RefinedVert R ord) := finite_refinedVert R ord
  refine ⟨RefinedVert R ord, inferInstance, R', refineGeneric_isRefined R hGen ord hord_mono, ?_⟩
  let h_val : Fin n → ℝ := R.height ∘ ord
  have hstep_unique : ∀ {a b : RefinedVert R ord}, R'.graph.Adj a b →
      ∃ (i j k : Fin n) (hadj : R.graph.Adj (ord i) (ord j))
        (hik : i ≤ k) (hk1 : k.val + 1 < n) (hkj : (⟨k.val + 1, hk1⟩ : Fin n) ≤ j),
        s(a, b) = s(RefinedVert.chainVert i j hadj k hik (le_trans (Nat.le_succ k.val) hkj),
          RefinedVert.chainVert i j hadj ⟨k.val +
            1, hk1⟩ (le_trans hik (Nat.le_succ k.val)) hkj) := by
    intro a b hab
    rcases hab.2 with h | h
    · rcases h with ⟨i, j, k, hadj, hik, hk1, hkj, rfl, rfl⟩
      exact ⟨i, j, k, hadj, hik, hk1, hkj, rfl⟩
    · rcases h with ⟨i, j, k, hadj, hik, hk1, hkj, rfl, rfl⟩
      exact ⟨i, j, k, hadj, hik, hk1, hkj, Sym2.eq_swap⟩
  have hstep_adj : ∀ (i j k : Fin n) (hadj : R.graph.Adj (ord i) (ord j))
      (hik : i ≤ k) (hk1 : k.val + 1 < n) (hkj : (⟨k.val + 1, hk1⟩ : Fin n) ≤ j),
      R'.graph.Adj
        (RefinedVert.chainVert i j hadj k hik (le_trans (Nat.le_succ k.val) hkj))
        (RefinedVert.chainVert i j hadj ⟨k.val +
          1, hk1⟩ (le_trans hik (Nat.le_succ k.val)) hkj) := by
    intro i j k hadj hik hk1 hkj
    refine ⟨fun hEq ↦ ?_, Or.inl ⟨i, j, k, hadj, hik, hk1, hkj, rfl, rfl⟩⟩
    have := congrArg (fun v ↦ v.level.val) hEq
    rw [RefinedVert.chainVert_level, RefinedVert.chainVert_level] at this
    dsimp only at this; omega
  have hR_lo_hi : ∀ {i j : Fin n}, i < j →
      R.lo (ord i) (ord j) = h_val i ∧ R.hi (ord i) (ord j) = h_val j := by
    intro i j hij
    have hlt : R.height (ord i) < R.height (ord j) := hord_mono hij
    exact ⟨by change min (R.height (ord i)) (R.height (ord j)) = R.height (ord i)
              exact min_eq_left hlt.le,
           by change max (R.height (ord i)) (R.height (ord j)) = R.height (ord j)
              exact max_eq_right hlt.le⟩
  apply le_antisymm
  · -- Direction 1: `R'.crossingNumber ≤ R.crossingNumber`.
    obtain ⟨D₀, hD₀_eq⟩ := R.exists_optimal_drawing
    obtain ⟨D, hD_eq, hD_clear⟩ :=
      exists_drawing_no_level_crossings R D₀ (by rw [hD₀_eq]; exact R.crossingNumber_lt_top)
    let xPos' : RefinedVert R ord → ℝ
      | .orig i => D.xPos (ord i)
      | .sub i j k hadj _ _ => D.xEdge hadj (h_val k)
    have hpos_inj' : Function.Injective (fun v : RefinedVert R ord ↦ (xPos' v, R'.height v)) := by
      intro a b hab
      have hlv : a.level = b.level :=
        Fin.ext (Nat.cast_injective (congrArg Prod.snd hab))
      have hx : xPos' a = xPos' b := congrArg Prod.fst hab
      cases a with
      | orig i₁ =>
        cases b with
        | orig i₂ =>
          have : i₁ = i₂ := hlv
          subst this; rfl
        | sub i₂ j₂ k₂ hadj₂ hik₂ hkj₂ =>
          exfalso
          have hk : i₁ = k₂ := hlv
          subst hk
          obtain ⟨hloR, hhiR⟩ := hR_lo_hi (lt_trans hik₂ hkj₂)
          exact D.xEdge_ne_vertex hadj₂ (ord i₁) (by rw [hloR]; exact hord_mono hik₂)
            (by rw [hhiR]; exact hord_mono hkj₂) hx.symm
      | sub i₁ j₁ k₁ hadj₁ hik₁ hkj₁ =>
        cases b with
        | orig i₂ =>
          exfalso
          have hk : k₁ = i₂ := hlv
          subst hk
          obtain ⟨hloR, hhiR⟩ := hR_lo_hi (lt_trans hik₁ hkj₁)
          exact D.xEdge_ne_vertex hadj₁ (ord k₁) (by rw [hloR]; exact hord_mono hik₁)
            (by rw [hhiR]; exact hord_mono hkj₁) hx
        | sub i₂ j₂ k₂ hadj₂ hik₂ hkj₂ =>
          have hk : k₁ = k₂ := hlv
          subst hk
          by_cases hpair : s(ord i₁, ord j₁) = s(ord i₂, ord j₂)
          · rcases Sym2.eq_iff.mp hpair with ⟨hi, hj⟩ | ⟨hi, hj⟩
            · have hi' : i₁ = i₂ := ord.injective hi
              have hj' : j₁ = j₂ := ord.injective hj
              subst hi'; subst hj'; rfl
            · exfalso
              have hi' : i₁ = j₂ := ord.injective hi
              have hj' : j₁ = i₂ := ord.injective hj
              have h1 : i₁ < j₁ := lt_trans hik₁ hkj₁
              have h2 : i₂ < j₂ := lt_trans hik₂ hkj₂
              rw [hi', hj'] at h1
              exact lt_asymm h1 h2
          · exfalso
            obtain ⟨hlo₁, hhi₁⟩ := hR_lo_hi (lt_trans hik₁ hkj₁)
            obtain ⟨hlo₂, hhi₂⟩ := hR_lo_hi (lt_trans hik₂ hkj₂)
            exact hD_clear (ord k₁) s(s(ord i₁, ord j₁), s(ord i₂, ord j₂))
              ((D.edgeCrossesAt_mk_iff hadj₁ hadj₂ (R.height (ord k₁))).mpr
                ⟨hpair, by rw [hlo₁]; exact hord_mono hik₁, by rw [hhi₁]; exact hord_mono hkj₁,
                  by rw [hlo₂]; exact hord_mono hik₂, by rw [hhi₂]; exact hord_mono hkj₂, hx⟩)
    let xEdge' : ∀ ⦃a b : RefinedVert R ord⦄, R'.graph.Adj a b → ℝ → ℝ :=
      fun _ _ hab y ↦
        let hadj := (hstep_unique hab).choose_spec.choose_spec.choose_spec.choose
        D.xEdge hadj (levelToHeight h_val y)
    have hxEdge'_eq : ∀ ⦃a b : RefinedVert R ord⦄ (hab : R'.graph.Adj a b)
        {i j k : Fin n} (hadj : R.graph.Adj (ord i) (ord j))
        (hik : i ≤ k) (hk1 : k.val + 1 < n) (hkj : (⟨k.val + 1, hk1⟩ : Fin n) ≤ j)
        (hsym : s(a, b) = s(RefinedVert.chainVert i j hadj k hik (le_trans (Nat.le_succ _) hkj),
          RefinedVert.chainVert i j hadj ⟨k.val + 1, hk1⟩ (le_trans hik (Nat.le_succ _)) hkj))
        (y : ℝ),
        xEdge' hab y = D.xEdge hadj (levelToHeight h_val y) := by
      intro a b hab i j k hadj hik hk1 hkj hsym y
      dsimp only [xEdge']
      set u := hstep_unique hab
      set i₀ := u.choose
      set j₀ := u.choose_spec.choose
      set k₀ := u.choose_spec.choose_spec.choose
      set ha₀ := u.choose_spec.choose_spec.choose_spec.choose
      set hik₀ := u.choose_spec.choose_spec.choose_spec.choose_spec.choose
      set hk1₀ := u.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
      set hkj₀ := u.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
      have hsym₀ :=
        u.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      obtain ⟨rfl, rfl, _⟩ := owner_unique ha₀ hadj hik₀ hk1₀ hkj₀ hik hk1 hkj hsym₀ hsym
      rfl
    have hxEdge'_at_chain : ∀ {i j k : Fin n} (hadj : R.graph.Adj (ord i) (ord j))
        (hik : i ≤ k) (hkj : k ≤ j),
        D.xEdge hadj (h_val k) = xPos' (RefinedVert.chainVert i j hadj k hik hkj) := by
      intro i j k hadj hik hkj
      unfold RefinedVert.chainVert
      split_ifs with h1 h2
      · subst h1; simpa [xPos', h_val] using D.xEdge_left hadj
      · subst h2; simpa [xPos', h_val] using D.xEdge_right hadj
      · rfl
    let D' : ReebDrawing R' :=
      { xPos := xPos'
        pos_injective := hpos_inj'
        xEdge := xEdge'
        xEdge_symm := fun a b hab y _ ↦ by
          obtain ⟨i, j, k, hadj, hik, hk1, hkj, hsym⟩ := hstep_unique hab
          rw [hxEdge'_eq hab.symm hadj hik hk1 hkj (Sym2.eq_swap.trans hsym),
            hxEdge'_eq hab hadj hik hk1 hkj hsym]
        xEdge_continuousOn := fun a b hab ↦ by
          obtain ⟨i, j, k, hadj, hik, hk1, hkj, hsym⟩ := hstep_unique hab
          have heq : xEdge' hab = fun y ↦ D.xEdge hadj (levelToHeight h_val y) :=
            funext (hxEdge'_eq hab hadj hik hk1 hkj hsym)
          rw [heq]
          obtain ⟨hlo_s, hhi_s⟩ := refineGeneric_lo_hi R ord hadj hik hk1 hkj
          have hlo_ab : R'.lo a b = (k.val : ℝ) :=
            (ReebDrawing.lo_eq_of_sym2_eq R' hsym).trans hlo_s
          have hhi_ab : R'.hi a b = ((k.val + 1 : ℕ) : ℝ) :=
            (ReebDrawing.hi_eq_of_sym2_eq R' hsym).trans hhi_s
          have hcont_l : ContinuousOn (levelToHeight h_val) (Icc (R'.lo a b) (R'.hi a b)) := by
            rw [hlo_ab, hhi_ab]
            have hlin : ContinuousOn (fun y : ℝ ↦
                h_val ⟨k.val, lt_trans (Nat.lt_succ_self k.val) hk1⟩ +
                  (y - (k.val : ℝ)) *
                    (h_val ⟨k.val + 1, hk1⟩ -
                      h_val ⟨k.val, lt_trans (Nat.lt_succ_self k.val) hk1⟩))
                (Icc (k.val : ℝ) ((k.val + 1 : ℕ) : ℝ)) := by fun_prop
            exact hlin.congr (fun y hy ↦ levelToHeight_on_Icc h_val hk1 hy)
          refine (D.xEdge_continuousOn hadj).comp hcont_l ?_
          intro y hy
          rw [hlo_ab, hhi_ab] at hy
          rw [levelToHeight_on_Icc h_val hk1 hy]
          have hij : i < j := lt_of_le_of_lt hik (lt_of_lt_of_le (Nat.lt_succ_self k.val) hkj)
          obtain ⟨hloR, hhiR⟩ := hR_lo_hi hij
          have h1 : h_val i ≤ h_val ⟨k.val, lt_trans (Nat.lt_succ_self k.val) hk1⟩ :=
            hord_mono.monotone hik
          have h2 : h_val ⟨k.val + 1, hk1⟩ ≤ h_val j := hord_mono.monotone hkj
          have h3 : h_val ⟨k.val, lt_trans (Nat.lt_succ_self k.val) hk1⟩ <
              h_val ⟨k.val + 1, hk1⟩ := hord_mono (Nat.lt_succ_self k.val)
          rw [hloR, hhiR]
          have hy0 : 0 ≤ y - (k.val : ℝ) := sub_nonneg.mpr hy.1
          have hy1 : y - (k.val : ℝ) ≤ 1 := by
            have : y ≤ (k.val : ℝ) + 1 := by simpa using hy.2
            linarith
          exact ⟨by nlinarith, by nlinarith⟩
        xEdge_left := fun a b hab ↦ by
          obtain ⟨i, j, k, hadj, hik, hk1, hkj, hsym⟩ := hstep_unique hab
          rw [hxEdge'_eq hab hadj hik hk1 hkj hsym]
          change D.xEdge hadj (levelToHeight h_val (a.level.val : ℝ)) = xPos' a
          rw [levelToHeight_nat h_val a.level]
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · rw [RefinedVert.chainVert_level]; exact hxEdge'_at_chain hadj hik _
          · rw [RefinedVert.chainVert_level]; exact hxEdge'_at_chain hadj _ hkj
        xEdge_right := fun a b hab ↦ by
          obtain ⟨i, j, k, hadj, hik, hk1, hkj, hsym⟩ := hstep_unique hab
          rw [hxEdge'_eq hab hadj hik hk1 hkj hsym]
          change D.xEdge hadj (levelToHeight h_val (b.level.val : ℝ)) = xPos' b
          rw [levelToHeight_nat h_val b.level]
          rcases Sym2.eq_iff.mp hsym with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · rw [RefinedVert.chainVert_level]; exact hxEdge'_at_chain hadj _ hkj
          · rw [RefinedVert.chainVert_level]; exact hxEdge'_at_chain hadj hik _
        xEdge_ne_vertex := fun a b hab w hlo hhi ↦
          absurd ⟨hlo, hhi⟩
            ((refineGeneric_isRefined R hGen ord hord_mono).no_height_between hab w) }
    have hD'_le : D'.crossingCount ≤ D.crossingCount := by
      have hex_map : ∀ q ∈ D'.crossingSet,
          ∃ q' ∈ D.crossingSet, q'.2 = levelToHeight h_val q.2 ∧
            ∃ (a₁ b₁ a₂ b₂ : RefinedVert R ord) (i₁ j₁ k₁ i₂ j₂ k₂ : Fin n)
              (ha₁ : R.graph.Adj (ord i₁) (ord j₁)) (ha₂ : R.graph.Adj (ord i₂) (ord j₂))
              (hik₁ : i₁ ≤ k₁) (hk1₁ : k₁.val + 1 < n) (hkj₁ : (⟨k₁.val + 1, hk1₁⟩ : Fin n) ≤ j₁)
              (hik₂ : i₂ ≤ k₂) (hk1₂ : k₂.val + 1 < n) (hkj₂ : (⟨k₂.val + 1, hk1₂⟩ : Fin n) ≤ j₂),
              q.1 = s(s(a₁, b₁), s(a₂, b₂)) ∧
              q'.1 = s(s(ord i₁, ord j₁), s(ord i₂, ord j₂)) ∧
              k₁ = k₂ ∧
              s(a₁, b₁) = s(RefinedVert.chainVert i₁ j₁ ha₁ k₁ hik₁ (le_trans (Nat.le_succ _) hkj₁),
                RefinedVert.chainVert i₁ j₁ ha₁ ⟨k₁.val + 1, hk1₁⟩
                  (le_trans hik₁ (Nat.le_succ _)) hkj₁) ∧
              s(a₂, b₂) = s(RefinedVert.chainVert i₂ j₂ ha₂ k₂ hik₂ (le_trans (Nat.le_succ _) hkj₂),
                RefinedVert.chainVert i₂ j₂ ha₂ ⟨k₂.val + 1, hk1₂⟩
                  (le_trans hik₂ (Nat.le_succ _)) hkj₂) ∧
              (k₁.val : ℝ) < q.2 ∧ q.2 < ((k₁.val + 1 : ℕ) : ℝ) := by
        rintro ⟨p, y⟩ hq
        rw [ReebDrawing.mem_crossingSet_iff, ReebDrawing.edgeCrossesAt_iff] at hq
        rcases hq with ⟨a₁, b₁, a₂, b₂, h₁, h₂, rfl, hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
        obtain ⟨i₁, j₁, k₁, ha₁, hik₁, hk1₁, hkj₁, hsym₁⟩ := hstep_unique h₁
        obtain ⟨i₂, j₂, k₂, ha₂, hik₂, hk1₂, hkj₂, hsym₂⟩ := hstep_unique h₂
        obtain ⟨hlo₁s, hhi₁s⟩ := refineGeneric_lo_hi R ord ha₁ hik₁ hk1₁ hkj₁
        obtain ⟨hlo₂s, hhi₂s⟩ := refineGeneric_lo_hi R ord ha₂ hik₂ hk1₂ hkj₂
        rw [(ReebDrawing.lo_eq_of_sym2_eq R' hsym₁).trans hlo₁s] at hlo₁
        rw [(ReebDrawing.hi_eq_of_sym2_eq R' hsym₁).trans hhi₁s] at hhi₁
        rw [(ReebDrawing.lo_eq_of_sym2_eq R' hsym₂).trans hlo₂s] at hlo₂
        rw [(ReebDrawing.hi_eq_of_sym2_eq R' hsym₂).trans hhi₂s] at hhi₂
        have hk_eq : k₁ = k₂ := by
          apply Fin.ext
          have h1 : k₁.val < k₂.val + 1 := Nat.cast_lt.mp (lt_trans hlo₁ hhi₂)
          have h2 : k₂.val < k₁.val + 1 := Nat.cast_lt.mp (lt_trans hlo₂ hhi₁)
          omega
        have hne_orig : s(ord i₁, ord j₁) ≠ s(ord i₂, ord j₂) := by
          intro heq_o
          rcases Sym2.eq_iff.mp heq_o with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have hi' : i₁ = i₂ := ord.injective hi
            have hj' : j₁ = j₂ := ord.injective hj
            subst hi'; subst hj'; subst hk_eq
            exact hne (hsym₁.trans hsym₂.symm)
          · have hi' : i₁ = j₂ := ord.injective hi
            have hj' : j₁ = i₂ := ord.injective hj
            have h1 : i₁ < j₁ := lt_of_le_of_lt hik₁ (lt_of_lt_of_le (Nat.lt_succ_self _) hkj₁)
            have h2 : i₂ < j₂ := lt_of_le_of_lt hik₂ (lt_of_lt_of_le (Nat.lt_succ_self _) hkj₂)
            rw [hi', hj'] at h1
            exact lt_asymm h1 h2
        have hstrict_y : h_val k₁ < levelToHeight h_val y ∧
            levelToHeight h_val y < h_val ⟨k₁.val + 1, hk1₁⟩ := by
          rw [levelToHeight_strip h_val hk1₁ hlo₁.le hhi₁]
          have h3 : h_val k₁ < h_val ⟨k₁.val + 1, hk1₁⟩ := hord_mono (Nat.lt_succ_self k₁.val)
          have hy0 : 0 < y - (k₁.val : ℝ) := sub_pos.mpr hlo₁
          have hy1 : y - (k₁.val : ℝ) < 1 := by
            have : y < (k₁.val : ℝ) + 1 := by simpa using hhi₁
            linarith
          exact ⟨by nlinarith, by nlinarith⟩
        have hmemD : (s(s(ord i₁, ord j₁), s(ord i₂, ord j₂)), levelToHeight h_val y) ∈
            D.crossingSet := by
          rw [ReebDrawing.mem_crossingSet_iff, D.edgeCrossesAt_mk_iff ha₁ ha₂]
          have hij₁ : i₁ < j₁ := lt_of_le_of_lt hik₁ (lt_of_lt_of_le (Nat.lt_succ_self _) hkj₁)
          have hij₂ : i₂ < j₂ := lt_of_le_of_lt hik₂ (lt_of_lt_of_le (Nat.lt_succ_self _) hkj₂)
          obtain ⟨hloR₁, hhiR₁⟩ := hR_lo_hi hij₁
          obtain ⟨hloR₂, hhiR₂⟩ := hR_lo_hi hij₂
          dsimp only [D'] at hx
          rw [hxEdge'_eq h₁ ha₁ hik₁ hk1₁ hkj₁ hsym₁,
            hxEdge'_eq h₂ ha₂ hik₂ hk1₂ hkj₂ hsym₂] at hx
          refine ⟨hne_orig, ?_, ?_, ?_, ?_, hx⟩
          · rw [hloR₁]; exact lt_of_le_of_lt (hord_mono.monotone hik₁) hstrict_y.1
          · rw [hhiR₁]; exact lt_of_lt_of_le hstrict_y.2 (hord_mono.monotone hkj₁)
          · rw [hloR₂]
            have hik₂' : i₂ ≤ k₁ := by subst hk_eq; exact hik₂
            exact lt_of_le_of_lt (hord_mono.monotone hik₂') hstrict_y.1
          · rw [hhiR₂]
            have hkj₂' : (⟨k₁.val + 1, hk1₁⟩ : Fin n) ≤ j₂ := by subst hk_eq; exact hkj₂
            exact lt_of_lt_of_le hstrict_y.2 (hord_mono.monotone hkj₂')
        exact ⟨_, hmemD, rfl, a₁, b₁, a₂, b₂, i₁, j₁, k₁, i₂, j₂, k₂, ha₁, ha₂,
          hik₁, hk1₁, hkj₁, hik₂, hk1₂, hkj₂, rfl, rfl, hk_eq, hsym₁, hsym₂, hlo₁, hhi₁⟩
      let ψ : D'.crossingSet → D.crossingSet := fun q ↦
        ⟨(hex_map q.1 q.2).choose, (hex_map q.1 q.2).choose_spec.1⟩
      refine ReebDrawing.crossingCount_le_of_inj D' D ψ ?_
      intro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hEq
      have hspec₁ := (hex_map q₁ hq₁).choose_spec
      have hspec₂ := (hex_map q₂ hq₂).choose_spec
      have hval_eq : (hex_map q₁ hq₁).choose = (hex_map q₂ hq₂).choose :=
        congrArg Subtype.val hEq
      obtain ⟨a₁, b₁, a₂, b₂, i₁, j₁, k₁, i₂, j₂, k₂, ha₁, ha₂,
        hik₁, hk1₁, hkj₁, hik₂, hk1₂, hkj₂, hq₁_1, hc₁_1, hk₁₂, hsym₁, hsym₂, hy₁_lo, hy₁_hi⟩ :=
        hspec₁.2.2
      obtain ⟨a₁', b₁', a₂', b₂', i₁', j₁', k₁', i₂', j₂', k₂', ha₁', ha₂',
        hik₁', hk1₁', hkj₁', hik₂', hk1₂', hkj₂', hq₂_1, hc₂_1, hk₁₂', hsym₁', hsym₂',
        hy₂_lo, hy₂_hi⟩ := hspec₂.2.2
      have hheight_eq : levelToHeight h_val q₁.2 = levelToHeight h_val q₂.2 := by
        rw [← hspec₁.2.1, ← hspec₂.2.1, hval_eq]
      have hk_same : k₁ = k₁' := by
        have hstr₁ : h_val k₁ < levelToHeight h_val q₁.2 ∧
            levelToHeight h_val q₁.2 < h_val ⟨k₁.val + 1, hk1₁⟩ := by
          rw [levelToHeight_strip h_val hk1₁ hy₁_lo.le hy₁_hi]
          have h3 : h_val k₁ < h_val ⟨k₁.val + 1, hk1₁⟩ := hord_mono (Nat.lt_succ_self k₁.val)
          have hy0 : 0 < q₁.2 - (k₁.val : ℝ) := sub_pos.mpr hy₁_lo
          have hy1 : q₁.2 - (k₁.val : ℝ) < 1 := by
            have : q₁.2 < (k₁.val : ℝ) + 1 := by simpa using hy₁_hi
            linarith
          exact ⟨by nlinarith, by nlinarith⟩
        have hstr₂ : h_val k₁' < levelToHeight h_val q₁.2 ∧
            levelToHeight h_val q₁.2 < h_val ⟨k₁'.val + 1, hk1₁'⟩ := by
          rw [hheight_eq, levelToHeight_strip h_val hk1₁' hy₂_lo.le hy₂_hi]
          have h3 : h_val k₁' < h_val ⟨k₁'.val + 1, hk1₁'⟩ := hord_mono (Nat.lt_succ_self k₁'.val)
          have hy0 : 0 < q₂.2 - (k₁'.val : ℝ) := sub_pos.mpr hy₂_lo
          have hy1 : q₂.2 - (k₁'.val : ℝ) < 1 := by
            have : q₂.2 < (k₁'.val : ℝ) + 1 := by simpa using hy₂_hi
            linarith
          exact ⟨by nlinarith, by nlinarith⟩
        apply Fin.ext
        have hlt1 : k₁.val < k₁'.val + 1 := by
          by_contra hge; push Not at hge
          have : h_val ⟨k₁'.val + 1, hk1₁'⟩ ≤ h_val k₁ := hord_mono.monotone hge
          linarith
        have hlt2 : k₁'.val < k₁.val + 1 := by
          by_contra hge; push Not at hge
          have : h_val ⟨k₁.val + 1, hk1₁⟩ ≤ h_val k₁' := hord_mono.monotone hge
          linarith
        omega
      subst hk_same; subst hk₁₂; subst hk₁₂'
      have hy_eq : q₁.2 = q₂.2 := by
        rw [levelToHeight_strip h_val hk1₁ hy₁_lo.le hy₁_hi,
          levelToHeight_strip h_val hk1₁ hy₂_lo.le hy₂_hi] at hheight_eq
        have h3 : h_val k₁ < h_val ⟨k₁.val + 1, hk1₁⟩ := hord_mono (Nat.lt_succ_self k₁.val)
        have hdiff : (q₁.2 - q₂.2) * (h_val ⟨k₁.val + 1, hk1₁⟩ - h_val k₁) = 0 := by linarith
        rcases mul_eq_zero.mp hdiff with hq | h0
        · exact sub_eq_zero.mp hq
        · linarith
      have hp_orig : s(s(ord i₁, ord j₁), s(ord i₂, ord j₂)) =
          s(s(ord i₁', ord j₁'), s(ord i₂', ord j₂')) := by
        rw [← hc₁_1, ← hc₂_1, hval_eq]
      have hpair_eq : ∀ {x₁ y₁ x₂ y₂ : Fin n}, x₁ < y₁ → x₂ < y₂ →
          s(ord x₁, ord y₁) = s(ord x₂, ord y₂) → x₁ = x₂ ∧ y₁ = y₂ := by
        intro x₁ y₁ x₂ y₂ hxy₁ hxy₂ heq
        rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact ⟨ord.injective hx, ord.injective hy⟩
        · exfalso
          have hx' : x₁ = y₂ := ord.injective hx
          have hy' : y₁ = x₂ := ord.injective hy
          rw [hx', hy'] at hxy₁; exact lt_asymm hxy₁ hxy₂
      have hij₁ : i₁ < j₁ := lt_of_le_of_lt hik₁ (lt_of_lt_of_le (Nat.lt_succ_self _) hkj₁)
      have hij₂ : i₂ < j₂ := lt_of_le_of_lt hik₂ (lt_of_lt_of_le (Nat.lt_succ_self _) hkj₂)
      have hij₁' : i₁' < j₁' := lt_of_le_of_lt hik₁' (lt_of_lt_of_le (Nat.lt_succ_self _) hkj₁')
      have hij₂' : i₂' < j₂' := lt_of_le_of_lt hik₂' (lt_of_lt_of_le (Nat.lt_succ_self _) hkj₂')
      have hp_eq : q₁.1 = q₂.1 := by
        rw [hq₁_1, hq₂_1, hsym₁, hsym₂, hsym₁', hsym₂']
        rcases Sym2.eq_iff.mp hp_orig with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · obtain ⟨rfl, rfl⟩ := hpair_eq hij₁ hij₁' hA
          obtain ⟨rfl, rfl⟩ := hpair_eq hij₂ hij₂' hB
          rfl
        · obtain ⟨rfl, rfl⟩ := hpair_eq hij₁ hij₂' hA
          obtain ⟨rfl, rfl⟩ := hpair_eq hij₂ hij₁' hB
          exact Sym2.eq_swap
      exact Subtype.ext (Prod.ext hp_eq hy_eq)
    calc R'.crossingNumber ≤ D'.crossingCount := R'.crossingNumber_le D'
      _ ≤ D.crossingCount := hD'_le
      _ = R.crossingNumber := hD_eq.trans hD₀_eq
  · -- Direction 2: `R.crossingNumber ≤ R'.crossingNumber`.
    obtain ⟨D', hD'_eq⟩ := R'.exists_optimal_drawing
    have hex_strip : ∀ (i j : Fin n), i < j → ∀ y ∈ Icc (h_val i) (h_val j),
        ∃ (k : Fin n) (hik : i ≤ k) (hk1 : k.val + 1 < n)
          (hkj : (⟨k.val + 1, hk1⟩ : Fin n) ≤ j),
          y ∈ Icc (h_val k) (h_val ⟨k.val + 1, hk1⟩) := by
      intro i j hij y hy
      let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ i ≤ k ∧ k < j ∧ h_val k ≤ y
      have hS_ne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hij, hy.1⟩⟩
      let k := S.max' hS_ne
      have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
      have hk1 : k.val + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hk_mem.2.2.1) j.isLt
      have hkj : (⟨k.val + 1, hk1⟩ : Fin n) ≤ j := Nat.succ_le_of_lt hk_mem.2.2.1
      refine ⟨k, hk_mem.2.1, hk1, hkj, hk_mem.2.2.2, ?_⟩
      rcases eq_or_lt_of_le hkj with heq | hlt
      · simpa [heq] using hy.2
      · by_contra hgt
        push Not at hgt
        have hmem' : (⟨k.val + 1, hk1⟩ : Fin n) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hk_mem.2.1 (Nat.le_succ _), hlt,
            hgt.le⟩
        exact Nat.not_succ_le_self k.val (Finset.le_max' S _ hmem')
    let heightToLevel (y : ℝ) : ℝ :=
      if h : ∃ (k : Fin n) (hk1 : k.val + 1 < n), y ∈ Icc (h_val k) (h_val ⟨k.val + 1, hk1⟩) then
        let k := h.choose
        let hk1 := h.choose_spec.choose
        (k.val : ℝ) + (y - h_val k) / (h_val ⟨k.val + 1, hk1⟩ - h_val k)
      else 0
    have hhtl_strip : ∀ {k : Fin n} (hk1 : k.val + 1 < n) {y : ℝ},
        y ∈ Icc (h_val k) (h_val ⟨k.val + 1, hk1⟩) →
        heightToLevel y = (k.val : ℝ) + (y - h_val k) / (h_val ⟨k.val + 1, hk1⟩ - h_val k) := by
      intro k hk1 y hy
      have hex : ∃ (k' : Fin n) (hk1' : k'.val + 1 < n),
          y ∈ Icc (h_val k') (h_val ⟨k'.val + 1, hk1'⟩) := ⟨k, hk1, hy⟩
      dsimp only [heightToLevel]
      simp only [hex, ↓reduceDIte]
      set k' := hex.choose
      set hk1' := hex.choose_spec.choose
      have hy' : y ∈ Icc (h_val k') (h_val ⟨k'.val + 1, hk1'⟩) := hex.choose_spec.choose_spec
      rcases lt_trichotomy k'.val k.val with hlt | heq | hgt
      · have hle : (⟨k'.val + 1, hk1'⟩ : Fin n) ≤ k := Nat.succ_le_of_lt hlt
        have h1 : h_val ⟨k'.val + 1, hk1'⟩ ≤ h_val k := hord_mono.monotone hle
        have hyeq : y = h_val k := le_antisymm (le_trans hy'.2 h1) hy.1
        have h2 : h_val k ≤ h_val ⟨k'.val + 1, hk1'⟩ := by rw [← hyeq]; exact hy'.2
        have hk'eq : k'.val + 1 = k.val := congrArg Fin.val
          (hord_mono.injective (le_antisymm h1 h2))
        have hpos : h_val ⟨k'.val + 1, hk1'⟩ - h_val k' ≠ 0 :=
          sub_ne_zero.mpr (hord_mono (Nat.lt_succ_self k'.val)).ne'
        have hs1 : y - h_val k = 0 := sub_eq_zero.mpr hyeq
        have hs2 : y - h_val k' = h_val ⟨k'.val + 1, hk1'⟩ - h_val k' := by
          have hkfin : k = ⟨k'.val + 1, hk1'⟩ := Fin.ext hk'eq.symm
          rw [hyeq, hkfin]
        change (k'.val : ℝ) + (y - h_val k') / (h_val ⟨k'.val + 1, hk1'⟩ - h_val k') = _
        rw [hs1, zero_div, add_zero, hs2, div_self hpos, ← hk'eq]
        push_cast; ring
      · have hfin : k' = k := Fin.ext heq
        subst hfin; rfl
      · have hle : (⟨k.val + 1, hk1⟩ : Fin n) ≤ k' := Nat.succ_le_of_lt hgt
        have h1 : h_val ⟨k.val + 1, hk1⟩ ≤ h_val k' := hord_mono.monotone hle
        have hyeq : y = h_val k' := le_antisymm (le_trans hy.2 h1) hy'.1
        have h2 : h_val k' ≤ h_val ⟨k.val + 1, hk1⟩ := by rw [← hyeq]; exact hy.2
        have hkeq : k.val + 1 = k'.val := congrArg Fin.val
          (hord_mono.injective (le_antisymm h1 h2))
        have hpos : h_val ⟨k.val + 1, hk1⟩ - h_val k ≠ 0 :=
          sub_ne_zero.mpr (hord_mono (Nat.lt_succ_self k.val)).ne'
        have hs1 : y - h_val k' = 0 := sub_eq_zero.mpr hyeq
        have hs2 : y - h_val k = h_val ⟨k.val + 1, hk1⟩ - h_val k := by
          have hkfin : k' = ⟨k.val + 1, hk1⟩ := Fin.ext hkeq.symm
          rw [hyeq, hkfin]
        change (k'.val : ℝ) + (y - h_val k') / (h_val ⟨k'.val + 1, hk1'⟩ - h_val k') = _
        rw [hs1, zero_div, add_zero, hs2, div_self hpos, ← hkeq]
        push_cast; ring
    have hhtl_mem : ∀ {k : Fin n} (hk1 : k.val + 1 < n) {y : ℝ},
        y ∈ Icc (h_val k) (h_val ⟨k.val + 1, hk1⟩) →
        heightToLevel y ∈ Icc (k.val : ℝ) ((k.val + 1 : ℕ) : ℝ) := by
      intro k hk1 y hy
      rw [hhtl_strip hk1 hy]
      have hpos : 0 < h_val ⟨k.val + 1, hk1⟩ - h_val k :=
        sub_pos.mpr (hord_mono (Nat.lt_succ_self k.val))
      have h0 : 0 ≤ (y - h_val k) / (h_val ⟨k.val + 1, hk1⟩ - h_val k) :=
        div_nonneg (sub_nonneg.mpr hy.1) hpos.le
      have h1 : (y - h_val k) / (h_val ⟨k.val + 1, hk1⟩ - h_val k) ≤ 1 :=
        (div_le_one hpos).mpr (sub_le_sub_right hy.2 _)
      exact ⟨by linarith, by push_cast; linarith⟩
    have hhtl_mem_Ioo : ∀ {k : Fin n} (hk1 : k.val + 1 < n) {y : ℝ},
        y ∈ Ioo (h_val k) (h_val ⟨k.val + 1, hk1⟩) →
        heightToLevel y ∈ Ioo (k.val : ℝ) ((k.val + 1 : ℕ) : ℝ) := by
      intro k hk1 y hy
      rw [hhtl_strip hk1 ⟨hy.1.le, hy.2.le⟩]
      have hpos : 0 < h_val ⟨k.val + 1, hk1⟩ - h_val k :=
        sub_pos.mpr (hord_mono (Nat.lt_succ_self k.val))
      have h0 : 0 < (y - h_val k) / (h_val ⟨k.val + 1, hk1⟩ - h_val k) :=
        div_pos (sub_pos.mpr hy.1) hpos
      have h1 : (y - h_val k) / (h_val ⟨k.val + 1, hk1⟩ - h_val k) < 1 :=
        (div_lt_one hpos).mpr (sub_lt_sub_right hy.2 _)
      exact ⟨by linarith, by push_cast; linarith⟩
    let chainCurve (i j : Fin n) (hadj : R.graph.Adj (ord i) (ord j)) (y : ℝ) : ℝ :=
      if h : ∃ (k : Fin n) (hik : i ≤ k) (hk1 : k.val + 1 < n)
          (hkj : (⟨k.val + 1, hk1⟩ : Fin n) ≤ j),
          y ∈ Icc (h_val k) (h_val ⟨k.val + 1, hk1⟩) then
        let k := h.choose
        let hik := h.choose_spec.choose
        let hk1 := h.choose_spec.choose_spec.choose
        let hkj := h.choose_spec.choose_spec.choose_spec.choose
        D'.xEdge (hstep_adj i j k hadj hik hk1 hkj) (heightToLevel y)
      else 0
    have hchainCurve_strip : ∀ (i j k : Fin n) (hadj : R.graph.Adj (ord i) (ord j))
        (hik : i ≤ k) (hk1 : k.val + 1 < n) (hkj : (⟨k.val + 1, hk1⟩ : Fin n) ≤ j)
        {y : ℝ} (hy : y ∈ Icc (h_val k) (h_val ⟨k.val + 1, hk1⟩)),
        chainCurve i j hadj y = D'.xEdge (hstep_adj i j k hadj hik hk1 hkj) (heightToLevel y) := by
      intro i j k hadj hik hk1 hkj y hy
      have hex : ∃ (k' : Fin n) (hik' : i ≤ k') (hk1' : k'.val + 1 < n)
          (hkj' : (⟨k'.val + 1, hk1'⟩ : Fin n) ≤ j),
          y ∈ Icc (h_val k') (h_val ⟨k'.val + 1, hk1'⟩) := ⟨k, hik, hk1, hkj, hy⟩
      dsimp only [chainCurve]
      simp only [hex, ↓reduceDIte]
      set k' := hex.choose
      set hik' := hex.choose_spec.choose
      set hk1' := hex.choose_spec.choose_spec.choose
      set hkj' := hex.choose_spec.choose_spec.choose_spec.choose
      have hy' : y ∈ Icc (h_val k') (h_val ⟨k'.val + 1, hk1'⟩) :=
        hex.choose_spec.choose_spec.choose_spec.choose_spec
      rcases lt_trichotomy k'.val k.val with hlt | heq | hgt
      · have hle : (⟨k'.val + 1, hk1'⟩ : Fin n) ≤ k := Nat.succ_le_of_lt hlt
        have h1 : h_val ⟨k'.val + 1, hk1'⟩ ≤ h_val k := hord_mono.monotone hle
        have hyeq : y = h_val k := le_antisymm (le_trans hy'.2 h1) hy.1
        have h2 : h_val k ≤ h_val ⟨k'.val + 1, hk1'⟩ := by rw [← hyeq]; exact hy'.2
        have hk'eq : (⟨k'.val + 1, hk1'⟩ : Fin n) = k :=
          hord_mono.injective (le_antisymm h1 h2)
        have hhtl : heightToLevel y = (k.val : ℝ) := by
          rw [hhtl_strip hk1 hy, hyeq, sub_self, zero_div, add_zero]
        rw [hhtl]
        have hl := D'.xEdge_left (hstep_adj i j k hadj hik hk1 hkj)
        have hr := D'.xEdge_right (hstep_adj i j k' hadj hik' hk1' hkj')
        have hl' : D'.xEdge (hstep_adj i j k hadj hik hk1 hkj) (k.val : ℝ) =
            D'.xPos (RefinedVert.chainVert i j hadj k hik (le_trans (Nat.le_succ _) hkj)) := by
          simpa [R', refineGeneric, RefinedVert.chainVert_level] using hl
        have hr' : D'.xEdge (hstep_adj i j k' hadj hik' hk1' hkj') (k.val : ℝ) =
            D'.xPos (RefinedVert.chainVert i j hadj ⟨k'.val + 1, hk1'⟩
              (le_trans hik' (Nat.le_succ _)) hkj') := by
          have hk'v : k'.val + 1 = k.val := congrArg Fin.val hk'eq
          simpa [R', refineGeneric, RefinedVert.chainVert_level, hk'v] using hr
        rw [hl', hr']
        congr 1; simp [hk'eq]
      · have hfin : k' = k := Fin.ext heq
        subst hfin; rfl
      · have hle : (⟨k.val + 1, hk1⟩ : Fin n) ≤ k' := Nat.succ_le_of_lt hgt
        have h1 : h_val ⟨k.val + 1, hk1⟩ ≤ h_val k' := hord_mono.monotone hle
        have hyeq : y = h_val k' := le_antisymm (le_trans hy.2 h1) hy'.1
        have h2 : h_val k' ≤ h_val ⟨k.val + 1, hk1⟩ := by rw [← hyeq]; exact hy.2
        have hkeq : (⟨k.val + 1, hk1⟩ : Fin n) = k' :=
          hord_mono.injective (le_antisymm h1 h2)
        have hhtl : heightToLevel y = (k'.val : ℝ) := by
          rw [hhtl_strip hk1' hy']
          have hsub : y - h_val k' = 0 := sub_eq_zero.mpr hyeq
          rw [hsub, zero_div, add_zero]
        rw [hhtl]
        have hl := D'.xEdge_left (hstep_adj i j k' hadj hik' hk1' hkj')
        have hr := D'.xEdge_right (hstep_adj i j k hadj hik hk1 hkj)
        have hl' : D'.xEdge (hstep_adj i j k' hadj hik' hk1' hkj') (k'.val : ℝ) =
            D'.xPos (RefinedVert.chainVert i j hadj k' hik' (le_trans (Nat.le_succ _) hkj')) := by
          simpa [R', refineGeneric, RefinedVert.chainVert_level] using hl
        have hr' : D'.xEdge (hstep_adj i j k hadj hik hk1 hkj) (k'.val : ℝ) =
            D'.xPos (RefinedVert.chainVert i j hadj ⟨k.val + 1, hk1⟩
              (le_trans hik (Nat.le_succ _)) hkj) := by
          have hkv : k.val + 1 = k'.val := congrArg Fin.val hkeq
          simpa [R', refineGeneric, RefinedVert.chainVert_level, hkv] using hr
        rw [hl', hr']
        congr 1; simp [hkeq]
    have hchainCurve_at : ∀ (i j k : Fin n) (hadj : R.graph.Adj (ord i) (ord j))
        (hij : i < j) (hik : i ≤ k) (hkj : k ≤ j),
        chainCurve i j hadj (h_val k) =
          D'.xPos (RefinedVert.chainVert i j hadj k hik hkj) := by
      intro i j k hadj hij hik hkj
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · have hkm1 : 0 < k.val := lt_of_le_of_lt (Nat.zero_le _) hij
        let k' : Fin n := ⟨k.val - 1, by omega⟩
        have hik' : i ≤ k' := by change i.val ≤ k.val - 1; have : i.val < k.val := hij; omega
        have hk1' : k'.val + 1 < n := by change k.val - 1 + 1 < n; omega
        have hkj' : (⟨k'.val + 1, hk1'⟩ : Fin n) = k :=
          Fin.ext (by change k.val - 1 + 1 = k.val; omega)
        have hmem : h_val k ∈ Icc (h_val k') (h_val ⟨k'.val + 1, hk1'⟩) := by
          rw [hkj']; exact ⟨hord_mono.monotone (by change k.val - 1 ≤ k.val; omega), le_rfl⟩
        rw [hchainCurve_strip i k k' hadj hik' hk1' hkj'.le hmem]
        have hhtl : heightToLevel (h_val k) = (k.val : ℝ) := by
          rw [hhtl_strip hk1' hmem]
          have hpos : h_val ⟨k'.val + 1, hk1'⟩ - h_val k' ≠ 0 :=
            sub_ne_zero.mpr (hord_mono (Nat.lt_succ_self k'.val)).ne'
          rw [hkj'] at hpos ⊢
          rw [div_self hpos]
          have : (k'.val : ℝ) + 1 = (k.val : ℝ) := by
            have : k'.val + 1 = k.val := congrArg Fin.val hkj'
            exact_mod_cast this
          linarith
        rw [hhtl]
        have hr := D'.xEdge_right (hstep_adj i k k' hadj hik' hk1' hkj'.le)
        have hkv : k'.val + 1 = k.val := congrArg Fin.val hkj'
        simpa [R', refineGeneric, RefinedVert.chainVert_level, hkv, hkj'] using hr
      · have hk1 : k.val + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) j.isLt
        have hkj' : (⟨k.val + 1, hk1⟩ : Fin n) ≤ j := Nat.succ_le_of_lt hlt
        have hmem : h_val k ∈ Icc (h_val k) (h_val ⟨k.val + 1, hk1⟩) :=
          ⟨le_rfl, (hord_mono (Nat.lt_succ_self k.val)).le⟩
        rw [hchainCurve_strip i j k hadj hik hk1 hkj' hmem,
          hhtl_strip hk1 hmem, sub_self, zero_div, add_zero]
        have hl := D'.xEdge_left (hstep_adj i j k hadj hik hk1 hkj')
        simpa [R', refineGeneric, RefinedVert.chainVert_level] using hl
    have hchainCurve_cont : ∀ (i j : Fin n) (hadj : R.graph.Adj (ord i) (ord j)) (hij : i < j),
        ContinuousOn (chainCurve i j hadj) (Icc (h_val i) (h_val j)) := by
      suffices h : ∀ (d : ℕ) (i j : Fin n) (hadj : R.graph.Adj (ord i) (ord j))
          (hij : i < j) (k : Fin n), i ≤ k → k ≤ j → k.val - i.val = d →
          ContinuousOn (chainCurve i j hadj) (Icc (h_val i) (h_val k)) by
        intro i j hadj hij
        exact h (j.val - i.val) i j hadj hij j hij.le le_rfl rfl
      intro d
      induction d with
      | zero =>
        intro i j hadj _ k hik _ hd
        have hki : k = i := Fin.ext (by have : i.val ≤ k.val := hik; omega)
        subst hki
        rw [Set.Icc_self]
        exact continuousOn_singleton _ _
      | succ d ih =>
        intro i j hadj hij k hik hkj hd
        have hk_pos : 0 < k.val := by have : i.val ≤ k.val := hik; omega
        let k' : Fin n := ⟨k.val - 1, by omega⟩
        have hik' : i ≤ k' := by change i.val ≤ k.val - 1; have : i.val ≤ k.val := hik; omega
        have hk'j : k' ≤ j := le_trans (by change k.val - 1 ≤ k.val; omega) hkj
        have hk1' : k'.val + 1 < n := by change k.val - 1 + 1 < n; omega
        have hk'eq : (⟨k'.val + 1, hk1'⟩ : Fin n) = k :=
          Fin.ext (by change k.val - 1 + 1 = k.val; omega)
        have hleft := ih i j hadj hij k' hik' hk'j (by change k.val - 1 - i.val = d; omega)
        have hright : ContinuousOn (chainCurve i j hadj) (Icc (h_val k') (h_val k)) := by
          have hcont_lin : ContinuousOn (fun y : ℝ ↦
              (k'.val : ℝ) + (y - h_val k') / (h_val ⟨k'.val + 1, hk1'⟩ - h_val k'))
              (Icc (h_val k') (h_val ⟨k'.val + 1, hk1'⟩)) := by fun_prop
          have hcont_htl : ContinuousOn heightToLevel
              (Icc (h_val k') (h_val ⟨k'.val + 1, hk1'⟩)) :=
            hcont_lin.congr (fun y hy ↦ hhtl_strip hk1' hy)
          have hcont_edge : ContinuousOn
              (fun y ↦ D'.xEdge (hstep_adj i j k' hadj hik' hk1' (hk'eq.le.trans hkj))
                (heightToLevel y))
              (Icc (h_val k') (h_val ⟨k'.val + 1, hk1'⟩)) := by
            refine (D'.xEdge_continuousOn _).comp hcont_htl (fun y hy ↦ ?_)
            obtain ⟨hlo', hhi'⟩ := refineGeneric_lo_hi R ord hadj hik' hk1' (hk'eq.le.trans hkj)
            rw [hlo', hhi']
            exact hhtl_mem hk1' hy
          rw [← hk'eq]
          exact hcont_edge.congr (fun y hy ↦
            hchainCurve_strip i j k' hadj hik' hk1' (hk'eq.le.trans hkj) hy)
        have hunion : Icc (h_val i) (h_val k') ∪ Icc (h_val k') (h_val k) =
            Icc (h_val i) (h_val k) :=
          Set.Icc_union_Icc_eq_Icc (hord_mono.monotone hik')
            (hord_mono.monotone (by change k.val - 1 ≤ k.val; omega))
        rw [← hunion]
        exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
    let D : ReebDrawing R :=
      { xPos := fun v ↦ D'.xPos (.orig (ord.symm v))
        pos_injective := fun _ _ huv ↦ hGen.height_injective (congrArg Prod.snd huv)
        xEdge := fun u v hadj y ↦
          if ord.symm u < ord.symm v then
            chainCurve (ord.symm u) (ord.symm v) (by simpa using hadj) y
          else
            chainCurve (ord.symm v) (ord.symm u) (by simpa using hadj.symm) y
        xEdge_symm := fun u v hadj y _ ↦ by
          have hne : ord.symm u ≠ ord.symm v := ord.symm.injective.ne hadj.ne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp [hlt, not_lt.mpr hlt.le]
          · simp [hgt, not_lt.mpr hgt.le]
        xEdge_continuousOn := fun u v hadj ↦ by
          have hne : ord.symm u ≠ ord.symm v := ord.symm.injective.ne hadj.ne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp only [hlt, ↓reduceIte]
            obtain ⟨hlo, hhi⟩ := hR_lo_hi hlt
            have hlo' : R.lo u v = h_val (ord.symm u) := by simpa using hlo
            have hhi' : R.hi u v = h_val (ord.symm v) := by simpa using hhi
            rw [hlo', hhi']
            exact hchainCurve_cont (ord.symm u) (ord.symm v) (by simpa using hadj) hlt
          · simp only [not_lt.mpr hgt.le, ↓reduceIte]
            obtain ⟨hlo, hhi⟩ := hR_lo_hi hgt
            have hlo' : R.lo u v = h_val (ord.symm v) := by
              rw [ReebGraph.lo_symm]; simpa using hlo
            have hhi' : R.hi u v = h_val (ord.symm u) := by
              rw [ReebGraph.hi_symm]; simpa using hhi
            rw [hlo', hhi']
            exact hchainCurve_cont (ord.symm v) (ord.symm u) (by simpa using hadj.symm) hgt
        xEdge_left := fun u v hadj ↦ by
          have hne : ord.symm u ≠ ord.symm v := ord.symm.injective.ne hadj.ne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp only [hlt, ↓reduceIte]
            have heq : R.height u = h_val (ord.symm u) := by simp [h_val]
            rw [heq, hchainCurve_at _ _ _ _ hlt le_rfl hlt.le, RefinedVert.chainVert_left]
          · simp only [not_lt.mpr hgt.le, ↓reduceIte]
            have heq : R.height u = h_val (ord.symm u) := by simp [h_val]
            rw [heq, hchainCurve_at _ _ _ _ hgt hgt.le le_rfl,
              RefinedVert.chainVert_right _ _ _ hgt]
        xEdge_right := fun u v hadj ↦ by
          have hne : ord.symm u ≠ ord.symm v := ord.symm.injective.ne hadj.ne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp only [hlt, ↓reduceIte]
            have heq : R.height v = h_val (ord.symm v) := by simp [h_val]
            rw [heq, hchainCurve_at _ _ _ _ hlt hlt.le le_rfl,
              RefinedVert.chainVert_right _ _ _ hlt]
          · simp only [not_lt.mpr hgt.le, ↓reduceIte]
            have heq : R.height v = h_val (ord.symm v) := by simp [h_val]
            rw [heq, hchainCurve_at _ _ _ _ hgt le_rfl hgt.le, RefinedVert.chainVert_left]
        xEdge_ne_vertex := fun u v hadj w hlo hhi ↦ by
          have hne : ord.symm u ≠ ord.symm v := ord.symm.injective.ne hadj.ne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp only [hlt, ↓reduceIte]
            obtain ⟨hloR, hhiR⟩ := hR_lo_hi hlt
            have hlo' : h_val (ord.symm u) < h_val (ord.symm w) := by
              have h1 : R.lo u v = h_val (ord.symm u) := by simpa using hloR
              simpa [h_val, h1] using hlo
            have hhi' : h_val (ord.symm w) < h_val (ord.symm v) := by
              have h1 : R.hi u v = h_val (ord.symm v) := by simpa using hhiR
              simpa [h_val, h1] using hhi
            have hik : ord.symm u < ord.symm w := hord_mono.lt_iff_lt.mp hlo'
            have hkj : ord.symm w < ord.symm v := hord_mono.lt_iff_lt.mp hhi'
            have heq : R.height w = h_val (ord.symm w) := by simp [h_val]
            rw [heq, hchainCurve_at _ _ _ _ hlt hik.le hkj.le,
              RefinedVert.chainVert_sub _ _ _ _ hik hkj]
            exact D'.xPos_ne_of_height_eq (by intro h; cases h) rfl
          · simp only [not_lt.mpr hgt.le, ↓reduceIte]
            obtain ⟨hloR, hhiR⟩ := hR_lo_hi hgt
            have hlo' : h_val (ord.symm v) < h_val (ord.symm w) := by
              have h1 : R.lo u v = h_val (ord.symm v) := by
                rw [ReebGraph.lo_symm]; simpa using hloR
              simpa [h_val, h1] using hlo
            have hhi' : h_val (ord.symm w) < h_val (ord.symm u) := by
              have h1 : R.hi u v = h_val (ord.symm u) := by
                rw [ReebGraph.hi_symm]; simpa using hhiR
              simpa [h_val, h1] using hhi
            have hik : ord.symm v < ord.symm w := hord_mono.lt_iff_lt.mp hlo'
            have hkj : ord.symm w < ord.symm u := hord_mono.lt_iff_lt.mp hhi'
            have heq : R.height w = h_val (ord.symm w) := by simp [h_val]
            rw [heq, hchainCurve_at _ _ _ _ hgt hik.le hkj.le,
              RefinedVert.chainVert_sub _ _ _ _ hik hkj]
            exact D'.xPos_ne_of_height_eq (by intro h; cases h) rfl }
    have hD_le : D.crossingCount ≤ D'.crossingCount := by
      have hex_back : ∀ q ∈ D.crossingSet,
          ∃ q' ∈ D'.crossingSet, q'.2 = heightToLevel q.2 ∧
            ∃ (i₁ j₁ i₂ j₂ k : Fin n) (ha₁ : R.graph.Adj (ord i₁) (ord j₁))
              (ha₂ : R.graph.Adj (ord i₂) (ord j₂))
              (hik₁ : i₁ ≤ k) (hk1 : k.val + 1 < n) (hkj₁ : (⟨k.val + 1, hk1⟩ : Fin n) ≤ j₁)
              (hik₂ : i₂ ≤ k) (hkj₂ : (⟨k.val + 1, hk1⟩ : Fin n) ≤ j₂),
              q.1 = s(s(ord i₁, ord j₁), s(ord i₂, ord j₂)) ∧
              q'.1 = s(s(RefinedVert.chainVert i₁ j₁ ha₁ k hik₁ (le_trans (Nat.le_succ _) hkj₁),
                RefinedVert.chainVert i₁ j₁ ha₁ ⟨k.val +
                  1, hk1⟩ (le_trans hik₁ (Nat.le_succ _)) hkj₁),
                s(RefinedVert.chainVert i₂ j₂ ha₂ k hik₂ (le_trans (Nat.le_succ _) hkj₂),
                RefinedVert.chainVert i₂ j₂ ha₂ ⟨k.val +
                  1, hk1⟩ (le_trans hik₂ (Nat.le_succ _)) hkj₂)) ∧
              q.2 ∈ Ioo (h_val k) (h_val ⟨k.val + 1, hk1⟩) := by
        rintro ⟨p, y⟩ hq
        rw [ReebDrawing.mem_crossingSet_iff, ReebDrawing.edgeCrossesAt_iff] at hq
        rcases hq with ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
        have hori : ∀ {u v : V} (h : R.graph.Adj u v),
            ∃ (i j : Fin n) (_ : i < j) (ha : R.graph.Adj (ord i) (ord j)),
              s(u, v) = s(ord i, ord j) ∧ R.lo u v = h_val i ∧ R.hi u v = h_val j ∧
              D.xEdge h y = chainCurve i j ha y := by
          intro u v h
          have hne' : ord.symm u ≠ ord.symm v := ord.symm.injective.ne h.ne
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · obtain ⟨hloR, hhiR⟩ := hR_lo_hi hlt
            refine ⟨ord.symm u, ord.symm v, hlt, by simpa using h, by simp,
              by simpa using hloR, by simpa using hhiR, ?_⟩
            dsimp only [D]; simp only [hlt, ↓reduceIte]
          · obtain ⟨hloR, hhiR⟩ := hR_lo_hi hgt
            refine ⟨ord.symm v, ord.symm u, hgt, by simpa using h.symm, by simp [Sym2.eq_swap],
              by rw [ReebGraph.lo_symm]; simpa using hloR,
              by rw [ReebGraph.hi_symm]; simpa using hhiR, ?_⟩
            dsimp only [D]; simp only [not_lt.mpr hgt.le, ↓reduceIte]
        obtain ⟨i₁, j₁, hij₁, ha₁, hs₁, hlo₁', hhi₁', hx₁⟩ := hori h₁
        obtain ⟨i₂, j₂, hij₂, ha₂, hs₂, hlo₂', hhi₂', hx₂⟩ := hori h₂
        rw [hlo₁'] at hlo₁; rw [hhi₁'] at hhi₁; rw [hlo₂'] at hlo₂; rw [hhi₂'] at hhi₂
        rw [hx₁, hx₂] at hx
        obtain ⟨k, hik₁, hk1, hkj₁, hy_Icc⟩ := hex_strip i₁ j₁ hij₁ y ⟨hlo₁.le, hhi₁.le⟩
        have hy_not_val : ∀ m : Fin n, y ≠ h_val m := by
          intro m hmy
          subst hmy
          have hm₁ : i₁ < m ∧ m < j₁ := ⟨hord_mono.lt_iff_lt.mp hlo₁, hord_mono.lt_iff_lt.mp hhi₁⟩
          have hm₂ : i₂ < m ∧ m < j₂ := ⟨hord_mono.lt_iff_lt.mp hlo₂, hord_mono.lt_iff_lt.mp hhi₂⟩
          rw [hchainCurve_at i₁ j₁ m ha₁ hij₁ hm₁.1.le hm₁.2.le,
            hchainCurve_at i₂ j₂ m ha₂ hij₂ hm₂.1.le hm₂.2.le,
            RefinedVert.chainVert_sub _ _ _ _ hm₁.1 hm₁.2,
            RefinedVert.chainVert_sub _ _ _ _ hm₂.1 hm₂.2] at hx
          have hsub_eq : RefinedVert.sub i₁ j₁ m ha₁ hm₁.1 hm₁.2 =
              RefinedVert.sub i₂ j₂ m ha₂ hm₂.1 hm₂.2 :=
            D'.pos_injective (Prod.ext hx rfl)
          cases hsub_eq
          exact hne (hs₁.trans hs₂.symm)
        have hy_Ioo : y ∈ Ioo (h_val k) (h_val ⟨k.val + 1, hk1⟩) :=
          ⟨lt_of_le_of_ne hy_Icc.1 (hy_not_val k).symm,
           lt_of_le_of_ne hy_Icc.2 (hy_not_val ⟨k.val + 1, hk1⟩)⟩
        have hik₂ : i₂ ≤ k := by
          by_contra hlt; push Not at hlt
          have h1 : (⟨k.val + 1, hk1⟩ : Fin n) ≤ i₂ := Nat.succ_le_of_lt hlt
          have := hord_mono.monotone h1; linarith [hy_Ioo.2]
        have hkj₂ : (⟨k.val + 1, hk1⟩ : Fin n) ≤ j₂ := by
          by_contra hlt; push Not at hlt
          have h1 : j₂ ≤ k := Nat.le_of_lt_succ hlt
          have := hord_mono.monotone h1; linarith [hy_Ioo.1]
        rw [hchainCurve_strip i₁ j₁ k ha₁ hik₁ hk1 hkj₁ hy_Icc,
          hchainCurve_strip i₂ j₂ k ha₂ hik₂ hk1 hkj₂ hy_Icc] at hx
        have hne_sub : s(RefinedVert.chainVert i₁ j₁ ha₁ k hik₁ (le_trans (Nat.le_succ _) hkj₁),
            RefinedVert.chainVert i₁ j₁ ha₁ ⟨k.val + 1, hk1⟩ (le_trans hik₁ (Nat.le_succ _)) hkj₁) ≠
            s(RefinedVert.chainVert i₂ j₂ ha₂ k hik₂ (le_trans (Nat.le_succ _) hkj₂),
            RefinedVert.chainVert i₂ j₂ ha₂ ⟨k.val +
              1, hk1⟩ (le_trans hik₂ (Nat.le_succ _)) hkj₂) := by
          intro hEq
          obtain ⟨rfl, rfl, _⟩ := owner_unique ha₁ ha₂ hik₁ hk1 hkj₁ hik₂ hk1 hkj₂ rfl hEq
          exact hne (hs₁.trans hs₂.symm)
        have hhtl_ioo := hhtl_mem_Ioo hk1 hy_Ioo
        have hmemD' : (s(s(RefinedVert.chainVert i₁ j₁ ha₁ k hik₁ (le_trans (Nat.le_succ _) hkj₁),
              RefinedVert.chainVert i₁ j₁ ha₁ ⟨k.val +
                1, hk1⟩ (le_trans hik₁ (Nat.le_succ _)) hkj₁),
              s(RefinedVert.chainVert i₂ j₂ ha₂ k hik₂ (le_trans (Nat.le_succ _) hkj₂),
              RefinedVert.chainVert i₂ j₂ ha₂ ⟨k.val +
                1, hk1⟩ (le_trans hik₂ (Nat.le_succ _)) hkj₂)),
              heightToLevel y) ∈ D'.crossingSet := by
          rw [ReebDrawing.mem_crossingSet_iff,
            D'.edgeCrossesAt_mk_iff (hstep_adj i₁ j₁ k ha₁ hik₁ hk1 hkj₁)
              (hstep_adj i₂ j₂ k ha₂ hik₂ hk1 hkj₂)]
          obtain ⟨hlo1', hhi1'⟩ := refineGeneric_lo_hi R ord ha₁ hik₁ hk1 hkj₁
          obtain ⟨hlo2', hhi2'⟩ := refineGeneric_lo_hi R ord ha₂ hik₂ hk1 hkj₂
          rw [hlo1', hhi1', hlo2', hhi2']
          exact ⟨hne_sub, hhtl_ioo.1, hhtl_ioo.2, hhtl_ioo.1, hhtl_ioo.2, hx⟩
        exact ⟨_, hmemD', rfl, i₁, j₁, i₂, j₂, k, ha₁, ha₂, hik₁, hk1, hkj₁, hik₂, hkj₂,
          by rw [hs₁, hs₂], rfl, hy_Ioo⟩
      let ψ : D.crossingSet → D'.crossingSet := fun q ↦
        ⟨(hex_back q.1 q.2).choose, (hex_back q.1 q.2).choose_spec.1⟩
      refine ReebDrawing.crossingCount_le_of_inj D D' ψ ?_
      intro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hEq
      have hspec₁ := (hex_back q₁ hq₁).choose_spec
      have hspec₂ := (hex_back q₂ hq₂).choose_spec
      have hval_eq : (hex_back q₁ hq₁).choose = (hex_back q₂ hq₂).choose :=
        congrArg Subtype.val hEq
      obtain ⟨i₁, j₁, i₂, j₂, k, ha₁, ha₂, hik₁, hk1, hkj₁, hik₂, hkj₂,
        hq₁_1, hc₁_1, hy₁_ioo⟩ := hspec₁.2.2
      obtain ⟨i₁', j₁', i₂', j₂', k', ha₁', ha₂', hik₁', hk1', hkj₁', hik₂', hkj₂',
        hq₂_1, hc₂_1, hy₂_ioo⟩ := hspec₂.2.2
      have hhtl_eq : heightToLevel q₁.2 = heightToLevel q₂.2 := by
        rw [← hspec₁.2.1, ← hspec₂.2.1, hval_eq]
      have hk_eq : k = k' := by
        have h1 := hhtl_mem_Ioo hk1 hy₁_ioo
        have h2 := hhtl_mem_Ioo hk1' hy₂_ioo
        rw [hhtl_eq] at h1
        apply Fin.ext
        have ha : k.val < k'.val + 1 := Nat.cast_lt.mp (lt_trans h1.1 h2.2)
        have hb : k'.val < k.val + 1 := Nat.cast_lt.mp (lt_trans h2.1 h1.2)
        omega
      subst hk_eq
      have hy_eq : q₁.2 = q₂.2 := by
        rw [hhtl_strip hk1 ⟨hy₁_ioo.1.le, hy₁_ioo.2.le⟩,
          hhtl_strip hk1 ⟨hy₂_ioo.1.le, hy₂_ioo.2.le⟩] at hhtl_eq
        have hpos : h_val ⟨k.val + 1, hk1⟩ - h_val k ≠ 0 :=
          sub_ne_zero.mpr (hord_mono (Nat.lt_succ_self k.val)).ne'
        have hdiv : (q₁.2 - h_val k) / (h_val ⟨k.val + 1, hk1⟩ - h_val k) =
            (q₂.2 - h_val k) / (h_val ⟨k.val + 1, hk1⟩ - h_val k) := by linarith
        have hnum := (div_left_inj₀ hpos).mp hdiv
        linarith
      have hc_eq : (hex_back q₁ hq₁).choose.1 = (hex_back q₂ hq₂).choose.1 :=
        congrArg Prod.fst hval_eq
      rw [hc₁_1, hc₂_1] at hc_eq
      have hp_eq : q₁.1 = q₂.1 := by
        rw [hq₁_1, hq₂_1]
        rcases Sym2.eq_iff.mp hc_eq with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · obtain ⟨rfl, rfl, _⟩ := owner_unique ha₁ ha₁' hik₁ hk1 hkj₁ hik₁' hk1 hkj₁' rfl hA
          obtain ⟨rfl, rfl, _⟩ := owner_unique ha₂ ha₂' hik₂ hk1 hkj₂ hik₂' hk1 hkj₂' rfl hB
          rfl
        · obtain ⟨rfl, rfl, _⟩ := owner_unique ha₁ ha₂' hik₁ hk1 hkj₁ hik₂' hk1 hkj₂' rfl hA
          obtain ⟨rfl, rfl, _⟩ := owner_unique ha₂ ha₁' hik₂ hk1 hkj₂ hik₁' hk1 hkj₁' rfl hB
          exact Sym2.eq_swap
      exact Subtype.ext (Prod.ext hp_eq hy_eq)
    calc R.crossingNumber ≤ D.crossingCount := R.crossingNumber_le D
      _ ≤ D'.crossingCount := hD_le
      _ = R'.crossingNumber := hD'_eq

end Papers.arxiv_2504_21329
