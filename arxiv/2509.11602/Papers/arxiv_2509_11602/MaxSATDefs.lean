module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Migita, Kyotaro Uehata, Tomohiro
   I, "On the Smallest Size of Internal Collage Systems", arXiv:2509.11602,
   https://arxiv.org/abs/2509.11602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2509_11602.Defs

import Mathlib.Tactic.Linarith

/-!
# Section 4 Partial MAX-SAT Encoding Definitions

This module defines the `PartialMaxSAT` carrier on top of `Cslib.Logic.PL.CNF`, the Sinz (2005)
sequential-counter at-most-one encoding (`main.tex:524`), the Boolean variable alphabet `ICSVar`
(`main.tex:460-481`), the literal Section 4 constraints (`literalICSMaxSAT`, `main.tex:486-612`),
and the sharp repaired formulation (`icsMaxSAT`) adding the missing end-boundary implication
`q_{i',ℓ'} → p_{i'+ℓ'}` in Eq. (7) and depth upper bound `¬depth_{i,1,n}` in Eqs. (10)–(14).

## Main definitions

* `Papers.arxiv_2509_11602.PartialMaxSAT`: Partial MAX-SAT instance (`hard`, `soft : CNF V`)
  with literal-occurrence size `totalSize` and optimum `opt`.
* `Papers.arxiv_2509_11602.ICSVar`: 0-indexed Boolean variables for Section 4.
* `Papers.arxiv_2509_11602.sinzAtMostOne`: linear-size Sinz (2005) at-most-one CNF encoding.
* `Papers.arxiv_2509_11602.literalICSMaxSAT`: literal paper constraints Eqs. (1)–(14).
* `Papers.arxiv_2509_11602.icsMaxSAT`: sharp repaired `O(n^4)` Partial MAX-SAT formulation.
-/

public section

namespace Papers.arxiv_2509_11602

open Cslib.Logic.PL

section MaxSATBasics

variable {V : Type*}

/-- A Partial MAX-SAT instance over variable type `V`, consisting of hard CNF clauses (all must
hold) and soft CNF clauses (whose unsatisfied count is minimized). -/
@[ext]
structure PartialMaxSAT (V : Type*) where
  /-- Hard clauses that every feasible assignment must satisfy. -/
  hard : CNF V
  /-- Soft clauses whose number of unsatisfied clauses is minimized. -/
  soft : CNF V

/-- Total literal-occurrence size of a Partial MAX-SAT instance (`main.tex:649-651`). -/
def PartialMaxSAT.totalSize (M : PartialMaxSAT V) : ℕ :=
  M.hard.vars.length + M.soft.vars.length

/-- Minimum number of unsatisfied soft clauses over all hard-satisfying assignments. -/
noncomputable def PartialMaxSAT.opt (M : PartialMaxSAT V) : ℕ :=
  sInf { k : ℕ | ∃ σ : V → Bool, M.hard.eval σ = true ∧ M.soft.countUnsat σ = k }

theorem PartialMaxSAT.totalSize_eq (M : PartialMaxSAT V) :
    M.totalSize = M.hard.vars.length + M.soft.vars.length := by rfl

theorem PartialMaxSAT.opt_eq (M : PartialMaxSAT V) :
    M.opt = sInf { k : ℕ | ∃ σ : V → Bool, M.hard.eval σ = true ∧ M.soft.countUnsat σ = k } := by
  rfl

theorem PartialMaxSAT.opt_le (M : PartialMaxSAT V) {σ : V → Bool}
    (h : M.hard.eval σ = true) : M.opt ≤ M.soft.countUnsat σ :=
  Nat.sInf_le ⟨σ, h, rfl⟩

/-- Helper lemma: literal-occurrence count (`vars.length`) of appended CNFs adds. -/
theorem cnf_vars_append (φ ψ : CNF V) :
    (φ ++ ψ).vars.length = φ.vars.length + ψ.vars.length := by
  simp [CNF.length_vars]

private theorem sum_map_const {ι : Type*} (l : List ι) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
    omega

/-- Helper lemma: literal-occurrence count of `flatMap` equals the sum of component sizes. -/
theorem cnf_vars_flatMap {ι : Type*} (l : List ι) (f : ι → CNF V) :
    (CNF.vars (l.flatMap f)).length = (l.map fun x => (f x).vars.length).sum := by
  induction l with
  | nil => simp [CNF.length_vars]
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [cnf_vars_append, ih]

/-- Helper lemma: upper bound on `vars.length` of `flatMap` when each piece has size `≤ B`. -/
theorem cnf_vars_flatMap_le {ι : Type*} (l : List ι) (f : ι → CNF V) (B : ℕ)
    (hB : ∀ x ∈ l, (f x).vars.length ≤ B) :
    (CNF.vars (l.flatMap f)).length ≤ l.length * B := by
  induction l with
  | nil => simp [CNF.length_vars]
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_cons, Nat.succ_mul]
    rw [cnf_vars_append]
    have ha := hB a List.mem_cons_self
    have htl := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    omega

/-- Helper lemma: `countUnsat` on `φ ++ ψ` adds. -/
private theorem countUnsat_append (σ : V → Bool) (φ ψ : CNF V) :
    (φ ++ ψ).countUnsat σ = φ.countUnsat σ + ψ.countUnsat σ := by
  simp [CNF.countUnsat]

/-- Helper lemma: `countUnsat` of negated unit clauses `[((v, false))]` counts variables assigned
`true`. -/
theorem countUnsat_negUnitMap {ι : Type*} (σ : V → Bool) (l : List ι) (g : ι → V) :
    CNF.countUnsat σ (l.map fun x => ([(g x, false)] : Clause V)) =
      l.countP (fun x => σ (g x)) := by
  induction l with
  | nil => simp [CNF.countUnsat]
  | cons a tl ih =>
    simp only [List.map_cons, CNF.countUnsat, List.countP_cons, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false] at ih ⊢
    cases h : σ (g a) <;> simp [ih]

/-- CNF encoding of `v ↔ ∀ l ∈ lits, l.eval σ = true`. -/
@[expose] def equivConj (v : V) (lits : List (Literal V)) : CNF V :=
  (lits.map fun l => [(v, false), l]) ++ [((v, true) :: lits.map Std.Sat.Literal.negate)]

theorem eval_equivConj (σ : V → Bool) (v : V) (lits : List (Literal V)) :
    (equivConj v lits).eval σ = true ↔
      (σ v = true ↔ ∀ l ∈ lits, σ l.1 = l.2) := by
  simp only [equivConj, CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff,
    CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_eq_true_iff, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map]
  constructor
  · rintro ⟨hfwd, hbwd⟩
    constructor
    · intro hv l hl
      rcases hfwd l hl with ⟨l', rfl | rfl, hev⟩
      · simp [hv] at hev
      · exact hev
    · intro hall
      rcases hbwd with ⟨l', rfl | ⟨l, hl, rfl⟩, hev⟩
      · exact hev
      · have h1 := hall l hl
        simp only [Std.Sat.Literal.negate] at hev
        rw [h1] at hev; cases l.2 <;> simp at hev
  · intro hiff
    refine ⟨fun l hl => ?_, ?_⟩
    · by_cases hv : σ v = true
      · exact ⟨l, Or.inr rfl, hiff.mp hv l hl⟩
      · exact ⟨(v, false), Or.inl rfl, by cases h : σ v <;> simp_all⟩
    · by_cases hv : σ v = true
      · exact ⟨(v, true), Or.inl rfl, hv⟩
      · have hnot : ¬ ∀ l ∈ lits, σ l.1 = l.2 := fun hall => hv (hiff.mpr hall)
        push Not at hnot
        obtain ⟨l, hl, hne⟩ := hnot
        refine ⟨l.negate, Or.inr ⟨l, hl, rfl⟩, ?_⟩
        simp only [Std.Sat.Literal.negate]
        cases hl1 : σ l.1 <;> cases hl2 : l.2 <;> simp_all

theorem vars_equivConj_le (v : V) (lits : List (Literal V)) :
    (equivConj v lits).vars.length = 3 * lits.length + 1 := by
  unfold equivConj
  rw [cnf_vars_append]
  have h1 : (CNF.vars (lits.map fun l => ([(v, false), l] : Clause V))).length =
      2 * lits.length := by
    rw [CNF.length_vars, List.map_map]
    have h2 : (lits.map (List.length ∘ fun l => ([(v, false), l] : Clause V))) =
        lits.map (fun _ => 2) := by
      congr 1
    rw [h2, sum_map_const]; omega
  have h2 : (CNF.vars [((v, true) :: lits.map Std.Sat.Literal.negate)]).length =
      lits.length + 1 := by
    simp [CNF.length_vars]
  rw [h1, h2]
  omega

/-- CNF encoding of `v ↔ ∃ w ∈ vs, σ w = true`. -/
@[expose] def equivDisj (v : V) (vs : List V) : CNF V :=
  ((v, false) :: vs.map fun w => (w, true)) :: (vs.map fun w => [(w, false), (v, true)])

theorem eval_equivDisj (σ : V → Bool) (v : V) (vs : List V) :
    (equivDisj v vs).eval σ = true ↔
      (σ v = true ↔ ∃ w ∈ vs, σ w = true) := by
  simp only [equivDisj, CNF.eval_cons, Bool.and_eq_true, CNF.eval_map_eq_true_iff,
    Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
  constructor
  · rintro ⟨hfwd, hbwd⟩
    constructor
    · intro hv
      rcases hfwd with ⟨l', rfl | ⟨w, hw, rfl⟩, hev⟩
      · simp [hv] at hev
      · exact ⟨w, hw, hev⟩
    · rintro ⟨w, hw, hwt⟩
      rcases hbwd w hw with ⟨l', rfl | rfl, hev⟩
      · simp [hwt] at hev
      · exact hev
  · intro hiff
    refine ⟨?_, fun w hw => ?_⟩
    · by_cases hv : σ v = true
      · obtain ⟨w, hw, hwt⟩ := hiff.mp hv
        exact ⟨(w, true), Or.inr ⟨w, hw, rfl⟩, hwt⟩
      · exact ⟨(v, false), Or.inl rfl, by cases h : σ v <;> simp_all⟩
    · by_cases hwt : σ w = true
      · exact ⟨(v, true), Or.inr rfl, hiff.mpr ⟨w, hw, hwt⟩⟩
      · exact ⟨(w, false), Or.inl rfl, by cases h : σ w <;> simp_all⟩

theorem vars_equivDisj (v : V) (vs : List V) :
    (equivDisj v vs).vars.length = 3 * vs.length + 1 := by
  rw [equivDisj, CNF.length_vars, List.map_cons, List.sum_cons, List.length_cons,
    List.length_map, List.map_map]
  have h2 : (vs.map (List.length ∘ fun w => ([(w, false), (v, true)] : Clause V))) =
      vs.map (fun _ => 2) := by
    congr 1
  rw [h2, sum_map_const]; omega

/-- Sinz (2005) sequential-counter CNF encoding of `∑_{v ∈ xs} v ≤ 1` (`main.tex:524`). -/
@[expose] def sinzAtMostOne (xs : List V) (aux : ℕ → V) : CNF V :=
  match xs with
  | [] => []
  | [_] => []
  | x₀ :: rest =>
      let m := rest.length + 1
      ([(x₀, false), (aux 0, true)] ::
        ((List.range (m - 2)).flatMap fun k =>
          let j := k + 1
          let xj := (x₀ :: rest)[j]?.getD x₀
          [[(xj, false), (aux j, true)],
           [(aux (j - 1), false), (aux j, true)],
           [(xj, false), (aux (j - 1), false)]])) ++
      [[((x₀ :: rest)[m - 1]?.getD x₀, false), (aux (m - 2), false)]]

theorem vars_sinzAtMostOne_le (xs : List V) (aux : ℕ → V) :
    (sinzAtMostOne xs aux).vars.length ≤ 6 * xs.length := by
  cases xs with
  | nil => simp [sinzAtMostOne, CNF.length_vars]
  | cons x₀ rest =>
    cases rest with
    | nil => simp [sinzAtMostOne, CNF.length_vars]
    | cons x₁ tl =>
      unfold sinzAtMostOne
      rw [cnf_vars_append]
      let f : ℕ → CNF V := fun k =>
        let j := k + 1
        let xj := (x₀ :: x₁ :: tl)[j]?.getD x₀
        [[(xj, false), (aux j, true)],
         [(aux (j - 1), false), (aux j, true)],
         [(xj, false), (aux (j - 1), false)]]
      have hfm : (CNF.vars ((List.range ((x₁ :: tl).length + 1 - 2)).flatMap f)).length ≤
          ((x₁ :: tl).length + 1 - 2) * 6 := by
        have h := cnf_vars_flatMap_le (List.range ((x₁ :: tl).length + 1 - 2)) f 6
          (fun _ _ => by simp [f, CNF.length_vars])
        simpa [List.length_range] using h
      have h1 : (CNF.vars ([(x₀, false), (aux 0, true)] ::
          (List.range ((x₁ :: tl).length + 1 - 2)).flatMap f)).length =
          2 + (CNF.vars ((List.range ((x₁ :: tl).length + 1 - 2)).flatMap f)).length := by
        simp [CNF.length_vars]
      have h2 : (CNF.vars [[((x₀ :: x₁ :: tl)[(x₁ :: tl).length + 1 - 1]?.getD x₀, false),
          (aux ((x₁ :: tl).length + 1 - 2), false)]]).length = 2 := by
        simp [CNF.length_vars]
      change (CNF.vars ([(x₀, false), (aux 0, true)] ::
          (List.range ((x₁ :: tl).length + 1 - 2)).flatMap f)).length +
        (CNF.vars [[((x₀ :: x₁ :: tl)[(x₁ :: tl).length + 1 - 1]?.getD x₀, false),
          (aux ((x₁ :: tl).length + 1 - 2), false)]]).length ≤ _
      rw [h1, h2]
      simp only [List.length_cons] at hfm ⊢
      omega

theorem sinzAtMostOne_sound {xs : List V} {aux : ℕ → V} {σ : V → Bool}
    (heval : (sinzAtMostOne xs aux).eval σ = true) :
    ∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j →
      σ xs[i] = true → σ xs[j] = true → False := by
  cases xs with
  | nil => intro _ _ hi; simp at hi
  | cons x₀ rest =>
    cases rest with
    | nil => intro i j hi hj hij; simp at hi hj; omega
    | cons x₁ tl =>
      simp only [sinzAtMostOne, CNF.eval_append, CNF.eval_cons, CNF.eval_nil,
        CNF.eval_flatMap_eq_true_iff, List.mem_range, Bool.and_eq_true, Bool.and_true] at heval
      set L := x₀ :: x₁ :: tl
      have hm : L.length = (x₁ :: tl).length + 1 := rfl
      obtain ⟨⟨hc0, hmid⟩, hlast⟩ := heval
      have h0 : σ L[0] = true → σ (aux 0) = true := by
        simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false,
          Bool.or_eq_true, beq_iff_eq] at hc0
        intro h; rcases hc0 with h1 | h2
        · simp only [L, List.getElem_cons_zero] at h; rw [h] at h1; cases h1
        · exact h2
      have hmid_spec : ∀ k (hk : k < L.length - 2),
          (σ (L[k + 1]'(by omega)) = true → σ (aux (k + 1)) = true) ∧
          (σ (aux k) = true → σ (aux (k + 1)) = true) ∧
          (σ (L[k + 1]'(by omega)) = true → σ (aux k) = true → False) := by
        intro k hk
        have hck := hmid k (by rw [hm] at hk; exact hk)
        have hget : L[k + 1]?.getD x₀ = L[k + 1]'(by omega) := by
          rw [List.getElem?_eq_getElem (by omega)]; rfl
        simp only [L, hget, Nat.add_sub_cancel, Clause.eval_cons, Clause.eval_nil,
          Literal.eval_mk, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hck
        obtain ⟨h1, h2, h3⟩ := hck
        refine ⟨fun ht => ?_, fun ht => ?_, fun ht1 ht2 => ?_⟩
        · rcases h1 with h1' | h1'
          · rw [ht] at h1'; cases h1'
          · exact h1'
        · rcases h2 with h2' | h2'
          · rw [ht] at h2'; cases h2'
          · exact h2'
        · rcases h3 with h3' | h3'
          · rw [ht1] at h3'; cases h3'
          · rw [ht2] at h3'; cases h3'
      have hlast_spec : σ (L[L.length - 1]'(by simp [L])) = true →
          σ (aux (L.length - 2)) = true → False := by
        have hget : L[L.length - 1]?.getD x₀ = L[L.length - 1]'(by simp [L]) := by
          rw [List.getElem?_eq_getElem (by simp [L])]; rfl
        simp only [L, ← hm, hget, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
          Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hlast
        intro ht1 ht2
        rcases hlast with h1 | h2
        · rw [ht1] at h1; cases h1
        · rw [ht2] at h2; cases h2
      have haux_true : ∀ i j (hij : i ≤ j) (hj : j < L.length - 1),
          σ (L[i]'(by omega)) = true → σ (aux j) = true := by
        intro i j hij hj hi_t
        induction j with
        | zero =>
          have hi0 : i = 0 := by omega
          subst hi0; exact h0 hi_t
        | succ j ih =>
          by_cases hle : i ≤ j
          · exact (hmid_spec j (by omega)).2.1 (ih hle (by omega) hi_t)
          · have heq : i = j + 1 := by omega
            subst heq; exact (hmid_spec j (by omega)).1 hi_t
      intro i j hi hj hij hsi hsj
      have hj1 : j - 1 < L.length - 1 := by omega
      have haux := haux_true i (j - 1) (by omega) hj1 hsi
      by_cases hjl : j = L.length - 1
      · subst hjl
        have heq : L.length - 1 - 1 = L.length - 2 := by omega
        rw [heq] at haux
        exact hlast_spec hsj haux
      · have hjm : j - 1 < L.length - 2 := by omega
        have heq : j - 1 + 1 = j := by omega
        have hcontra := (hmid_spec (j - 1) hjm).2.2
        simp only [heq] at hcontra
        exact hcontra hsj haux

theorem sinzAtMostOne_complete {xs : List V} {aux : ℕ → V} {σ : V → Bool}
    (h1 : ∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j →
      σ xs[i] = true → σ xs[j] = true → False)
    (haux : ∀ j < xs.length - 1,
      σ (aux j) = decide (∃ t, ∃ ht : t < xs.length, t ≤ j ∧ σ xs[t] = true)) :
    (sinzAtMostOne xs aux).eval σ = true := by
  cases xs with
  | nil => rfl
  | cons x₀ rest =>
    cases rest with
    | nil => rfl
    | cons x₁ tl =>
      simp only [sinzAtMostOne, CNF.eval_append, CNF.eval_cons, CNF.eval_nil,
        CNF.eval_flatMap_eq_true_iff, List.mem_range, Bool.and_eq_true, Bool.and_true]
      set L := x₀ :: x₁ :: tl
      have hm : L.length = (x₁ :: tl).length + 1 := rfl
      refine ⟨⟨?_, fun k hk => ?_⟩, ?_⟩
      · simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false,
          Bool.or_eq_true, beq_iff_eq]
        by_cases h0 : σ x₀ = true
        · right; rw [haux 0 (by simp [L])]; simp only [decide_eq_true_eq]
          exact ⟨0, by simp [L], le_rfl, h0⟩
        · left; cases h : σ x₀ <;> simp_all
      · have hk' : k < L.length - 2 := by rw [hm]; exact hk
        have hget : L[k + 1]?.getD x₀ = L[k + 1]'(by omega) := by
          rw [List.getElem?_eq_getElem (by omega)]; rfl
        simp only [L, hget, Nat.add_sub_cancel, Clause.eval_cons, Clause.eval_nil,
          Literal.eval_mk, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
        refine ⟨?_, ?_, ?_⟩
        · by_cases ht : σ (L[k + 1]'(by omega)) = true
          · right; rw [haux (k + 1) (by omega)]; simp only [decide_eq_true_eq]
            exact ⟨k + 1, by omega, le_rfl, ht⟩
          · left; cases h : σ (L[k + 1]'(by omega)) <;> simp_all
        · by_cases ht : σ (aux k) = true
          · right
            rw [haux k (by omega), decide_eq_true_eq] at ht
            obtain ⟨t, htl, htk, hst⟩ := ht
            rw [haux (k + 1) (by omega), decide_eq_true_eq]
            exact ⟨t, htl, by omega, hst⟩
          · left; cases h : σ (aux k) <;> simp_all
        · by_cases ht : σ (L[k + 1]'(by omega)) = true
          · right
            rw [haux k (by omega), decide_eq_false_iff_not]
            rintro ⟨t, htl, htk, hst⟩
            exact h1 t (k + 1) htl (by omega) (by omega) hst ht
          · left; cases h : σ (L[k + 1]'(by omega)) <;> simp_all
      · have hget : L[L.length - 1]?.getD x₀ = L[L.length - 1]'(by simp [L]) := by
          rw [List.getElem?_eq_getElem (by simp [L])]; rfl
        simp only [L, ← hm, hget, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
          Bool.or_false, Bool.or_eq_true, beq_iff_eq]
        by_cases ht : σ (L[L.length - 1]'(by simp [L])) = true
        · right
          rw [haux (L.length - 2) (by simp [L]), decide_eq_false_iff_not]
          rintro ⟨t, htl, htk, hst⟩
          have hlen_ge : 2 ≤ L.length := by simp [L]
          exact h1 t (L.length - 1) htl (by omega) (by omega) hst ht
        · left; cases h : σ (L[L.length - 1]'(by simp [L])) <;> simp_all

end MaxSATBasics

/-! ### Section 4 Variables and Clause Families (`main.tex:460-646`) -/

section ICSMaxSATDefinitions

variable {α : Type*}

/-- Boolean variables of the Section 4 MAX-SAT formulation (`main.tex:460-481`, `main.tex:524`),
using 0-indexed positions (`i ∈ [0, n)` and factor-boundary vector `p` on `[0, n]`). -/
inductive ICSVar : Type
  /-- `f_{i, ℓ}`: `T[i..i+ℓ)` is an ICS-factor (`i < n`, `1 ≤ ℓ ≤ n - i`). -/
  | f (i ℓ : ℕ)
  /-- `p_i`: `i` is a factor starting position (`i ≤ n`, with `p 0 = p n = true`). -/
  | p (i : ℕ)
  /-- `ref^A_{i', i, ℓ}`: `T[i..i+ℓ)` is a Type-A factor referring to `T[i'..i'+ℓ)`. -/
  | refA (i' i ℓ : ℕ)
  /-- `ref^B_{i', i, ℓ}`: `T[i..i+ℓ)` is a Type-B factor repeating `T[i'..i)`. -/
  | refB (i' i ℓ : ℕ)
  /-- `ref^C_{i', ℓ', i, ℓ}`: `T[i..i+ℓ)` is a Type-C factor truncating `T[i'..i'+ℓ')`. -/
  | refC (i' ℓ' i ℓ : ℕ)
  /-- `dref_{i', ℓ', i}`: the factor starting at `i` refers to `T[i'..i'+ℓ')`. -/
  | dref (i' ℓ' i : ℕ)
  /-- `q_{i', ℓ'}`: `[i'..i'+ℓ')` belongs to the laminar interval set `I`. -/
  | q (i' ℓ' : ℕ)
  /-- `depth_{i, ℓ, d}`: `d ≤ max_{i ≤ t < i + ℓ} depth(t)`. -/
  | depth (i ℓ d : ℕ)
  /-- Sinz (2005) sequential-counter auxiliary variable for Eq. (4) (`main.tex:524`). -/
  | sinz (i ℓ idx : ℕ)
  deriving DecidableEq

/-- Decidable substring test: `w` occurs as a contiguous slice of `u`. -/
@[expose] def isSubstrBool [DecidableEq α] (w u : List α) : Bool :=
  (List.range (u.length - w.length + 1)).any fun b =>
    decide (b + w.length ≤ u.length ∧ slice u b (b + w.length) = w)

theorem isSubstrBool_eq_true_iff [DecidableEq α] {w u : List α} :
    isSubstrBool w u = true ↔ ∃ b, b + w.length ≤ u.length ∧ slice u b (b + w.length) = w := by
  simp only [isSubstrBool, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨b, _, h1, h2⟩ => ⟨b, h1, h2⟩, fun ⟨b, h1, h2⟩ => ⟨b, by omega, h1, h2⟩⟩

/-- Predicate for valid `f_{i, ℓ}` subscripts (`main.tex:462`). -/
@[expose] def isValidF (n i ℓ : ℕ) : Bool :=
  decide (i < n ∧ 1 ≤ ℓ ∧ i + ℓ ≤ n)

/-- Predicate for valid `ref^A_{i', i, ℓ}` subscripts (`main.tex:465`). -/
@[expose] def isValidRefA [DecidableEq α] (T : List α) (i' i ℓ : ℕ) : Bool :=
  decide (2 ≤ ℓ ∧ i + ℓ ≤ T.length ∧ i' + ℓ ≤ i ∧
    slice T i' (i' + ℓ) = slice T i (i + ℓ))

/-- Predicate for valid `ref^B_{i', i, ℓ}` subscripts (`main.tex:467`, with `0 ≤ i'` enforced). -/
@[expose] def isValidRefB [DecidableEq α] (T : List α) (i' i ℓ : ℕ) : Bool :=
  decide (2 ≤ ℓ ∧ i + ℓ ≤ T.length ∧ i' < i ∧ i < i' + ℓ ∧ (i - i') ∣ ℓ ∧
    slice T i' (i' + ℓ) = slice T i (i + ℓ))

/-- Predicate for valid `ref^C_{i', ℓ', i, ℓ}` subscripts (complete index domain `i, i' < n`). -/
@[expose] def isValidRefC [DecidableEq α] (T : List α) (i' ℓ' i ℓ : ℕ) : Bool :=
  decide (2 ≤ ℓ ∧ i + ℓ ≤ T.length ∧ 2 ≤ ℓ' ∧ i' + ℓ' ≤ T.length ∧
    (i + ℓ ≤ i' ∨ i' + ℓ' ≤ i)) &&
  isSubstrBool (slice T i (i + ℓ)) (slice T i' (i' + ℓ'))

/-- Literal `main.tex:469` Type-C predicate restricting `i, i' ∈ [0..n-3]` (1-idx `[1..n-2]`). -/
@[expose] def isLiteralRefC [DecidableEq α] (T : List α) (i' ℓ' i ℓ : ℕ) : Bool :=
  decide (i + 2 < T.length ∧ i' + 2 < T.length) && isValidRefC T i' ℓ' i ℓ

/-- Parameterized family of MAX-SAT instances (shared by both literal and repaired formulations). -/
structure MaxSATConfig (α : Type*) where
  /-- Type-C subscript admissibility predicate (`isValidRefC` vs. `isLiteralRefC`). -/
  refCPred : List α → ℕ → ℕ → ℕ → ℕ → Bool
  /-- Include the repaired end-boundary implication `q_{i',ℓ'} → p_{i'+ℓ'}` in Eq. (7). -/
  includeEndBoundary : Bool
  /-- Include the repaired depth upper bound `¬depth_{i,1,n}` in Eqs. (10)–(14). -/
  includeDepthBound : Bool

/-- All pairs `(i, ℓ)` with `i < n` and `1 ≤ ℓ ≤ n - i`. -/
@[expose] def allFPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i =>
    (List.range (n - i)).map fun d => (i, d + 1)

theorem mem_allFPairs_iff {n i ℓ : ℕ} :
    (i, ℓ) ∈ allFPairs n ↔ i < n ∧ 1 ≤ ℓ ∧ i + ℓ ≤ n := by
  simp only [allFPairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', d, hd, rfl, rfl⟩; omega
  · rintro ⟨hi, h1, h2⟩; exact ⟨i, hi, ℓ - 1, by omega, rfl, by omega⟩

theorem length_allFPairs_le (n : ℕ) : (allFPairs n).length ≤ n * n := by
  have hlen : ∀ (l : List ℕ) (f : ℕ → List (ℕ × ℕ)) (B : ℕ),
      (∀ x ∈ l, (f x).length ≤ B) → (l.flatMap f).length ≤ l.length * B := by
    intro l f B hB
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := hB a List.mem_cons_self
      have := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      omega
  have h := hlen (List.range n) (fun i => (List.range (n - i)).map fun d => (i, d + 1)) n
    (fun i _ => by simp)
  simpa [allFPairs, List.length_range] using h

/-- Candidate reference variables for factor `(i, ℓ)` (`ℓ ≥ 2`). -/
@[expose]
def refCands [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) (i ℓ : ℕ) : List ICSVar :=
  let n := T.length
  (((List.range n).filter fun i' => isValidRefA T i' i ℓ).map fun i' => .refA i' i ℓ) ++
  (((List.range n).filter fun i' => isValidRefB T i' i ℓ).map fun i' => .refB i' i ℓ) ++
  ((allFPairs n).filter fun p => cfg.refCPred T p.1 p.2 i ℓ).map fun p => .refC p.1 p.2 i ℓ

theorem length_refCands_le [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) (i ℓ : ℕ) :
    (refCands cfg T i ℓ).length ≤ T.length + T.length + T.length * T.length := by
  simp only [refCands, List.length_append, List.length_map]
  have h1 : ((List.range T.length).filter fun i' => isValidRefA T i' i ℓ).length ≤ T.length :=
    le_trans (List.length_filter_le _ _) (by simp)
  have h2 : ((List.range T.length).filter fun i' => isValidRefB T i' i ℓ).length ≤ T.length :=
    le_trans (List.length_filter_le _ _) (by simp)
  have h3 : ((allFPairs T.length).filter fun p => cfg.refCPred T p.1 p.2 i ℓ).length ≤
      T.length * T.length :=
    le_trans (List.length_filter_le _ _) (length_allFPairs_le T.length)
  omega

/-- All valid `ref^C` 4-tuples `(i', ℓ', i, ℓ)` (deduplicated). -/
@[expose] def allRefC (cfg : MaxSATConfig α) (T : List α) : List (ℕ × ℕ × ℕ × ℕ) :=
  (allFPairs T.length).flatMap fun p =>
    ((allFPairs T.length).filter fun q => cfg.refCPred T p.1 p.2 q.1 q.2).map fun q =>
      (p.1, p.2, q.1, q.2)

theorem nodup_allFPairs (n : ℕ) : (allFPairs n).Nodup := by
  unfold allFPairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => List.nodup_range.map (fun _ _ h => by injection h with _ h2; omega), ?_⟩
  exact List.Pairwise.imp_of_mem (fun {i₁ i₂} _ _ hne p hp1 hp2 => by
    simp only [List.mem_map] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, hEq⟩
    injection hEq with h1 _; exact hne h1.symm) List.nodup_range

theorem nodup_allRefC (cfg : MaxSATConfig α) (T : List α) :
    (allRefC cfg T).Nodup := by
  unfold allRefC
  rw [List.nodup_flatMap]
  refine ⟨fun p _ => ((nodup_allFPairs T.length).filter _).map (fun q₁ q₂ h => by
    rcases q₁ with ⟨a₁, b₁⟩; rcases q₂ with ⟨a₂, b₂⟩; simp_all), ?_⟩
  exact List.Pairwise.imp_of_mem (fun {p₁ p₂} _ _ hne t ht1 ht2 => by
    simp only [List.mem_map] at ht1 ht2
    rcases ht1 with ⟨_, _, rfl⟩; rcases ht2 with ⟨_, _, hEq⟩
    injection hEq with h1 h2; injection h2 with h3 _
    exact hne (Prod.ext h1.symm h3.symm)) (nodup_allFPairs T.length)

theorem mem_allRefC_iff (cfg : MaxSATConfig α) (T : List α)
    {i' ℓ' i ℓ : ℕ} :
    (i', ℓ', i, ℓ) ∈ allRefC cfg T ↔
      i' < T.length ∧ 1 ≤ ℓ' ∧ i' + ℓ' ≤ T.length ∧
      i < T.length ∧ 1 ≤ ℓ ∧ i + ℓ ≤ T.length ∧
      cfg.refCPred T i' ℓ' i ℓ = true := by
  simp only [allRefC, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, ha, ⟨c, d⟩, ⟨hc, hpred⟩, rfl, rfl, rfl, rfl⟩
    rw [mem_allFPairs_iff] at ha hc
    exact ⟨ha.1, ha.2.1, ha.2.2, hc.1, hc.2.1, hc.2.2, hpred⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨(i', ℓ'), mem_allFPairs_iff.mpr ⟨h1, h2, h3⟩,
      (i, ℓ), ⟨mem_allFPairs_iff.mpr ⟨h4, h5, h6⟩, h7⟩, rfl, rfl, rfl, rfl⟩

/-- Reference variables contributing to `dref_{i', ℓ', i}` in Eq. (5) (`main.tex:532-536`). -/
@[expose] def drefSources [DecidableEq α] (cfg : MaxSATConfig α) (T : List α)
    (i' ℓ' i : ℕ) : List ICSVar :=
  let n := T.length
  (if isValidRefA T i' i ℓ' then [.refA i' i ℓ'] else []) ++
  (if i' + ℓ' = i then
    ((List.range (n + 1)).filter fun ℓ => isValidRefB T i' i ℓ).map fun ℓ => .refB i' i ℓ
   else []) ++
  ((List.range (n + 1)).filter fun ℓ => cfg.refCPred T i' ℓ' i ℓ).map fun ℓ => .refC i' ℓ' i ℓ

theorem length_drefSources_le [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) (i' ℓ' i : ℕ) :
    (drefSources cfg T i' ℓ' i).length ≤ 1 + (T.length + 1) + (T.length + 1) := by
  simp only [drefSources, List.length_append]
  have h1 : (if isValidRefA T i' i ℓ' then [ICSVar.refA i' i ℓ'] else []).length ≤ 1 := by
    split_ifs <;> simp
  have h2 : (if i' + ℓ' = i then
      ((List.range (T.length + 1)).filter fun ℓ => isValidRefB T i' i ℓ).map
        (fun ℓ => ICSVar.refB i' i ℓ) else []).length ≤ T.length + 1 := by
    split_ifs
    · rw [List.length_map]; exact le_trans (List.length_filter_le _ _) (by simp)
    · simp
  have h3 : (((List.range (T.length + 1)).filter fun ℓ => cfg.refCPred T i' ℓ' i ℓ).map
      (fun ℓ => ICSVar.refC i' ℓ' i ℓ)).length ≤ T.length + 1 := by
    rw [List.length_map]; exact le_trans (List.length_filter_le _ _) (by simp)
  omega

/-- All valid `dref` triples `(i', ℓ', i)` (`main.tex:471-475`). -/
@[expose] def allDref [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) : List (ℕ × ℕ × ℕ) :=
  (allFPairs T.length).flatMap fun p =>
    ((List.range T.length).filter fun i => !(drefSources cfg T p.1 p.2 i).isEmpty).map fun i =>
      (p.1, p.2, i)

theorem mem_allDref_iff [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) {i' ℓ' i : ℕ} :
    (i', ℓ', i) ∈ allDref cfg T ↔
      i' < T.length ∧ 1 ≤ ℓ' ∧ i' + ℓ' ≤ T.length ∧ i < T.length ∧
      drefSources cfg T i' ℓ' i ≠ [] := by
  simp only [allDref, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, Bool.not_eq_true', List.isEmpty_eq_false_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, ha, c, ⟨hc, hne⟩, rfl, rfl, rfl⟩
    rw [mem_allFPairs_iff] at ha
    exact ⟨ha.1, ha.2.1, ha.2.2, hc, hne⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(i', ℓ'), mem_allFPairs_iff.mpr ⟨h1, h2, h3⟩, i, ⟨h4, h5⟩, rfl, rfl, rfl⟩

/-- Variables contributing to `q_{i', ℓ'}` in Eq. (6) (`main.tex:544-548`). -/
@[expose]
def qSources [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) (i' ℓ' : ℕ) : List ICSVar :=
  let n := T.length
  (((List.range n).filter fun i => !(drefSources cfg T i' ℓ' i).isEmpty).map fun i =>
    .dref i' ℓ' i) ++
  (((List.range n).filter fun i =>
      decide (i' < i ∧ i < i' + ℓ') && isValidRefB T i' i (ℓ' - (i - i'))).map fun i =>
    .refB i' i (ℓ' - (i - i')))

theorem length_qSources_le [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) (i' ℓ' : ℕ) :
    (qSources cfg T i' ℓ').length ≤ T.length + T.length := by
  simp only [qSources, List.length_append, List.length_map]
  have h1 : ((List.range T.length).filter fun i =>
      !(drefSources cfg T i' ℓ' i).isEmpty).length ≤ T.length :=
    le_trans (List.length_filter_le _ _) (by simp)
  have h2 : ((List.range T.length).filter fun i =>
      decide (i' < i ∧ i < i' + ℓ') && isValidRefB T i' i (ℓ' - (i - i'))).length ≤ T.length :=
    le_trans (List.length_filter_le _ _) (by simp)
  omega

/-- All valid `q` pairs `(i', ℓ')` (`main.tex:476-478`). -/
@[expose] def allQ [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) : List (ℕ × ℕ) :=
  (allFPairs T.length).filter fun p => !(qSources cfg T p.1 p.2).isEmpty

theorem mem_allQ_iff [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) {i' ℓ' : ℕ} :
    (i', ℓ') ∈ allQ cfg T ↔
      i' < T.length ∧ 1 ≤ ℓ' ∧ i' + ℓ' ≤ T.length ∧ qSources cfg T i' ℓ' ≠ [] := by
  simp only [allQ, List.mem_filter, mem_allFPairs_iff, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]
  tauto

/-- Boundary clauses `p_0 = 1` and `p_n = 1` (`main.tex:464`). -/
@[expose] def clausesBoundary (n : ℕ) : CNF ICSVar :=
  [[(.p 0, true)], [(.p n, true)]]

/-- Eq. (1) (`eqn:litf`, `main.tex:487`): factor-boundary consistency. -/
@[expose] def clausesEq1 (n : ℕ) : CNF ICSVar :=
  (allFPairs n).flatMap fun p =>
    let i := p.1
    let ℓ := p.2
    let inner : List (Literal ICSVar) :=
      (List.range (ℓ - 1)).map fun d => (.p (i + 1 + d), false)
    equivConj (.f i ℓ) ((.p i, true) :: inner ++ [(.p (i + ℓ), true)])

/-- Eq. (2) (`eqn:neg_litf`, `main.tex:494`): impossible long factors are forbidden. -/
@[expose] def clausesEq2 [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) : CNF ICSVar :=
  ((allFPairs T.length).filter fun p => decide (1 < p.2) && (refCands cfg T p.1 p.2).isEmpty).map
    fun p => [(.f p.1 p.2, false)]

/-- Eq. (3) (`eqn:litf_litref`, `main.tex:507-510`): every long factor has a valid reference. -/
@[expose] def clausesEq3 [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) : CNF ICSVar :=
  ((allFPairs T.length).filter fun p =>
      decide (1 < p.2) && !(refCands cfg T p.1 p.2).isEmpty).flatMap fun p =>
    equivDisj (.f p.1 p.2) (refCands cfg T p.1 p.2)

/-- Eq. (4) (`eqn:litref_sum`, `main.tex:519-524`): at most one reference per factor (Sinz 2005). -/
@[expose] def clausesEq4 [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) : CNF ICSVar :=
  ((allFPairs T.length).filter fun p => decide (1 < p.2)).flatMap fun p =>
    sinzAtMostOne (refCands cfg T p.1 p.2) (fun idx => .sinz p.1 p.2 idx)

/-- Eq. (5) (`eqn:litdref_litref`, `main.tex:532-536`): directed reference summary. -/
@[expose] def clausesEq5 [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) : CNF ICSVar :=
  (allDref cfg T).flatMap fun t =>
    equivDisj (.dref t.1 t.2.1 t.2.2) (drefSources cfg T t.1 t.2.1 t.2.2)

/-- Eq. (6) (`eqn:litq_litref`, `main.tex:544-548`): interval membership summary `I`. -/
@[expose] def clausesEq6 [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) : CNF ICSVar :=
  (allQ cfg T).flatMap fun p => equivDisj (.q p.1 p.2) (qSources cfg T p.1 p.2)

/-- Eq. (7) (`eqn:litq_litp`, `main.tex:553-556`): interval start (and optionally end) alignment. -/
@[expose] def clausesEq7 [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) : CNF ICSVar :=
  (allQ cfg T).flatMap fun p =>
    if cfg.includeEndBoundary then
      [[(.q p.1 p.2, false), (.p p.1, true)],
       [(.q p.1 p.2, false), (.p (p.1 + p.2), true)]]
    else
      [[(.q p.1 p.2, false), (.p p.1, true)]]

/-- Eq. (8) (`eqn:litq_notlitrefb`, `main.tex:562-565`): no Type-B factor interval lies in `I`. -/
@[expose] def clausesEq8 [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) : CNF ICSVar :=
  (allQ cfg T).flatMap fun p =>
    ((List.range T.length).filter fun i'' => isValidRefB T i'' p.1 p.2).map fun i'' =>
      [(.q p.1 p.2, false), (.refB i'' p.1 p.2, false)]

/-- Eq. (9) (`eqn:litq_nest`, `main.tex:576-577`): intervals in `I` are pairwise non-crossing. -/
@[expose] def clausesEq9 [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) : CNF ICSVar :=
  (allQ cfg T).flatMap fun p₁ =>
    ((allQ cfg T).filter fun p₂ =>
        decide (p₁.1 < p₂.1 ∧ p₂.1 < p₁.1 + p₁.2 ∧ p₁.1 + p₁.2 < p₂.1 + p₂.2)).map fun p₂ =>
      [(.q p₁.1 p₁.2, false), (.q p₂.1 p₂.2, false)]

/-- Eq. (10) (`eqn:litdepth_0`, `main.tex:583`) and optional repaired bound `¬depth_{i,1,n}`. -/
@[expose] def clausesEq10 (includeDepthBound : Bool) (n : ℕ) : CNF ICSVar :=
  (List.range n).flatMap fun i =>
    if includeDepthBound then
      [[(.depth i 1 0, true)], [(.depth i 1 n, false)]]
    else
      [[(.depth i 1 0, true)]]

/-- Eq. (11) (`eqn:litdepth_less`, `main.tex:589`): monotonicity of unary depth indicator. -/
@[expose] def clausesEq11 (n : ℕ) : CNF ICSVar :=
  (List.range n).flatMap fun i =>
    (List.range n).map fun k =>
      [(.depth i 1 (k + 1), false), (.depth i 1 k, true)]

/-- Eq. (12) (`eqn:litdepth_factor`, `main.tex:595`): uniform depth inside every factor. -/
@[expose] def clausesEq12 (n : ℕ) : CNF ICSVar :=
  (List.range (n - 1)).flatMap fun k =>
    let i := k + 1
    (List.range (n + 1)).flatMap fun d =>
      [[(.p i, true), (.depth i 1 d, false), (.depth k 1 d, true)],
       [(.p i, true), (.depth k 1 d, false), (.depth i 1 d, true)]]

/-- Eq. (13) (`eqn:litdepth_max`, `main.tex:601`): substring depth equals max character depth. -/
@[expose] def clausesEq13 (n : ℕ) : CNF ICSVar :=
  (allFPairs n).flatMap fun p =>
    (List.range (n + 1)).flatMap fun d =>
      equivDisj (.depth p.1 p.2 d) ((List.range p.2).map fun off => .depth (p.1 + off) 1 d)

/-- Eq. (14) (`eqn:litdepth_dref`, `main.tex:609-610`): strict depth increase along references. -/
@[expose] def clausesEq14 [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) : CNF ICSVar :=
  (allDref cfg T).flatMap fun t =>
    (List.range T.length).map fun k =>
      [(.dref t.1 t.2.1 t.2.2, false), (.depth t.2.2 1 (k + 1), true),
       (.depth t.1 t.2.1 k, false)]

/-- Soft clauses (`main.tex:645-646`): `¬p_i` (`i < n`) and `¬ref^C_{i',ℓ',i,ℓ}`. -/
@[expose] def softClauses (cfg : MaxSATConfig α) (T : List α) : CNF ICSVar :=
  ((List.range T.length).map fun i => [(.p i, false)]) ++
  ((allRefC cfg T).map fun t => [(.refC t.1 t.2.1 t.2.2.1 t.2.2.2, false)])

/-- Parameterized Partial MAX-SAT builder for Section 4. -/
@[expose]
def buildICSMaxSAT [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) : PartialMaxSAT ICSVar :=
  let n := T.length
  { hard :=
      clausesBoundary n ++
      clausesEq1 n ++
      clausesEq2 cfg T ++
      clausesEq3 cfg T ++
      clausesEq4 cfg T ++
      clausesEq5 cfg T ++
      clausesEq6 cfg T ++
      clausesEq7 cfg T ++
      clausesEq8 cfg T ++
      clausesEq9 cfg T ++
      clausesEq10 cfg.includeDepthBound n ++
      clausesEq11 n ++
      clausesEq12 n ++
      clausesEq13 n ++
      clausesEq14 cfg T
    soft := softClauses cfg T }

/-- Configuration matching the literal published Section 4 equations (`main.tex:469,486-612`). -/
@[expose] def literalMaxSATConfig [DecidableEq α] : MaxSATConfig α :=
  { refCPred := isLiteralRefC
    includeEndBoundary := false
    includeDepthBound := false }

/-- Configuration for the sharp repaired Section 4 formulation. -/
@[expose] def repairedMaxSATConfig [DecidableEq α] : MaxSATConfig α :=
  { refCPred := isValidRefC
    includeEndBoundary := true
    includeDepthBound := true }

/-- Literal Section 4 Partial MAX-SAT instance (`main.tex:486-612,645`). -/
@[expose] def literalICSMaxSAT [DecidableEq α] (T : List α) : PartialMaxSAT ICSVar :=
  buildICSMaxSAT literalMaxSATConfig T

/-- Sharp repaired `O(n^4)` Partial MAX-SAT instance computing `ĉ(T)` (Theorem 5). -/
@[expose] def icsMaxSAT [DecidableEq α] (T : List α) : PartialMaxSAT ICSVar :=
  buildICSMaxSAT repairedMaxSATConfig T

@[simp] theorem literalMaxSATConfig_refCPred [DecidableEq α] :
    (literalMaxSATConfig (α := α)).refCPred = isLiteralRefC := rfl
@[simp] theorem literalMaxSATConfig_includeEndBoundary [DecidableEq α] :
    (literalMaxSATConfig (α := α)).includeEndBoundary = false := rfl
@[simp] theorem literalMaxSATConfig_includeDepthBound [DecidableEq α] :
    (literalMaxSATConfig (α := α)).includeDepthBound = false := rfl

@[simp] theorem repairedMaxSATConfig_refCPred [DecidableEq α] :
    (repairedMaxSATConfig (α := α)).refCPred = isValidRefC := rfl
@[simp] theorem repairedMaxSATConfig_includeEndBoundary [DecidableEq α] :
    (repairedMaxSATConfig (α := α)).includeEndBoundary = true := rfl
@[simp] theorem repairedMaxSATConfig_includeDepthBound [DecidableEq α] :
    (repairedMaxSATConfig (α := α)).includeDepthBound = true := rfl

@[simp] theorem buildICSMaxSAT_hard [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) :
    (buildICSMaxSAT cfg T).hard =
      clausesBoundary T.length ++ clausesEq1 T.length ++ clausesEq2 cfg T ++
      clausesEq3 cfg T ++ clausesEq4 cfg T ++ clausesEq5 cfg T ++ clausesEq6 cfg T ++
      clausesEq7 cfg T ++ clausesEq8 cfg T ++ clausesEq9 cfg T ++
      clausesEq10 cfg.includeDepthBound T.length ++ clausesEq11 T.length ++
      clausesEq12 T.length ++ clausesEq13 T.length ++ clausesEq14 cfg T := rfl

@[simp] theorem buildICSMaxSAT_soft [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) :
    (buildICSMaxSAT cfg T).soft = softClauses cfg T := rfl

@[simp] theorem literalICSMaxSAT_hard [DecidableEq α] (T : List α) :
    (literalICSMaxSAT T).hard = (buildICSMaxSAT literalMaxSATConfig T).hard := rfl

@[simp] theorem literalICSMaxSAT_soft [DecidableEq α] (T : List α) :
    (literalICSMaxSAT T).soft = softClauses literalMaxSATConfig T := rfl

@[simp] theorem icsMaxSAT_hard [DecidableEq α] (T : List α) :
    (icsMaxSAT T).hard = (buildICSMaxSAT repairedMaxSATConfig T).hard := rfl

@[simp] theorem icsMaxSAT_soft [DecidableEq α] (T : List α) :
    (icsMaxSAT T).soft = softClauses repairedMaxSATConfig T := rfl

theorem isValidRefA_eq_true_iff [DecidableEq α] {T : List α} {i' i ℓ : ℕ} :
    isValidRefA T i' i ℓ = true ↔
      2 ≤ ℓ ∧ i + ℓ ≤ T.length ∧ i' + ℓ ≤ i ∧
      slice T i' (i' + ℓ) = slice T i (i + ℓ) := by
  simp only [isValidRefA, decide_eq_true_eq]

theorem isValidRefB_eq_true_iff [DecidableEq α] {T : List α} {i' i ℓ : ℕ} :
    isValidRefB T i' i ℓ = true ↔
      2 ≤ ℓ ∧ i + ℓ ≤ T.length ∧ i' < i ∧ i < i' + ℓ ∧ (i - i') ∣ ℓ ∧
      slice T i' (i' + ℓ) = slice T i (i + ℓ) := by
  simp only [isValidRefB, decide_eq_true_eq]

theorem isValidRefC_eq_true_iff [DecidableEq α] {T : List α} {i' ℓ' i ℓ : ℕ} :
    isValidRefC T i' ℓ' i ℓ = true ↔
      (2 ≤ ℓ ∧ i + ℓ ≤ T.length ∧ 2 ≤ ℓ' ∧ i' + ℓ' ≤ T.length ∧
        (i + ℓ ≤ i' ∨ i' + ℓ' ≤ i)) ∧
      isSubstrBool (slice T i (i + ℓ)) (slice T i' (i' + ℓ')) = true := by
  simp only [isValidRefC, Bool.and_eq_true, decide_eq_true_eq]

theorem mem_refCands_iff [DecidableEq α] {cfg : MaxSATConfig α} {T : List α} {i ℓ : ℕ}
    {v : ICSVar} :
    v ∈ refCands cfg T i ℓ ↔
      (∃ i' < T.length, isValidRefA T i' i ℓ = true ∧ v = .refA i' i ℓ) ∨
      (∃ i' < T.length, isValidRefB T i' i ℓ = true ∧ v = .refB i' i ℓ) ∨
      (∃ i' ℓ', (i', ℓ') ∈ allFPairs T.length ∧ cfg.refCPred T i' ℓ' i ℓ = true ∧
        v = .refC i' ℓ' i ℓ) := by
  simp only [refCands, List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ((⟨i', ⟨h1, h2⟩, rfl⟩ | ⟨i', ⟨h1, h2⟩, rfl⟩) | ⟨⟨i', ℓ'⟩, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl ⟨i', h1, h2, rfl⟩
    · exact Or.inr (Or.inl ⟨i', h1, h2, rfl⟩)
    · exact Or.inr (Or.inr ⟨i', ℓ', h1, h2, rfl⟩)
  · rintro (⟨i', h1, h2, rfl⟩ | ⟨i', h1, h2, rfl⟩ | ⟨i', ℓ', h1, h2, rfl⟩)
    · exact Or.inl (Or.inl ⟨i', ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨i', ⟨h1, h2⟩, rfl⟩)
    · exact Or.inr ⟨(i', ℓ'), ⟨h1, h2⟩, rfl⟩

theorem nodup_refCands [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) (i ℓ : ℕ) :
    (refCands cfg T i ℓ).Nodup := by
  unfold refCands
  have hA : (((List.range T.length).filter fun i' => isValidRefA T i' i ℓ).map
      fun i' => ICSVar.refA i' i ℓ).Nodup :=
    (List.nodup_range.filter _).map (fun _ _ h => by injection h)
  have hB : (((List.range T.length).filter fun i' => isValidRefB T i' i ℓ).map
      fun i' => ICSVar.refB i' i ℓ).Nodup :=
    (List.nodup_range.filter _).map (fun _ _ h => by injection h)
  have hC : (((allFPairs T.length).filter fun p => cfg.refCPred T p.1 p.2 i ℓ).map
      fun p => ICSVar.refC p.1 p.2 i ℓ).Nodup :=
    ((nodup_allFPairs T.length).filter _).map (fun p q h => by
      rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩; simp_all)
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hA, hB, fun x hx y hy => ?_⟩, hC, fun x hx y hy => ?_⟩
  · simp only [List.mem_map] at hx hy
    rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; intro h; cases h
  · simp only [List.mem_append, List.mem_map] at hx hy
    rcases hy with ⟨_, _, rfl⟩
    rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (intro h; cases h)

theorem mem_drefSources_iff [DecidableEq α] {cfg : MaxSATConfig α} {T : List α} {i' ℓ' i : ℕ}
    {v : ICSVar} :
    v ∈ drefSources cfg T i' ℓ' i ↔
      (isValidRefA T i' i ℓ' = true ∧ v = .refA i' i ℓ') ∨
      (i' + ℓ' = i ∧ ∃ ℓ ≤ T.length, isValidRefB T i' i ℓ = true ∧ v = .refB i' i ℓ) ∨
      (∃ ℓ ≤ T.length, cfg.refCPred T i' ℓ' i ℓ = true ∧ v = .refC i' ℓ' i ℓ) := by
  simp only [drefSources, List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · intro h
    rcases h with (hA | hB) | ⟨ℓ, ⟨hℓ, hC⟩, rfl⟩
    · split_ifs at hA with hval
      · simp only [List.mem_singleton] at hA; exact Or.inl ⟨hval, hA⟩
      · simp at hA
    · split_ifs at hB with hadd
      · simp only [List.mem_map, List.mem_filter, List.mem_range] at hB
        rcases hB with ⟨ℓ, ⟨hℓ, hval⟩, rfl⟩
        exact Or.inr (Or.inl ⟨hadd, ℓ, Nat.lt_succ_iff.mp hℓ, hval, rfl⟩)
      · simp at hB
    · exact Or.inr (Or.inr ⟨ℓ, Nat.lt_succ_iff.mp hℓ, hC, rfl⟩)
  · rintro (⟨hval, rfl⟩ | ⟨hadd, ℓ, hℓ, hval, rfl⟩ | ⟨ℓ, hℓ, hC, rfl⟩)
    · exact Or.inl (Or.inl (by simp [hval]))
    · refine Or.inl (Or.inr ?_)
      simp only [hadd, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_range]
      exact ⟨ℓ, ⟨Nat.lt_succ_iff.mpr hℓ, hval⟩, rfl⟩
    · exact Or.inr ⟨ℓ, ⟨Nat.lt_succ_iff.mpr hℓ, hC⟩, rfl⟩

theorem mem_qSources_iff [DecidableEq α] {cfg : MaxSATConfig α} {T : List α} {i' ℓ' : ℕ}
    {v : ICSVar} :
    v ∈ qSources cfg T i' ℓ' ↔
      (∃ i < T.length, drefSources cfg T i' ℓ' i ≠ [] ∧ v = .dref i' ℓ' i) ∨
      (∃ i < T.length, i' < i ∧ i < i' + ℓ' ∧
        isValidRefB T i' i (ℓ' - (i - i')) = true ∧ v = .refB i' i (ℓ' - (i - i'))) := by
  simp only [qSources, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨i, ⟨h1, h2⟩, rfl⟩ | ⟨i, ⟨h1, ⟨h2, h3⟩, h4⟩, rfl⟩)
    · exact Or.inl ⟨i, h1, h2, rfl⟩
    · exact Or.inr ⟨i, h1, h2, h3, h4, rfl⟩
  · rintro (⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, h3, h4, rfl⟩)
    · exact Or.inl ⟨i, ⟨h1, h2⟩, rfl⟩
    · exact Or.inr ⟨i, ⟨h1, ⟨h2, h3⟩, h4⟩, rfl⟩

theorem countUnsat_softClauses (cfg : MaxSATConfig α) (T : List α) (σ : ICSVar → Bool) :
    (softClauses cfg T).countUnsat σ =
      (List.range T.length).countP (fun i => σ (.p i)) +
      (allRefC cfg T).countP (fun t => σ (.refC t.1 t.2.1 t.2.2.1 t.2.2.2)) := by
  simp only [softClauses, countUnsat_append, countUnsat_negUnitMap]

theorem eval_clausesBoundary_iff (n : ℕ) (σ : ICSVar → Bool) :
    (clausesBoundary n).eval σ = true ↔ σ (.p 0) = true ∧ σ (.p n) = true := by
  simp only [clausesBoundary, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
    Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false, beq_iff_eq]

theorem eval_clausesEq1_iff (n : ℕ) (σ : ICSVar → Bool) :
    (clausesEq1 n).eval σ = true ↔
      ∀ p ∈ allFPairs n,
        (σ (.f p.1 p.2) = true ↔
          ∀ l ∈ ((ICSVar.p p.1, true) ::
            ((List.range (p.2 - 1)).map fun d => (ICSVar.p (p.1 + 1 + d), false)) ++
            [(ICSVar.p (p.1 + p.2), true)]), σ l.1 = l.2) := by
  simp only [clausesEq1, CNF.eval_flatMap_eq_true_iff, eval_equivConj]

theorem eval_clausesEq2_iff [DecidableEq α] (cfg : MaxSATConfig α) (T : List α)
    (σ : ICSVar → Bool) :
    (clausesEq2 cfg T).eval σ = true ↔
      ∀ p ∈ allFPairs T.length, 1 < p.2 → (refCands cfg T p.1 p.2).isEmpty = true →
        σ (.f p.1 p.2) = false := by
  simp only [clausesEq2, CNF.eval_map_eq_true_iff, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false,
    beq_iff_eq]
  exact ⟨fun h p hp h1 h2 => h p ⟨hp, h1, h2⟩, fun h p ⟨hp, h1, h2⟩ => h p hp h1 h2⟩

theorem eval_clausesEq3_iff [DecidableEq α] (cfg : MaxSATConfig α) (T : List α)
    (σ : ICSVar → Bool) :
    (clausesEq3 cfg T).eval σ = true ↔
      ∀ p ∈ allFPairs T.length, 1 < p.2 → (refCands cfg T p.1 p.2).isEmpty = false →
        (σ (.f p.1 p.2) = true ↔ ∃ w ∈ refCands cfg T p.1 p.2, σ w = true) := by
  simp only [clausesEq3, CNF.eval_flatMap_eq_true_iff, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', eval_equivDisj]
  exact ⟨fun h p hp h1 h2 => h p ⟨hp, h1, h2⟩, fun h p ⟨hp, h1, h2⟩ => h p hp h1 h2⟩

theorem eval_clausesEq4_iff [DecidableEq α] (cfg : MaxSATConfig α) (T : List α)
    (σ : ICSVar → Bool) :
    (clausesEq4 cfg T).eval σ = true ↔
      ∀ p ∈ allFPairs T.length, 1 < p.2 →
        (sinzAtMostOne (refCands cfg T p.1 p.2) (fun idx => .sinz p.1 p.2 idx)).eval σ = true := by
  simp only [clausesEq4, CNF.eval_flatMap_eq_true_iff, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h p hp h1 => h p ⟨hp, h1⟩, fun h p ⟨hp, h1⟩ => h p hp h1⟩

theorem eval_clausesEq5_iff [DecidableEq α] (cfg : MaxSATConfig α) (T : List α)
    (σ : ICSVar → Bool) :
    (clausesEq5 cfg T).eval σ = true ↔
      ∀ t ∈ allDref cfg T,
        (σ (.dref t.1 t.2.1 t.2.2) = true ↔
          ∃ w ∈ drefSources cfg T t.1 t.2.1 t.2.2, σ w = true) := by
  simp only [clausesEq5, CNF.eval_flatMap_eq_true_iff, eval_equivDisj]

theorem eval_clausesEq6_iff [DecidableEq α] (cfg : MaxSATConfig α) (T : List α)
    (σ : ICSVar → Bool) :
    (clausesEq6 cfg T).eval σ = true ↔
      ∀ p ∈ allQ cfg T,
        (σ (.q p.1 p.2) = true ↔ ∃ w ∈ qSources cfg T p.1 p.2, σ w = true) := by
  simp only [clausesEq6, CNF.eval_flatMap_eq_true_iff, eval_equivDisj]

theorem eval_clausesEq7_true_iff [DecidableEq α] {cfg : MaxSATConfig α}
    (heb : cfg.includeEndBoundary = true) (T : List α) (σ : ICSVar → Bool) :
    (clausesEq7 cfg T).eval σ = true ↔
      ∀ p ∈ allQ cfg T,
        (σ (.q p.1 p.2) = false ∨ σ (.p p.1) = true) ∧
        (σ (.q p.1 p.2) = false ∨ σ (.p (p.1 + p.2)) = true) := by
  simp only [clausesEq7, heb, ↓reduceIte, CNF.eval_flatMap_eq_true_iff, CNF.eval_cons,
    CNF.eval_nil, Bool.and_true, Bool.and_eq_true, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.or_false, Bool.or_eq_true, beq_iff_eq]

theorem eval_clausesEq7_mono [DecidableEq α] (pred : List α → ℕ → ℕ → ℕ → ℕ → Bool)
    (db : Bool) (T : List α) (σ : ICSVar → Bool)
    (h : (clausesEq7 ⟨pred, true, db⟩ T).eval σ = true) :
    (clausesEq7 ⟨pred, false, db⟩ T).eval σ = true := by
  simp only [clausesEq7, CNF.eval_flatMap_eq_true_iff, ↓reduceIte, Bool.false_eq_true,
    CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true] at h ⊢
  exact fun p hp => (h p hp).1

theorem eval_clausesEq8_iff [DecidableEq α] (cfg : MaxSATConfig α) (T : List α)
    (σ : ICSVar → Bool) :
    (clausesEq8 cfg T).eval σ = true ↔
      ∀ p ∈ allQ cfg T, ∀ i'' < T.length, isValidRefB T i'' p.1 p.2 = true →
        σ (.q p.1 p.2) = false ∨ σ (.refB i'' p.1 p.2) = false := by
  simp only [clausesEq8, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
    List.mem_filter, List.mem_range, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
    Bool.or_false, Bool.or_eq_true, beq_iff_eq]
  exact ⟨fun h p hp i'' h1 h2 => h p hp i'' ⟨h1, h2⟩, fun h p hp i'' ⟨h1, h2⟩ => h p hp i'' h1 h2⟩

theorem eval_clausesEq9_iff [DecidableEq α] (cfg : MaxSATConfig α) (T : List α)
    (σ : ICSVar → Bool) :
    (clausesEq9 cfg T).eval σ = true ↔
      ∀ p₁ ∈ allQ cfg T, ∀ p₂ ∈ allQ cfg T,
        p₁.1 < p₂.1 ∧ p₂.1 < p₁.1 + p₁.2 ∧ p₁.1 + p₁.2 < p₂.1 + p₂.2 →
        σ (.q p₁.1 p₁.2) = false ∨ σ (.q p₂.1 p₂.2) = false := by
  simp only [clausesEq9, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
    List.mem_filter, decide_eq_true_eq, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
    Bool.or_false, Bool.or_eq_true, beq_iff_eq]
  exact ⟨fun h p₁ h1 p₂ h2 hc => h p₁ h1 p₂ ⟨h2, hc⟩,
    fun h p₁ h1 p₂ ⟨h2, hc⟩ => h p₁ h1 p₂ h2 hc⟩

theorem eval_clausesEq10_true_iff (n : ℕ) (σ : ICSVar → Bool) :
    (clausesEq10 true n).eval σ = true ↔
      ∀ i < n, σ (.depth i 1 0) = true ∧ σ (.depth i 1 n) = false := by
  simp only [clausesEq10, ↓reduceIte, CNF.eval_flatMap_eq_true_iff, List.mem_range,
    CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true, Clause.eval_cons,
    Clause.eval_nil, Literal.eval_mk, Bool.or_false, beq_iff_eq]

theorem eval_clausesEq10_mono (n : ℕ) (σ : ICSVar → Bool)
    (h : (clausesEq10 true n).eval σ = true) :
    (clausesEq10 false n).eval σ = true := by
  simp only [clausesEq10, CNF.eval_flatMap_eq_true_iff, ↓reduceIte, Bool.false_eq_true,
    CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true] at h ⊢
  exact fun i hi => (h i hi).1

theorem eval_clausesEq11_iff (n : ℕ) (σ : ICSVar → Bool) :
    (clausesEq11 n).eval σ = true ↔
      ∀ i < n, ∀ k < n, σ (.depth i 1 (k + 1)) = false ∨ σ (.depth i 1 k) = true := by
  simp only [clausesEq11, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
    List.mem_range, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq]

theorem eval_clausesEq12_iff (n : ℕ) (σ : ICSVar → Bool) :
    (clausesEq12 n).eval σ = true ↔
      ∀ k < n - 1, ∀ d < n + 1,
        (σ (.p (k + 1)) = true ∨ σ (.depth (k + 1) 1 d) = false ∨ σ (.depth k 1 d) = true) ∧
        (σ (.p (k + 1)) = true ∨ σ (.depth k 1 d) = false ∨ σ (.depth (k + 1) 1 d) = true) := by
  simp only [clausesEq12, CNF.eval_flatMap_eq_true_iff, List.mem_range, CNF.eval_cons,
    CNF.eval_nil, Bool.and_true, Bool.and_eq_true, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.or_false, Bool.or_eq_true, beq_iff_eq]

theorem eval_clausesEq13_iff (n : ℕ) (σ : ICSVar → Bool) :
    (clausesEq13 n).eval σ = true ↔
      ∀ p ∈ allFPairs n, ∀ d < n + 1,
        (σ (.depth p.1 p.2 d) = true ↔
          ∃ off < p.2, σ (.depth (p.1 + off) 1 d) = true) := by
  simp only [clausesEq13, CNF.eval_flatMap_eq_true_iff, List.mem_range, eval_equivDisj,
    List.mem_map]
  constructor
  · intro h p hp d hd
    rw [h p hp d hd]
    exact ⟨fun ⟨_, ⟨off, hoff, rfl⟩, ht⟩ => ⟨off, hoff, ht⟩,
      fun ⟨off, hoff, ht⟩ => ⟨_, ⟨off, hoff, rfl⟩, ht⟩⟩
  · intro h p hp d hd
    rw [h p hp d hd]
    exact ⟨fun ⟨off, hoff, ht⟩ => ⟨_, ⟨off, hoff, rfl⟩, ht⟩,
      fun ⟨_, ⟨off, hoff, rfl⟩, ht⟩ => ⟨off, hoff, ht⟩⟩

theorem eval_clausesEq14_iff [DecidableEq α] (cfg : MaxSATConfig α) (T : List α)
    (σ : ICSVar → Bool) :
    (clausesEq14 cfg T).eval σ = true ↔
      ∀ t ∈ allDref cfg T, ∀ k < T.length,
        σ (.dref t.1 t.2.1 t.2.2) = false ∨ σ (.depth t.2.2 1 (k + 1)) = true ∨
          σ (.depth t.1 t.2.1 k) = false := by
  simp only [clausesEq14, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
    List.mem_range, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq]

private theorem vars_map_const_len' {ι : Type*} (l : List ι) (f : ι → Clause ICSVar) (c : ℕ)
    (hf : ∀ x ∈ l, (f x).length = c) : (CNF.vars (l.map f)).length = c * l.length := by
  induction l with
  | nil => simp [CNF.length_vars]
  | cons a tl ih =>
    simp only [List.map_cons, CNF.length_vars, List.sum_cons, List.length_cons,
      Nat.mul_succ] at ih ⊢
    rw [hf a List.mem_cons_self, ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]; omega

theorem vars_clausesBoundary_le (n : ℕ) : (clausesBoundary n).vars.length ≤ 2 := by
  simp [clausesBoundary, CNF.length_vars]

theorem vars_clausesEq2_le [DecidableEq α] (cfg : MaxSATConfig α) (T : List α) :
    (clausesEq2 cfg T).vars.length ≤ T.length * T.length := by
  unfold clausesEq2
  rw [vars_map_const_len' _ _ 1 (fun _ _ => rfl), one_mul]
  exact le_trans (List.length_filter_le _ _) (length_allFPairs_le T.length)

theorem vars_clausesEq10_le (b : Bool) (n : ℕ) : (clausesEq10 b n).vars.length ≤ n * 2 := by
  have hf := cnf_vars_flatMap_le (List.range n)
    (fun i => if b then [[(ICSVar.depth i 1 0, true)], [(ICSVar.depth i 1 n, false)]]
      else [[(ICSVar.depth i 1 0, true)]]) 2
    (fun _ _ => by cases b <;> simp [CNF.length_vars])
  simpa [clausesEq10, List.length_range] using hf

theorem vars_clausesEq11_le (n : ℕ) : (clausesEq11 n).vars.length ≤ n * (2 * n) := by
  have hf := cnf_vars_flatMap_le (List.range n)
    (fun i => (List.range n).map fun k =>
      [(ICSVar.depth i 1 (k + 1), false), (ICSVar.depth i 1 k, true)])
    (2 * n) (fun _ _ => by rw [vars_map_const_len' _ _ 2 (fun _ _ => rfl), List.length_range])
  simpa [clausesEq11, List.length_range] using hf

theorem vars_clausesEq12_le (n : ℕ) : (clausesEq12 n).vars.length ≤ (n - 1) * ((n + 1) * 6) := by
  have hf := cnf_vars_flatMap_le (List.range (n - 1))
    (fun k => (List.range (n + 1)).flatMap fun d =>
      [[(ICSVar.p (k + 1), true), (ICSVar.depth (k + 1) 1 d, false), (ICSVar.depth k 1 d, true)],
       [(ICSVar.p (k + 1), true), (ICSVar.depth k 1 d, false), (ICSVar.depth (k + 1) 1 d, true)]])
    ((n + 1) * 6) (fun k _ => by
      have hinner := cnf_vars_flatMap_le (List.range (n + 1))
        (fun d => [[(ICSVar.p (k + 1), true), (ICSVar.depth (k + 1) 1 d, false),
            (ICSVar.depth k 1 d, true)],
          [(ICSVar.p (k + 1), true), (ICSVar.depth k 1 d, false),
            (ICSVar.depth (k + 1) 1 d, true)]])
        6 (fun _ _ => by simp [CNF.length_vars])
      simpa [List.length_range] using hinner)
  simpa [clausesEq12, List.length_range] using hf

theorem vars_softClauses_le (cfg : MaxSATConfig α) (T : List α) :
    (softClauses cfg T).vars.length ≤ T.length + (allRefC cfg T).length := by
  unfold softClauses
  rw [cnf_vars_append, vars_map_const_len' _ _ 1 (fun _ _ => rfl),
    vars_map_const_len' _ _ 1 (fun _ _ => rfl), one_mul, one_mul, List.length_range]

end ICSMaxSATDefinitions

end Papers.arxiv_2509_11602
