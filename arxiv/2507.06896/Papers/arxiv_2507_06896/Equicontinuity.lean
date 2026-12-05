module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katariina Paturi, "Reversibility, balance
   and expansivity of non-uniform cellular automata", arXiv:2507.06896,
   https://arxiv.org/abs/2507.06896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06896.Defs
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Sensitivity and Equicontinuity for One-Dimensional Non-Uniform Cellular Automata

This module formalizes Section 5 ("Sensitivity and equicontinuity") of
`samplepaper.tex` (`arXiv:2507.06896`), establishing that the
classical one-dimensional uniform cellular automaton dichotomy between sensitivity and almost
equicontinuity fails for one-dimensional non-uniform cellular automata (NUCA):

1. `Papers.arxiv_2507_06896.equicounter`: there exists a finite rule set `ℛ` over `Fin 2` and a
   rule distribution `θ : ℤ → GradedLocalRule (Fin 2)` such that `equicontinuityPoints θ` is
   nonempty yet not residual (`¬ IsAlmostEquicontinuous θ`).
2. `Papers.arxiv_2507_06896.equicounter2`: there exists a finite rule set `ℛ` over `Fin 4` and a
   rule distribution `θ : ℤ → GradedLocalRule (Fin 4)` such that `H_θ` is not sensitive
   (`¬ IsSensitive θ`) while `equicontinuityPoints θ = ∅`.

Both theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to `samplepaper.tex` (`arXiv:2507.06896`, Section 5,
Theorems `equicounter` and `equicounter2`).
-/

public section

namespace Papers.arxiv_2507_06896

open Topology

private theorem twoSidedWindow_one_zero {S : Type*} (c : ℤ → S) (x : ℤ) :
    Dynamics.twoSidedWindow 1 c x 0 = c (x - 1) := by
  simp [Dynamics.twoSidedWindow_apply]

private theorem twoSidedWindow_one_one {S : Type*} (c : ℤ → S) (x : ℤ) :
    Dynamics.twoSidedWindow 1 c x 1 = c x := by
  simp [Dynamics.twoSidedWindow_apply]

private theorem twoSidedWindow_one_two {S : Type*} (c : ℤ → S) (x : ℤ) :
    Dynamics.twoSidedWindow 1 c x 2 = c (x + 1) := by
  simp only [Dynamics.twoSidedWindow_apply, Fin.val_two]
  exact congrArg c (by omega)

/-! ### Theorem 5 (`equicounter`): Nonempty, non-residual equicontinuity points -/

private def idRule2 : GradedLocalRule (Fin 2) where
  radius := 1
  rule w := w 1

private def trafficLocal (a b c : Fin 2) : Fin 2 :=
  if a = 0 ∧ b = 1 then 0
  else if b = 0 ∧ c = 1 then 1
  else b

private def trafficRule : GradedLocalRule (Fin 2) where
  radius := 1
  rule w := trafficLocal (w 0) (w 1) (w 2)

private noncomputable def trafficRules : RuleSet (Fin 2) := by
  classical
  exact {idRule2, trafficRule}

private def trafficTheta (x : ℤ) : GradedLocalRule (Fin 2) :=
  if x ≤ 0 then idRule2 else trafficRule

private theorem trafficTheta_mem (x : ℤ) : trafficTheta x ∈ trafficRules := by
  unfold trafficTheta trafficRules
  split_ifs <;> simp

private theorem trafficLocal_of_one (a c : Fin 2) : trafficLocal a 1 c = a := by
  fin_cases a <;> fin_cases c <;> decide

private theorem trafficLocal_of_zero (a c : Fin 2) : trafficLocal a 0 c = c := by
  fin_cases a <;> fin_cases c <;> decide

private theorem trafficTheta_apply_le {e : ℤ → Fin 2} {x : ℤ} (hx : x ≤ 0) :
    globalTransition trafficTheta e x = e x := by
  simp only [globalTransition_apply]
  rw [trafficTheta, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
  exact twoSidedWindow_one_one e x

private theorem trafficTheta_apply_pos_one {e : ℤ → Fin 2} {x : ℤ} (hx : 0 < x)
    (he : e x = 1) :
    globalTransition trafficTheta e x = e (x - 1) := by
  have hnot : ¬ x ≤ 0 := by omega
  simp only [globalTransition_apply]
  rw [trafficTheta, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  dsimp only [trafficRule]
  rw [twoSidedWindow_one_zero, twoSidedWindow_one_one, twoSidedWindow_one_two,
    he, trafficLocal_of_one]

private theorem trafficTheta_apply_pos_zero {e : ℤ → Fin 2} {x : ℤ} (hx : 0 < x)
    (he : e x = 0) :
    globalTransition trafficTheta e x = e (x + 1) := by
  have hnot : ¬ x ≤ 0 := by omega
  simp only [globalTransition_apply]
  rw [trafficTheta, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  dsimp only [trafficRule]
  rw [twoSidedWindow_one_zero, twoSidedWindow_one_one, twoSidedWindow_one_two,
    he, trafficLocal_of_zero]

private def allOnes : ℤ → Fin 2 := fun _ ↦ 1

private theorem trafficTheta_allOnes : globalTransition trafficTheta allOnes = allOnes := by
  funext x
  by_cases hx : x ≤ 0
  · exact trafficTheta_apply_le hx
  · rw [trafficTheta_apply_pos_one (by omega) rfl]
    rfl

private theorem trafficTheta_iterate_allOnes (n : ℕ) :
    (globalTransition trafficTheta)^[n] allOnes = allOnes := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, trafficTheta_allOnes]

private theorem allOnes_mem_equicontinuityPoints :
    allOnes ∈ equicontinuityPoints trafficTheta := by
  intro E
  let k : ℤ := (E.sup Int.natAbs : ℕ)
  let D : Finset ℤ := E ∪ Finset.Icc 0 k
  refine ⟨D, ?_⟩
  have hstep : ∀ e ∈ cylinder allOnes D, globalTransition trafficTheta e ∈ cylinder allOnes D := by
    intro e he x hx
    by_cases hx0 : x ≤ 0
    · rw [trafficTheta_apply_le hx0]
      exact he x hx
    · have hxk : x ≤ k := by
        rcases Finset.mem_union.1 hx with hxE | hxI
        · have habs : x.natAbs ≤ E.sup Int.natAbs := Finset.le_sup hxE
          omega
        · exact (Finset.mem_Icc.1 hxI).2
      have hxm1 : x - 1 ∈ D :=
        Finset.mem_union_right _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      have hex : e x = 1 := he x hx
      have hexm1 : e (x - 1) = 1 := he (x - 1) hxm1
      rw [trafficTheta_apply_pos_one (by omega) hex, hexm1]
      rfl
  intro e he n _
  have hn : ∀ m : ℕ, (globalTransition trafficTheta)^[m] e ∈ cylinder allOnes D := by
    intro m
    induction m with
    | zero => exact he
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  rw [trafficTheta_iterate_allOnes]
  intro x hxE
  exact hn n x (Finset.mem_union_left _ hxE)

private def oneInd (b : Fin 2) : ℕ :=
  if b = 1 then 1 else 0

private def posOneCount (B : ℕ) (e : ℤ → Fin 2) : ℕ :=
  ∑ x ∈ Finset.Icc (1 : ℤ) (B : ℤ), oneInd (e x)

private theorem trafficLocal_balance (a b c : Fin 2) :
    oneInd (trafficLocal a b c) + (if b = 1 ∧ a = 0 then 1 else 0) =
      oneInd b + (if b = 0 ∧ c = 1 then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem posOneCount_step (B : ℕ) {e : ℤ → Fin 2} (he0 : e 0 = 0)
    (heB : e ((B : ℤ) + 1) = 0) :
    posOneCount B (globalTransition trafficTheta e) + oneInd (e 1) = posOneCount B e := by
  let f : ℤ → ℕ := fun x ↦ if e x = 1 ∧ e (x - 1) = 0 then 1 else 0
  have hcell : ∀ x : ℤ, 0 < x →
      oneInd (globalTransition trafficTheta e x) + f x = oneInd (e x) + f (x + 1) := by
    intro x hx
    have hnot : ¬ x ≤ 0 := by omega
    have hrule : globalTransition trafficTheta e x =
        trafficLocal (e (x - 1)) (e x) (e (x + 1)) := by
      simp only [globalTransition_apply]
      rw [trafficTheta, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
      dsimp only [trafficRule]
      rw [twoSidedWindow_one_zero, twoSidedWindow_one_one, twoSidedWindow_one_two]
    rw [hrule]
    dsimp only [f]
    have hsub1 : x + 1 - 1 = x := by omega
    rw [hsub1]
    simpa only [and_comm] using trafficLocal_balance (e (x - 1)) (e x) (e (x + 1))
  have hsum : ∀ M : ℕ,
      posOneCount M (globalTransition trafficTheta e) + f 1 =
        posOneCount M e + f ((M : ℤ) + 1) := by
    intro M
    induction M with
    | zero =>
      simp [posOneCount]
    | succ M ihM =>
      have hs : Finset.Icc (1 : ℤ) ((M + 1 : ℕ) : ℤ) =
          insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) (M : ℤ)) := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hn : ((M + 1 : ℕ) : ℤ) ∉ Finset.Icc (1 : ℤ) (M : ℤ) := by
        simp only [Finset.mem_Icc]
        omega
      simp only [posOneCount, hs, Finset.sum_insert hn]
      dsimp only [posOneCount] at ihM
      have hc := hcell ((M + 1 : ℕ) : ℤ) (by omega)
      linarith
  have hf1 : f 1 = oneInd (e 1) := by
    simp [f, oneInd, he0]
  have hfB : f ((B : ℤ) + 1) = 0 := by
    simp [f, heB]
  have hfinal := hsum B
  rw [hf1, hfB, add_zero] at hfinal
  exact hfinal

private theorem trafficTheta_iterate_zero_origin {e : ℤ → Fin 2} (he0 : e 0 = 0) (t : ℕ) :
    (globalTransition trafficTheta)^[t] e 0 = 0 := by
  induction t with
  | zero => exact he0
  | succ t ih =>
    rw [Function.iterate_succ_apply', trafficTheta_apply_le le_rfl, ih]

private theorem trafficTheta_iterate_vanish_right {e : ℤ → Fin 2} {B : ℕ}
    (heB : ∀ x : ℤ, (B : ℤ) < x → e x = 0) (t : ℕ) :
    ∀ x : ℤ, (B : ℤ) < x → (globalTransition trafficTheta)^[t] e x = 0 := by
  induction t with
  | zero => exact heB
  | succ t ih =>
    intro x hx
    rw [Function.iterate_succ_apply', trafficTheta_apply_pos_zero (by omega) (ih x hx)]
    exact ih (x + 1) (by omega)

private theorem posOneCount_iterate_bound {e : ℤ → Fin 2} {B : ℕ}
    (he0 : e 0 = 0) (heB : ∀ x : ℤ, (B : ℤ) < x → e x = 0) (t : ℕ) :
    posOneCount B ((globalTransition trafficTheta)^[t] e) +
        ((Finset.range t).filter
          (fun r ↦ (globalTransition trafficTheta)^[r] e 1 = 1)).card ≤
      posOneCount B e := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := posOneCount_step B
      (trafficTheta_iterate_zero_origin he0 t)
      (trafficTheta_iterate_vanish_right heB t ((B : ℤ) + 1) (by omega))
    rw [Function.iterate_succ_apply', Finset.range_add_one, Finset.filter_insert]
    split_ifs with h1
    · have hone : oneInd ((globalTransition trafficTheta)^[t] e 1) = 1 := by simp [oneInd, h1]
      rw [Finset.card_insert_of_notMem (by simp)]
      omega
    · omega

private theorem trafficTheta_iterate_ones_right {e : ℤ → Fin 2} {B : ℕ}
    (heB : ∀ x : ℤ, (B : ℤ) < x → e x = 1) (t : ℕ) :
    ∀ x : ℤ, (B : ℤ) + (t : ℤ) < x → (globalTransition trafficTheta)^[t] e x = 1 := by
  induction t with
  | zero =>
    intro x hx
    exact heB x (by omega)
  | succ t ih =>
    intro x hx
    rw [Function.iterate_succ_apply',
      trafficTheta_apply_pos_one (by omega) (ih x (by omega))]
    exact ih (x - 1) (by omega)

private theorem trafficTheta_first_one_arrives {u : ℤ → Fin 2} (k : ℕ)
    (hzeros : ∀ i : ℕ, 1 ≤ i → i ≤ k → u (i : ℤ) = 0)
    (hone : u ((k : ℤ) + 1) = 1) :
    (globalTransition trafficTheta)^[k] u 1 = 1 := by
  induction k generalizing u with
  | zero =>
    simpa using hone
  | succ k ih =>
    apply ih
    · intro i hi1 hik
      have hui : u (i : ℤ) = 0 := hzeros i hi1 (by omega)
      have huip1 : u ((i : ℤ) + 1) = 0 := by
        have h := hzeros (i + 1) (by omega) (by omega)
        simpa using h
      rw [trafficTheta_apply_pos_zero (by omega) hui, huip1]
    · have huk : u ((k : ℤ) + 1) = 0 := by
        have h := hzeros (k + 1) (by omega) le_rfl
        simpa using h
      have huk1 : u ((k : ℤ) + 1 + 1) = 1 := by
        convert hone using 2
        push_cast
        ring
      rw [trafficTheta_apply_pos_zero (by omega) huk, huk1]

private theorem trafficTheta_eventually_one_at_one {e : ℤ → Fin 2} {B : ℕ}
    (heB : ∀ x : ℤ, (B : ℤ) < x → e x = 1) (t : ℕ) :
    ∃ s : ℕ, t ≤ s ∧ (globalTransition trafficTheta)^[s] e 1 = 1 := by
  let u := (globalTransition trafficTheta)^[t] e
  have hex : ∃ m : ℕ, 1 ≤ m ∧ u (m : ℤ) = 1 :=
    ⟨B + t + 1, by omega, trafficTheta_iterate_ones_right heB t ((B + t + 1 : ℕ) : ℤ) (by omega)⟩
  classical
  let m₀ := Nat.find hex
  have hm₀ : 1 ≤ m₀ ∧ u (m₀ : ℤ) = 1 := Nat.find_spec hex
  have hm₀1 : 1 ≤ m₀ := hm₀.1
  refine ⟨t + (m₀ - 1), by omega, ?_⟩
  rw [add_comm, Function.iterate_add_apply]
  apply trafficTheta_first_one_arrives (m₀ - 1)
  · intro i hi1 hik
    by_contra hne
    have hlt : i < m₀ := by omega
    generalize hval : u (i : ℤ) = v
    fin_cases v
    · exact hne hval
    · exact Nat.find_min hex hlt ⟨hi1, hval⟩
  · have hcast : (((m₀ - 1 : ℕ) : ℤ) + 1) = (m₀ : ℤ) := by omega
    rw [hcast]
    exact hm₀.2

private theorem not_isEquicontinuityPoint_of_zero {c : ℤ → Fin 2} (hc0 : c 0 = 0) :
    ¬ IsEquicontinuityPoint trafficTheta c := by
  intro hc
  obtain ⟨D, hD⟩ := hc {1}
  let D' : Finset ℤ := insert 0 D
  let B : ℕ := D'.sup Int.natAbs + 1
  classical
  let e₀ : ℤ → Fin 2 := fun x ↦ if x ∈ D' then c x else 0
  let e₁ : ℤ → Fin 2 := fun x ↦ if x ∈ D' then c x else 1
  have he₀D : e₀ ∈ cylinder c D := fun x hx ↦ by
    simp [e₀, D', hx]
  have he₁D : e₁ ∈ cylinder c D := fun x hx ↦ by
    simp [e₁, D', hx]
  have he₀0 : e₀ 0 = 0 := by simp [e₀, D', hc0]
  have he₀B : ∀ x : ℤ, (B : ℤ) < x → e₀ x = 0 := by
    intro x hx
    have hnot : x ∉ D' := by
      intro hxD
      have habs : x.natAbs ≤ D'.sup Int.natAbs := Finset.le_sup hxD
      omega
    simp [e₀, hnot]
  have he₁B : ∀ x : ℤ, (B : ℤ) < x → e₁ x = 1 := by
    intro x hx
    have hnot : x ∉ D' := by
      intro hxD
      have habs : x.natAbs ≤ D'.sup Int.natAbs := Finset.le_sup hxD
      omega
    simp [e₁, hnot]
  let C₀ := posOneCount B e₀
  have hseq : ∀ k : ℕ, ∃ s : ℕ, k + 1 ≤ s ∧ (globalTransition trafficTheta)^[s] e₁ 1 = 1 :=
    fun k ↦ trafficTheta_eventually_one_at_one he₁B (k + 1)
  let s : ℕ → ℕ := Nat.rec (Classical.choose (hseq 0))
    (fun _ prev ↦ Classical.choose (hseq prev))
  have hs_pos : ∀ i : ℕ, 0 < s i := by
    intro i
    cases i with
    | zero => exact Nat.lt_of_succ_le (Classical.choose_spec (hseq 0)).1
    | succ i =>
      have h := (Classical.choose_spec (hseq (s i))).1
      dsimp only [s]
      omega
  have hs_strict : StrictMono s := by
    refine strictMono_nat_of_lt_succ fun i ↦ ?_
    dsimp only [s]
    exact (Classical.choose_spec (hseq (s i))).1
  have hs_one : ∀ i : ℕ, (globalTransition trafficTheta)^[s i] e₁ 1 = 1 := by
    intro i
    cases i with
    | zero => exact (Classical.choose_spec (hseq 0)).2
    | succ i => exact (Classical.choose_spec (hseq (s i))).2
  have hex_diff : ∃ i ≤ C₀, (globalTransition trafficTheta)^[s i] e₀ 1 ≠ 1 := by
    by_contra hall
    push Not at hall
    let T := s C₀ + 1
    have hsub : (Finset.range (C₀ + 1)).image s ⊆
        (Finset.range T).filter (fun r ↦ (globalTransition trafficTheta)^[r] e₀ 1 = 1) := by
      intro r hr
      rcases Finset.mem_image.1 hr with ⟨i, hi, rfl⟩
      have hiC : i ≤ C₀ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hall i hiC⟩
      have hle : s i ≤ s C₀ := hs_strict.monotone hiC
      omega
    have hcard : C₀ + 1 ≤
        ((Finset.range T).filter (fun r ↦ (globalTransition trafficTheta)^[r] e₀ 1 = 1)).card := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hs_strict.injective, Finset.card_range] at h1
      exact h1
    have hbound := posOneCount_iterate_bound he₀0 he₀B T
    omega
  obtain ⟨i, _, hne⟩ := hex_diff
  have h0eq := hD e₀ he₀D (s i) (hs_pos i) 1 (Finset.mem_singleton_self 1)
  have h1eq := hD e₁ he₁D (s i) (hs_pos i) 1 (Finset.mem_singleton_self 1)
  exact hne (h0eq.trans (h1eq.symm.trans (hs_one i)))

private theorem not_isAlmostEquicontinuous_trafficTheta :
    ¬ IsAlmostEquicontinuous trafficTheta := by
  intro halm
  have hdense : Dense (equicontinuityPoints trafficTheta) := dense_of_mem_residual halm
  let U : Set (ℤ → Fin 2) := cylinder (fun _ : ℤ ↦ (0 : Fin 2)) ({0} : Finset ℤ)
  have hopen : IsOpen U := isOpen_cylinder _ _
  have hne : U.Nonempty := ⟨_, self_mem_cylinder _ _⟩
  obtain ⟨c, hcU, hcE⟩ := hdense.inter_open_nonempty U hopen hne
  have hc0 : c 0 = 0 := hcU 0 (Finset.mem_singleton_self 0)
  exact not_isEquicontinuityPoint_of_zero hc0 hcE

/-- There exists a finite rule set `ℛ` and a rule distribution `θ : ℤ → GradedLocalRule S` over
a finite discrete alphabet `S` such that the set `equicontinuityPoints θ` is nonempty yet not
residual (`¬ IsAlmostEquicontinuous θ`). -/
theorem equicounter :
    ∃ (S : Type) (_ : Fintype S) (_ : TopologicalSpace S) (_ : DiscreteTopology S)
      (ℛ : RuleSet S) (θ : ℤ → GradedLocalRule S),
      (∀ x : ℤ, θ x ∈ ℛ) ∧ (equicontinuityPoints θ).Nonempty ∧ ¬ IsAlmostEquicontinuous θ :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, trafficRules, trafficTheta,
    trafficTheta_mem, ⟨allOnes, allOnes_mem_equicontinuityPoints⟩,
    not_isAlmostEquicontinuous_trafficTheta⟩

/-! ### Theorem 6 (`equicounter2`): Non-sensitive NUCA with empty equicontinuity set -/

private def idRule4 : GradedLocalRule (Fin 4) where
  radius := 1
  rule w := w 1

private def blockLocal (a b c : Fin 4) : Fin 4 :=
  if b = 0 ∧ c = 3 then 3
  else if a = 1 ∧ b = 1 ∧ (c = 1 ∨ c = 2) then 1
  else if b = 1 ∧ c = 3 then 3
  else if a = 1 ∧ b = 2 then 2
  else if b = 3 ∧ c = 3 then 3
  else 0

private def blockRule : GradedLocalRule (Fin 4) where
  radius := 1
  rule w := blockLocal (w 0) (w 1) (w 2)

private noncomputable def blockRules : RuleSet (Fin 4) := by
  classical
  exact {idRule4, blockRule}

private def blockTheta (x : ℤ) : GradedLocalRule (Fin 4) :=
  if x ≤ 0 then idRule4 else blockRule

private theorem blockTheta_mem (x : ℤ) : blockTheta x ∈ blockRules := by
  unfold blockTheta blockRules
  split_ifs <;> simp

private theorem blockTheta_apply_le {e : ℤ → Fin 4} {x : ℤ} (hx : x ≤ 0) :
    globalTransition blockTheta e x = e x := by
  simp only [globalTransition_apply]
  rw [blockTheta, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
  exact twoSidedWindow_one_one e x

private theorem blockTheta_apply_pos {e : ℤ → Fin 4} {x : ℤ} (hx : 0 < x) :
    globalTransition blockTheta e x = blockLocal (e (x - 1)) (e x) (e (x + 1)) := by
  have hnot : ¬ x ≤ 0 := by omega
  simp only [globalTransition_apply]
  rw [blockTheta, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  dsimp only [blockRule]
  rw [twoSidedWindow_one_zero, twoSidedWindow_one_one, twoSidedWindow_one_two]

private theorem blockLocal_one_one_of_ne_three (c : Fin 4) (hc : c = 1 ∨ c = 2) :
    blockLocal 1 1 c = 1 := by
  rcases hc with rfl | rfl <;> decide

private theorem blockLocal_one_two (c : Fin 4) : blockLocal 1 2 c = 2 := by
  fin_cases c <;> decide

private theorem blockLocal_eq_two_iff (a b c : Fin 4) :
    blockLocal a b c = 2 ↔ a = 1 ∧ b = 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem blockLocal_eq_three_iff (a b c : Fin 4) :
    blockLocal a b c = 3 ↔ b ≠ 2 ∧ c = 3 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem blockLocal_three_three (a : Fin 4) : blockLocal a 3 3 = 3 := by
  fin_cases a <;> decide

private theorem not_isSensitive_blockTheta : ¬ IsSensitive blockTheta := by
  intro hsens
  obtain ⟨E, hE⟩ := hsens
  let M : ℕ := E.sup Int.natAbs
  let i : ℤ := -(M : ℤ)
  let j : ℤ := max 1 (M : ℤ)
  let c : ℤ → Fin 4 := fun x ↦ if x = j then 2 else 1
  let D : Finset ℤ := Finset.Icc i j
  have hED : E ⊆ D := by
    intro x hx
    have habs : x.natAbs ≤ M := Finset.le_sup hx
    refine Finset.mem_Icc.2 ⟨?_, ?_⟩ <;> omega
  have hstep : ∀ e ∈ cylinder c D, globalTransition blockTheta e ∈ cylinder c D := by
    intro e he x hx
    have hxij : i ≤ x ∧ x ≤ j := Finset.mem_Icc.1 hx
    by_cases hx0 : x ≤ 0
    · rw [blockTheta_apply_le hx0]
      exact he x hx
    · by_cases hxj : x = j
      · have hxm1D : x - 1 ∈ D := Finset.mem_Icc.2 ⟨by omega, by omega⟩
        have hexm1 : e (x - 1) = 1 := by
          have h := he (x - 1) hxm1D
          simpa [c, show x - 1 ≠ j by omega] using h
        have hex : e x = 2 := by
          have h := he x hx
          simpa [c, hxj] using h
        rw [blockTheta_apply_pos (by omega), hexm1, hex, blockLocal_one_two]
        simp [c, hxj]
      · have hxm1D : x - 1 ∈ D := Finset.mem_Icc.2 ⟨by omega, by omega⟩
        have hxp1D : x + 1 ∈ D := Finset.mem_Icc.2 ⟨by omega, by omega⟩
        have hexm1 : e (x - 1) = 1 := by
          have h := he (x - 1) hxm1D
          simpa [c, show x - 1 ≠ j by omega] using h
        have hex : e x = 1 := by
          have h := he x hx
          simpa [c, hxj] using h
        have hexp1 : e (x + 1) = 1 ∨ e (x + 1) = 2 := by
          have h := he (x + 1) hxp1D
          by_cases hxp1j : x + 1 = j
          · right; simpa [c, hxp1j] using h
          · left; simpa [c, hxp1j] using h
        rw [blockTheta_apply_pos (by omega), hexm1, hex,
          blockLocal_one_one_of_ne_three _ hexp1]
        simp [c, hxj]
  obtain ⟨e, heD, n, _, hnot⟩ := hE c D
  have hinv : ∀ (u : ℤ → Fin 4), u ∈ cylinder c D →
      ∀ m : ℕ, (globalTransition blockTheta)^[m] u ∈ cylinder c D := by
    intro u hu m
    induction m with
    | zero => exact hu
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  apply hnot
  intro x hxE
  have hxD : x ∈ D := hED hxE
  rw [hinv e heD n x hxD, hinv c (self_mem_cylinder c D) n x hxD]

private theorem blockTheta_two_prev {u : ℤ → Fin 4} {x : ℤ}
    (h : globalTransition blockTheta u x = 2) : u x = 2 := by
  by_cases hx : x ≤ 0
  · rwa [blockTheta_apply_le hx] at h
  · rw [blockTheta_apply_pos (by omega), blockLocal_eq_two_iff] at h
    exact h.2

private theorem blockTheta_iterate_ne_two {u : ℤ → Fin 4} {x : ℤ} (hu : u x ≠ 2) (t : ℕ) :
    (globalTransition blockTheta)^[t] u x ≠ 2 := by
  induction t with
  | zero => exact hu
  | succ t ih =>
    intro h2
    rw [Function.iterate_succ_apply'] at h2
    exact ih (blockTheta_two_prev h2)

private theorem blockTheta_two_annihilation_aux {u : ℤ → Fin 4} {x₁ x₂ : ℤ}
    (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ < x₂) (hu1 : u x₁ ≠ 1) (hu2 : u x₂ = 2)
    (hones : ∀ x : ℤ, x₁ < x → x < x₂ → u x = 1) (m : ℕ)
    (hm : x₁ + (m : ℤ) < x₂) :
    (globalTransition blockTheta)^[m] u (x₁ + (m : ℤ)) ≠ 1 ∧
      (globalTransition blockTheta)^[m] u x₂ = 2 ∧
      ∀ x : ℤ, x₁ + (m : ℤ) < x → x < x₂ → (globalTransition blockTheta)^[m] u x = 1 := by
  induction m with
  | zero =>
    simpa using ⟨hu1, hu2, hones⟩
  | succ m ih =>
    obtain ⟨ih1, ih2, ihones⟩ := ih (by omega)
    let v := (globalTransition blockTheta)^[m] u
    have hsucc : ∀ z : ℤ, (globalTransition blockTheta)^[m + 1] u z =
        globalTransition blockTheta v z := fun z ↦ by
      rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_, ?_⟩
    · rw [hsucc, blockTheta_apply_pos (by omega)]
      have hleft : v (x₁ + ((m + 1 : ℕ) : ℤ) - 1) ≠ 1 := by
        have h : x₁ + ((m + 1 : ℕ) : ℤ) - 1 = x₁ + (m : ℤ) := by omega
        rwa [h]
      intro hEq
      generalize ha : v (x₁ + ((m + 1 : ℕ) : ℤ) - 1) = a
      generalize hb : v (x₁ + ((m + 1 : ℕ) : ℤ)) = b
      generalize hc : v (x₁ + ((m + 1 : ℕ) : ℤ) + 1) = c
      rw [ha] at hleft
      rw [ha, hb, hc] at hEq
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [blockLocal]
    · rw [hsucc, blockTheta_apply_pos (by omega)]
      have hleft : v (x₂ - 1) = 1 := ihones (x₂ - 1) (by omega) (by omega)
      dsimp only [v] at *
      rw [hleft, ih2, blockLocal_one_two]
    · intro x hxlo hxhi
      rw [hsucc, blockTheta_apply_pos (by omega)]
      have hleft : v (x - 1) = 1 := ihones (x - 1) (by omega) (by omega)
      have hmid : v x = 1 := ihones x (by omega) hxhi
      have hright : v (x + 1) = 1 ∨ v (x + 1) = 2 := by
        by_cases hxp1 : x + 1 = x₂
        · right; rw [hxp1]; exact ih2
        · left; exact ihones (x + 1) (by omega) (by omega)
      rw [hleft, hmid, blockLocal_one_one_of_ne_three _ hright]

private theorem blockTheta_two_annihilates {u : ℤ → Fin 4} {x₁ x₂ : ℤ}
    (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ < x₂) (hu1 : u x₁ ≠ 1) (hu2 : u x₂ = 2)
    (hones : ∀ x : ℤ, x₁ < x → x < x₂ → u x = 1) :
    (globalTransition blockTheta)^[(x₂ - x₁).toNat] u x₂ ≠ 2 := by
  let d : ℕ := (x₂ - x₁ - 1).toNat
  have hd : x₁ + (d : ℤ) = x₂ - 1 := by omega
  obtain ⟨hd1, _, _⟩ := blockTheta_two_annihilation_aux hx₁ hx₁₂ hu1 hu2 hones d (by omega)
  have hcast : (x₂ - x₁).toNat = d + 1 := by omega
  rw [hcast, Function.iterate_succ_apply', blockTheta_apply_pos (by omega)]
  simp only [ne_eq, blockLocal_eq_two_iff]
  intro ⟨hleft, _⟩
  rw [hd] at hd1
  exact hd1 hleft

private theorem blockTheta_three_shift {u : ℤ → Fin 4} {x z : ℤ}
    (hx : 1 ≤ x) (hno2 : ∀ k ∈ Finset.Icc x z, u k ≠ 2)
    (m : ℕ) (hm : x + (m : ℤ) ≤ z) (r : ℕ) :
    (globalTransition blockTheta)^[r + m] u x = 3 ↔
      (globalTransition blockTheta)^[r] u (x + (m : ℤ)) = 3 := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    have hm' : x + (m : ℤ) ≤ z := by omega
    rw [show r + (m + 1) = (r + 1) + m by omega, ih hm' (r + 1),
      Function.iterate_succ_apply', blockTheta_apply_pos (by omega), blockLocal_eq_three_iff]
    have hkmem : x + (m : ℤ) ∈ Finset.Icc x z := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hne2 : (globalTransition blockTheta)^[r] u (x + (m : ℤ)) ≠ 2 :=
      blockTheta_iterate_ne_two (hno2 _ hkmem) r
    have hshift : x + (m : ℤ) + 1 = x + ((m + 1 : ℕ) : ℤ) := by omega
    rw [hshift]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hne2, h⟩⟩

private theorem blockTheta_right_zeros {u : ℤ → Fin 4} {z : ℤ} (hz : 1 ≤ z)
    (hu : ∀ k : ℤ, z < k → u k = 0) (r : ℕ) :
    ∀ k : ℤ, z < k → (globalTransition blockTheta)^[r] u k = 0 := by
  induction r with
  | zero => exact hu
  | succ r ih =>
    intro k hk
    rw [Function.iterate_succ_apply', blockTheta_apply_pos (by omega),
      ih k hk, ih (k + 1) (by omega)]
    generalize ha : (globalTransition blockTheta)^[r] u (k - 1) = a
    fin_cases a <;> decide

private theorem blockTheta_right_threes {u : ℤ → Fin 4} {z : ℤ} (hz : 1 ≤ z)
    (hu : ∀ k : ℤ, z < k → u k = 3) (r : ℕ) :
    ∀ k : ℤ, z < k → (globalTransition blockTheta)^[r] u k = 3 := by
  induction r with
  | zero => exact hu
  | succ r ih =>
    intro k hk
    rw [Function.iterate_succ_apply', blockTheta_apply_pos (by omega),
      ih k hk, ih (k + 1) (by omega), blockLocal_three_three]

private theorem equicontinuityPoints_blockTheta_eq_empty :
    equicontinuityPoints blockTheta = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hc
  classical
  have hex : ∃ x : ℤ, 1 ≤ x ∧
      ∀ k : ℤ, x ≤ k → c k = 2 → ∃ x₁ : ℤ, 0 ≤ x₁ ∧ x₁ < k ∧ c x₁ ≠ 1 := by
    by_cases h2 : ∃ m : ℕ, c (m : ℤ) = 2
    · let m₀ := Nat.find h2
      have hm₀ : c (m₀ : ℤ) = 2 := Nat.find_spec h2
      refine ⟨(m₀ : ℤ) + 1, by omega, fun k hk _ ↦ ⟨(m₀ : ℤ), by omega, by omega, ?_⟩⟩
      rw [hm₀]
      decide
    · push Not at h2
      refine ⟨1, le_rfl, fun k hk hck ↦ absurd hck ?_⟩
      have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
      rw [← hcast]
      exact h2 k.toNat
  obtain ⟨x, hx1, hx_witness⟩ := hex
  obtain ⟨D, hD⟩ := hc {x}
  let D' : Finset ℤ := D ∪ {0, x}
  let M : ℕ := D'.sup Int.natAbs
  let y : ℤ := -(M : ℤ)
  let z : ℤ := (M : ℤ)
  have hz0 : 0 ≤ z := Int.natCast_nonneg M
  have hxz : x ≤ z := by
    have hxD : x ∈ D' := by simp [D']
    have habs : x.natAbs ≤ M := Finset.le_sup hxD
    omega
  have hz1 : 1 ≤ z := by omega
  have hDsub : D ⊆ Finset.Icc y z := by
    intro w hw
    have hwD : w ∈ D' := Finset.mem_union_left _ hw
    have habs : w.natAbs ≤ M := Finset.le_sup hwD
    refine Finset.mem_Icc.2 ⟨?_, ?_⟩ <;> omega
  let e₁ : ℤ → Fin 4 := fun k ↦ if k ∈ Finset.Icc y z then c k else 0
  let e₂ : ℤ → Fin 4 := fun k ↦ if k ∈ Finset.Icc y z then c k else 3
  have he₁D : e₁ ∈ cylinder c D := fun w hw ↦
    ite_eq_left_iff.mpr (fun hnot ↦ absurd (hDsub hw) hnot)
  have he₂D : e₂ ∈ cylinder c D := fun w hw ↦
    ite_eq_left_iff.mpr (fun hnot ↦ absurd (hDsub hw) hnot)
  let n : ℕ := z.toNat + 1
  have hno2_of : ∀ (e : ℤ → Fin 4),
      (∀ k ∈ Finset.Icc (0 : ℤ) z, e k = c k) →
      ∀ k ∈ Finset.Icc x z, (globalTransition blockTheta)^[n] e k ≠ 2 := by
    intro e hec k hk
    have hkx : x ≤ k := (Finset.mem_Icc.1 hk).1
    have hkz : k ≤ z := (Finset.mem_Icc.1 hk).2
    have hk0z : k ∈ Finset.Icc (0 : ℤ) z := Finset.mem_Icc.2 ⟨by omega, hkz⟩
    by_cases hek2 : e k = 2
    · have hck2 : c k = 2 := by rwa [hec k hk0z] at hek2
      obtain ⟨w₀, hw₀0, hw₀k, hcw₀⟩ := hx_witness k hkx hck2
      let S : Finset ℤ := (Finset.Icc w₀ (k - 1)).filter (fun j ↦ e j ≠ 1)
      have hSne : S.Nonempty := by
        refine ⟨w₀, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, ?_⟩⟩
        have hw₀0z : w₀ ∈ Finset.Icc (0 : ℤ) z := Finset.mem_Icc.2 ⟨hw₀0, by omega⟩
        rwa [hec w₀ hw₀0z]
      let x₁ := S.max' hSne
      have hx₁mem := Finset.mem_filter.1 (S.max'_mem hSne)
      have hx₁bounds := Finset.mem_Icc.1 hx₁mem.1
      have hx₁_ones : ∀ j : ℤ, x₁ < j → j < k → e j = 1 := by
        intro j hj1 hj2
        by_contra hjne
        have hjS : j ∈ S :=
          Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hjne⟩
        have hle := Finset.le_max' S j hjS
        omega
      have hann := blockTheta_two_annihilates (by omega) (by omega) hx₁mem.2 hek2 hx₁_ones
      let d := (k - x₁).toNat
      have hdn : d ≤ n := by dsimp [d, n]; omega
      rw [← Nat.sub_add_cancel hdn, Function.iterate_add_apply]
      exact blockTheta_iterate_ne_two hann (n - d)
    · exact blockTheta_iterate_ne_two hek2 n
  have he₁_agree : ∀ k ∈ Finset.Icc (0 : ℤ) z, e₁ k = c k := by
    intro k hk
    have hk0 : 0 ≤ k := (Finset.mem_Icc.1 hk).1
    have hyk : y ≤ k := by dsimp [y]; omega
    have hkI : k ∈ Finset.Icc y z := Finset.mem_Icc.2 ⟨hyk, (Finset.mem_Icc.1 hk).2⟩
    exact ite_eq_left_iff.mpr (fun hnot ↦ absurd hkI hnot)
  have he₂_agree : ∀ k ∈ Finset.Icc (0 : ℤ) z, e₂ k = c k := by
    intro k hk
    have hk0 : 0 ≤ k := (Finset.mem_Icc.1 hk).1
    have hyk : y ≤ k := by dsimp [y]; omega
    have hkI : k ∈ Finset.Icc y z := Finset.mem_Icc.2 ⟨hyk, (Finset.mem_Icc.1 hk).2⟩
    exact ite_eq_left_iff.mpr (fun hnot ↦ absurd hkI hnot)
  have hno2_1 := hno2_of e₁ he₁_agree
  have hno2_2 := hno2_of e₂ he₂_agree
  let m : ℕ := (z - x).toNat
  let t : ℕ := n + 1 + m
  have ht_pos : 0 < t := by omega
  have hxm : x + (m : ℤ) = z := by omega
  have he₁_x_ne3 : (globalTransition blockTheta)^[t] e₁ x ≠ 3 := by
    have ht_eq : t = (1 + m) + n := by omega
    rw [ht_eq, Function.iterate_add_apply]
    simp only [ne_eq, blockTheta_three_shift hx1 hno2_1 m (by omega) 1, hxm,
      Function.iterate_one, blockTheta_apply_pos hz1, blockLocal_eq_three_iff]
    intro h3
    have hright : (globalTransition blockTheta)^[n] e₁ (z + 1) = 0 :=
      blockTheta_right_zeros hz1 (fun k hk ↦ by
        have hkNot : k ∉ Finset.Icc y z := by simp [Finset.mem_Icc]; omega
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hkNot)) n (z + 1) (by omega)
    rw [hright] at h3
    exact absurd h3.2 (by decide)
  have he₂_x_eq3 : (globalTransition blockTheta)^[t] e₂ x = 3 := by
    have ht_eq : t = (1 + m) + n := by omega
    rw [ht_eq, Function.iterate_add_apply,
      blockTheta_three_shift hx1 hno2_2 m (by omega) 1, hxm,
      Function.iterate_one, blockTheta_apply_pos hz1, blockLocal_eq_three_iff]
    refine ⟨hno2_2 z (Finset.mem_Icc.2 ⟨hxz, le_rfl⟩), ?_⟩
    exact blockTheta_right_threes hz1 (fun k hk ↦ by
      have hkNot : k ∉ Finset.Icc y z := by simp [Finset.mem_Icc]; omega
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hkNot)) n (z + 1) (by omega)
  have h1eq := hD e₁ he₁D t ht_pos x (Finset.mem_singleton_self x)
  have h2eq := hD e₂ he₂D t ht_pos x (Finset.mem_singleton_self x)
  exact he₁_x_ne3 (h1eq.trans (h2eq.symm.trans he₂_x_eq3))

/-- There exists a finite rule set `ℛ` and a rule distribution `θ : ℤ → GradedLocalRule S` over
a finite discrete alphabet `S` such that `H_θ` is not sensitive (`¬ IsSensitive θ`), while
`equicontinuityPoints θ = ∅`. -/
theorem equicounter2 :
    ∃ (S : Type) (_ : Fintype S) (_ : TopologicalSpace S) (_ : DiscreteTopology S)
      (ℛ : RuleSet S) (θ : ℤ → GradedLocalRule S),
      (∀ x : ℤ, θ x ∈ ℛ) ∧ ¬ IsSensitive θ ∧ equicontinuityPoints θ = ∅ :=
  ⟨Fin 4, inferInstance, inferInstance, inferInstance, blockRules, blockTheta,
    blockTheta_mem, not_isSensitive_blockTheta, equicontinuityPoints_blockTheta_eq_empty⟩

end Papers.arxiv_2507_06896
