module

public import Mathlib.Data.List.Nodup
public import Papers.arxiv_2512_08601.ExampleCommon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orit Davidovich, Shimrit Shtern, Segev
   Wasserkrug, Nimrod Megiddo, "Heuristics for Combinatorial Optimization via Value-based
   Reinforcement Learning: A Unified Framework and Analysis", arXiv:2512.08601 (v1),
   https://arxiv.org/abs/2512.08601v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Shortest Path Problem (SPP) Example

Formalization of the Shortest Path Problem instantiation (`sec:SPP`, L702–804, Figure 4, and
Appendix B.2, L2280–2313) of Davidovich–Shtern–Wasserkrug–Megiddo (`arXiv:2512.08601v1`):

- `sppDDP`, `sppRel`, Karp–Held conditions (`sppRel_isKHCompatible`), Assumptions 3–5
  (`spp_hasBoundedObjectiveExtension`, `sppRel_preservesStateInfty`, `spp_hasPartialToFeasible`).
- Repaired transition law (`spp_khStep_lt`, using `l < d` instead of `l < d - 1` at L738),
  `sppExtension` (`tg` L787), incremental reward `sppIncrReward` (`eq:iota_spp`), and additive
  SDP `sppSDP` representing `sppDDP`.
- Explicit penalty bound `M = ∑ i, ∑ j, c i j + 1` (`sppExtension_penalty_bounds`),
  `thm:approximation` instantiation (`spp_khSDP_approx`), and Figure 4 witness (`sppFig4_witness`).

## Formalization Notes

- Section `sec:SPP` (L738) prints `l < d - 1` instead of `l < d` in the SPP transition formula
  for `λ(s_{(l-1, a')}, a)` (which would omit transitions such as `s_{(1,1)} → s_{(2,1)}` in
  Fig. 4 with `d = 3`); formalized with the repaired guard `l < d`.
-/

@[expose] public section

open ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2512_08601

section SPP

/-- Path cost from `v : A` along `x = x₁ ⋯ x_l` (`eq:g_spp`, L710). -/
def sppCostFrom {A : Type*} (c : A → A → ℝ) (v : A) : List A → ℝ
  | [] => 0
  | a :: xs => c v a + sppCostFrom c a xs

@[simp, grind =]
theorem sppCostFrom_nil {A : Type*} (c : A → A → ℝ) (v : A) :
    sppCostFrom c v [] = 0 := rfl

@[simp, grind =]
theorem sppCostFrom_cons {A : Type*} (c : A → A → ℝ) (v a : A) (xs : List A) :
    sppCostFrom c v (a :: xs) = c v a + sppCostFrom c a xs := rfl

private lemma sppCostFrom_append {A : Type*} (c : A → A → ℝ) (v : A) (x u : List A) :
    sppCostFrom c v (x ++ u) = sppCostFrom c v x + sppCostFrom c (x.getLast?.getD v) u := by
  induction x generalizing v with
  | nil => simp [sppCostFrom]
  | cons a xs ih =>
    cases xs with
    | nil => simp [sppCostFrom]
    | cons b ys =>
      have hgl : (a :: b :: ys).getLast?.getD v = (b :: ys).getLast?.getD a := by
        cases hq : (b :: ys).getLast? with
        | none => simp at hq
        | some z => simp [List.getLast?_cons, hq]
      change c v a + sppCostFrom c a ((b :: ys) ++ u) =
        c v a + sppCostFrom c a (b :: ys) + sppCostFrom c ((a :: b :: ys).getLast?.getD v) u
      rw [ih a, hgl]; ring

private lemma sppCostFrom_replicate_self {A : Type*} {c : A → A → ℝ} {v : A} (hvv : c v v = 0)
    (k : ℕ) : sppCostFrom c v (List.replicate k v) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, hvv, ih]

private lemma sppCostFrom_nonneg {A : Type*} {c : A → A → ℝ} (hc : ∀ i j, 0 ≤ c i j) (v : A)
    (x : List A) : 0 ≤ sppCostFrom c v x := by
  induction x generalizing v with
  | nil => simp [sppCostFrom]
  | cons a xs ih => exact add_nonneg (hc v a) (ih a)

private lemma one_le_sppDepth {A : Type*} [Fintype A] {v_in v_ter : A} (hv : v_in ≠ v_ter) :
    1 ≤ Fintype.card A - 1 := by
  have h2 : 1 < Fintype.card A := Fintype.one_lt_card_iff.mpr ⟨v_in, v_ter, hv⟩; omega

/-- Single-source single-target Shortest Path Problem (`sec:SPP`, L707–712) as a DDP over `A`. -/
def sppDDP (A : Type*) [Fintype A] (v_in v_ter : A) (hv : v_in ≠ v_ter) :
    DDP {c : A → A → ℝ // (∀ i j, 0 ≤ c i j) ∧ c v_ter v_ter = 0} A where
  fintypeA := inferInstance
  feasible := {x : List A |
    1 ≤ x.length ∧ x.length ≤ Fintype.card A - 1 ∧ x.getLast? = some v_ter}
  feasible_nonempty := ⟨[v_ter], by simp [one_le_sppDepth hv]⟩
  obj x c := -sppCostFrom c.1 v_in x

@[simp, grind =]
theorem sppDDP_feasible_iff {A : Type*} [Fintype A] (v_in v_ter : A)
    (hv : v_in ≠ v_ter) (x : List A) :
    x ∈ (sppDDP A v_in v_ter hv).feasible ↔
      1 ≤ x.length ∧ x.length ≤ Fintype.card A - 1 ∧ x.getLast? = some v_ter := Iff.rfl

@[simp, grind =]
theorem sppDDP_obj {A : Type*} [Fintype A] (v_in v_ter : A)
    (hv : v_in ≠ v_ter) (x : List A)
    (c : {c : A → A → ℝ // (∀ i j, 0 ≤ c i j) ∧ c v_ter v_ter = 0}) :
    (sppDDP A v_in v_ter hv).obj x c = -sppCostFrom c.1 v_in x := rfl

theorem sppDDP_isFinite (A : Type*) [Fintype A] (v_in v_ter : A)
    (hv : v_in ≠ v_ter) : (sppDDP A v_in v_ter hv).IsFinite :=
  ddp_isFinite_of_bounded (Fintype.card A - 1) fun x hx ↦
    ((sppDDP_feasible_iff v_in v_ter hv x).mp hx).2.1

theorem sppDDP_depth (A : Type*) [Fintype A] (v_in v_ter : A)
    (hv : v_in ≠ v_ter) :
    (sppDDP A v_in v_ter hv).depth (sppDDP_isFinite A v_in v_ter hv) = Fintype.card A - 1 := by
  have hd := one_le_sppDepth hv
  refine ddp_depth_eq _ (Fintype.card A - 1)
    (fun x hx ↦ ((sppDDP_feasible_iff v_in v_ter hv x).mp hx).2.1)
    ⟨List.replicate (Fintype.card A - 1) v_ter, ⟨by simp [hd], by simp, ?_⟩, by simp⟩
  rw [List.getLast?_replicate]; simp [show Fintype.card A - 1 ≠ 0 by omega]

theorem sppDDP_mem_stateInfty_iff {A : Type*} [Fintype A] (v_in v_ter : A)
    (hv : v_in ≠ v_ter) (x : List A) :
    x ∈ (sppDDP A v_in v_ter hv).stateInfty ↔
      Fintype.card A - 1 < x.length ∨
        (x.length = Fintype.card A - 1 ∧ x.getLast? ≠ some v_ter) := by
  rw [DDP.mem_stateInfty_iff]; have hd := one_le_sppDepth hv; constructor
  · intro hne; by_contra hok; push Not at hok; apply hne
    by_cases heq : x.length = Fintype.card A - 1
    · exact ⟨[], by simp [sppDDP_feasible_iff, hd, heq, hok.2 heq]⟩
    · exact ⟨[v_ter], by simp [sppDDP_feasible_iff]; omega⟩
  · rintro (hgt | ⟨heq, hne⟩) ⟨u, hu⟩
    · have := ((sppDDP_feasible_iff v_in v_ter hv _).mp hu).2.1; simp at this; omega
    · have h1 := ((sppDDP_feasible_iff v_in v_ter hv _).mp hu).2.1
      have h2 := ((sppDDP_feasible_iff v_in v_ter hv _).mp hu).2.2
      have hu0 : u = [] := List.length_eq_zero_iff.mp (by rw [List.length_append, heq] at h1; omega)
      simp only [hu0, List.append_nil] at h2; exact hne h2

/-- Shortest Path state equivalence `sppRel` (`L717–729`, `L2298–2312`). -/
def sppRel {A : Type*} (v_ter : A) (d : ℕ) (x y : List A) : Prop :=
  (x = [] ∧ y = []) ∨
  ((d < x.length ∨ (x.length = d ∧ x.getLast? ≠ some v_ter)) ∧
   (d < y.length ∨ (y.length = d ∧ y.getLast? ≠ some v_ter))) ∨
  (0 < x.length ∧ x.length < d ∧ x.length = y.length ∧ x.getLast? = y.getLast?) ∨
  (x.length = d ∧ x.getLast? = some v_ter ∧ y.length = d ∧ y.getLast? = some v_ter)

private lemma sppRel_equivalence {A : Type*} (v_ter : A) {d : ℕ} (hd : 1 ≤ d) :
    Equivalence (sppRel v_ter d) where
  refl x := by
    by_cases h0 : x = []
    · exact Or.inl ⟨h0, h0⟩
    · have hxpos := List.length_pos_of_ne_nil h0
      rcases lt_trichotomy x.length d with hlt | heq | hgt
      · exact Or.inr (Or.inr (Or.inl ⟨hxpos, hlt, rfl, rfl⟩))
      · by_cases hl : x.getLast? = some v_ter
        · exact Or.inr (Or.inr (Or.inr ⟨heq, hl, heq, hl⟩))
        · exact Or.inr (Or.inl ⟨Or.inr ⟨heq, hl⟩, Or.inr ⟨heq, hl⟩⟩)
      · exact Or.inr (Or.inl ⟨Or.inl hgt, Or.inl hgt⟩)
  symm := by
    rintro x y (⟨rfl, rfl⟩ | ⟨hx, hy⟩ | ⟨_, _, he, hlast⟩ | ⟨hxd, hx, hyd, hy⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨hy, hx⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, he.symm, hlast.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hyd, hy, hxd, hx⟩))
  trans := by
    rintro x y z (⟨rfl, rfl⟩ | ⟨hx, hy⟩ | ⟨hx1, hx2, hxy, hl1⟩ | ⟨hxd, hxl, hyd, hyl⟩)
      (⟨hy0, hz0⟩ | ⟨hy2, hz⟩ | ⟨hy1, _, hyz, hl2⟩ | ⟨hyd2, hyl2, hzd, hzl⟩)
    · exact Or.inl ⟨rfl, hz0⟩
    · rcases hy2 with h | ⟨h, _⟩ <;> simp at h; omega
    · simp at hy1
    · simp at hyd2; omega
    · rw [hy0, List.length_nil] at hy; rcases hy with h | ⟨h, _⟩ <;> omega
    · exact Or.inr (Or.inl ⟨hx, hz⟩)
    · rcases hy with h | ⟨h, _⟩ <;> omega
    · rcases hy with h | ⟨h, hne⟩ <;> [omega; exact False.elim (hne hyl2)]
    · rw [hy0, List.length_nil] at hxy; omega
    · rcases hy2 with h | ⟨h, _⟩ <;> omega
    · exact Or.inr (Or.inr (Or.inl ⟨hx1, hx2, hxy.trans hyz, hl1.trans hl2⟩))
    · omega
    · rw [hy0, List.length_nil] at hyd; omega
    · rcases hy2 with h | ⟨h, hne⟩ <;> [omega; exact False.elim (hne hyl)]
    · omega
    · exact Or.inr (Or.inr (Or.inr ⟨hxd, hxl, hzd, hzl⟩))

/-- `sppRel` is a right congruence on `List A`. -/
theorem sppRel_isRightCongruence {A : Type*} (v_ter : A) {d : ℕ} (hd : 1 ≤ d) :
    IsRightCongruence (sppRel v_ter d) := by
  refine ⟨sppRel_equivalence v_ter hd, fun x y u hxy ↦ ?_⟩
  rcases hxy with ⟨rfl, rfl⟩ | ⟨hx, hy⟩ | ⟨_, _, hlen, hlast⟩ | ⟨hxd, hxl, hyd, hyl⟩
  · exact (sppRel_equivalence v_ter hd).refl u
  · have hmono : ∀ z, d < z.length ∨ (z.length = d ∧ z.getLast? ≠ some v_ter) →
        d < (z ++ u).length ∨ ((z ++ u).length = d ∧ (z ++ u).getLast? ≠ some v_ter) := by
      intro z hz; cases u with
      | nil => simpa using hz
      | cons a u' => left; rcases hz with h | ⟨h, _⟩ <;> simp at h ⊢ <;> omega
    exact Or.inr (Or.inl ⟨hmono x hx, hmono y hy⟩)
  · have heq : (x ++ u).length = (y ++ u).length := by simp [hlen]
    have hgl : (x ++ u).getLast? = (y ++ u).getLast? := by
      cases u with
      | nil => simpa using hlast
      | cons a u' =>
        rw [List.getLast?_append_of_ne_nil x (List.cons_ne_nil a u'),
          List.getLast?_append_of_ne_nil y (List.cons_ne_nil a u')]
    rcases lt_trichotomy (x ++ u).length d with hlt | hdeq | hgt
    · exact Or.inr (Or.inr (Or.inl ⟨by simp; omega, hlt, heq, hgl⟩))
    · by_cases hl : (x ++ u).getLast? = some v_ter
      · exact Or.inr (Or.inr (Or.inr ⟨hdeq, hl, heq.symm.trans hdeq, hgl.symm.trans hl⟩))
      · exact Or.inr (Or.inl ⟨Or.inr ⟨hdeq, hl⟩,
          Or.inr ⟨heq.symm.trans hdeq, fun h ↦ hl (hgl.trans h)⟩⟩)
    · exact Or.inr (Or.inl ⟨Or.inl hgt, Or.inl (heq ▸ hgt)⟩)
  · cases u with
    | nil =>
      rw [List.append_nil, List.append_nil]
      exact Or.inr (Or.inr (Or.inr ⟨hxd, hxl, hyd, hyl⟩))
    | cons _ _ => exact Or.inr (Or.inl ⟨Or.inl (by simp [hxd]), Or.inl (by simp [hyd])⟩)

/-- `sppRel` has finite rank over `List A`. -/
theorem sppRel_hasFiniteRank {A : Type*} [Finite A] (v_ter : A) (d : ℕ) :
    HasFiniteRank (sppRel v_ter d) :=
  hasFiniteRank_of_bounded (sppRel v_ter d) d (List.replicate (d + 1) v_ter) fun x ↦
    if h : x.length ≤ d then Or.inl h
    else Or.inr (Or.inr (Or.inl ⟨Or.inl (by omega), Or.inl (by simp)⟩))

/-- `sppRel` preserves `stateInfty` (`assum:s_infinity`). -/
theorem sppRel_preservesStateInfty {A : Type*} [Fintype A] (v_in v_ter : A)
    (hv : v_in ≠ v_ter) :
    PreservesStateInfty (sppDDP A v_in v_ter hv) (sppRel v_ter (Fintype.card A - 1)) := by
  intro x hx y hy; rw [sppDDP_mem_stateInfty_iff] at hx hy; exact Or.inr (Or.inl ⟨hx, hy⟩)

/-- Verification of Karp–Held compatibility (`thm:KH` conditions (i)–(ii)) for SPP. -/
theorem sppRel_isKHCompatible {A : Type*} [Fintype A] (v_in v_ter : A)
    (hv : v_in ≠ v_ter) :
    IsKHCompatible (sppDDP A v_in v_ter hv) (sppRel v_ter (Fintype.card A - 1)) := by
  have hd := one_le_sppDepth hv
  refine ⟨⟨sppRel_isRightCongruence v_ter hd, sppRel_hasFiniteRank v_ter _, ?_⟩, ?_⟩
  · intro x y hxy; rw [DDP.simPi_iff_forall]; intro u
    rcases (sppRel_isRightCongruence v_ter hd).2 x y u hxy with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · rw [h1, h2]
    · have hi : ∀ z, Fintype.card A - 1 < z.length ∨
          (z.length = Fintype.card A - 1 ∧ z.getLast? ≠ some v_ter) →
          z ∉ (sppDDP A v_in v_ter hv).feasible := fun z hz hf ↦ by
        rcases hz with h | ⟨_, h⟩
        · have := ((sppDDP_feasible_iff v_in v_ter hv z).mp hf).2.1; omega
        · exact h ((sppDDP_feasible_iff v_in v_ter hv z).mp hf).2.2
      exact iff_of_false (hi _ h1) (hi _ h2)
    · simp only [sppDDP_feasible_iff, h3, h4]
    · simp only [sppDDP_feasible_iff, h1, h2, h3, h4, hd]
  · intro x y u v hxy hxu hxv c
    rcases hxy with ⟨rfl, rfl⟩ | ⟨hx, _⟩ | ⟨_, _, _, hlast⟩ | ⟨hxd, _, _, _⟩
    · ring
    · exact False.elim ((sppDDP_mem_stateInfty_iff v_in v_ter hv x).mpr hx ⟨u, hxu⟩)
    · have happ : ∀ w : List A,
          (sppDDP A v_in v_ter hv).obj (x ++ w) c - (sppDDP A v_in v_ter hv).obj (y ++ w) c =
            sppCostFrom c.1 v_in y - sppCostFrom c.1 v_in x := fun w ↦ by
        simp only [sppDDP_obj]; rw [sppCostFrom_append, sppCostFrom_append, hlast]; ring
      rw [happ u, happ v]
    · have hu : u = [] := List.length_eq_zero_iff.mp (by
        have := ((sppDDP_feasible_iff v_in v_ter hv _).mp hxu).2.1
        simp only [List.length_append, hxd] at this; omega)
      have hv0 : v = [] := List.length_eq_zero_iff.mp (by
        have := ((sppDDP_feasible_iff v_in v_ter hv _).mp hxv).2.1
        simp only [List.length_append, hxd] at this; omega)
      rw [hu, hv0, List.append_nil, List.append_nil]

/-- Verification of Assumption 3 (`assum:x_extension`) for SPP (via `c v_ter v_ter = 0`). -/
theorem spp_hasBoundedObjectiveExtension {A : Type*} [Fintype A]
    (v_in v_ter : A) (hv : v_in ≠ v_ter) :
    HasBoundedObjectiveExtension (sppDDP A v_in v_ter hv) (sppDDP_isFinite A v_in v_ter hv) := by
  intro x hx; rcases (sppDDP_feasible_iff v_in v_ter hv x).mp hx with ⟨_, _, hlast⟩
  let d := Fintype.card A - 1
  refine ⟨List.replicate (d - x.length) v_ter, ?_, ?_, fun c ↦ ?_⟩
  · rw [sppDDP_feasible_iff, List.length_append, List.length_replicate]
    refine ⟨by omega, by omega, ?_⟩
    by_cases h0 : d - x.length = 0
    · simpa [h0] using hlast
    · rw [List.getLast?_append_of_ne_nil _ (by simp [h0]), List.getLast?_replicate]; simp [h0]
  · simp [d, sppDDP_depth]; omega
  · simp only [sppDDP_obj]; rw [sppCostFrom_append, hlast]
    change -sppCostFrom c.1 v_in x ≤ -(sppCostFrom c.1 v_in x +
      sppCostFrom c.1 v_ter (List.replicate (d - x.length) v_ter))
    rw [sppCostFrom_replicate_self c.2.2, add_zero]

/-- Verification of Assumption 5 (`assum:partial_to_feasible`) for SPP. -/
theorem spp_hasPartialToFeasible {A : Type*} [Fintype A] (v_in v_ter : A)
    (hv : v_in ≠ v_ter) :
    HasPartialToFeasible (sppDDP A v_in v_ter hv) (sppRel v_ter (Fintype.card A - 1)) := by
  intro x hx; rw [sppDDP_mem_stateInfty_iff] at hx; push Not at hx
  have hd := one_le_sppDepth hv
  by_cases hfull : x.length = Fintype.card A - 1
  · exact ⟨[], x, (sppDDP_feasible_iff v_in v_ter hv x).mpr ⟨by omega, hfull.le, hx.2 hfull⟩,
      by simpa using (sppRel_equivalence v_ter hd).refl x⟩
  · exact ⟨[v_ter], x ++ [v_ter], (sppDDP_feasible_iff v_in v_ter hv _).mpr
      ⟨by simp, by simp; omega, by simp⟩, (sppRel_equivalence v_ter hd).refl _⟩

/-- Empty-word normalization for `sppDDP`. -/
theorem spp_nil_obj {A : Type*} [Fintype A] (v_in v_ter : A) (hv : v_in ≠ v_ter) :
    ([] : List A) ∈ (sppDDP A v_in v_ter hv).feasible →
      ∀ c : {c : A → A → ℝ // (∀ i j, 0 ≤ c i j) ∧ c v_ter v_ter = 0},
        (sppDDP A v_in v_ter hv).obj [] c = 0 :=
  fun h _ ↦ by have := ((sppDDP_feasible_iff v_in v_ter hv []).mp h).1; simp at this

/-! #### Repaired SPP Transition Law (`l < d`, L738), Explicit `tg`/`ι`, Penalty `M`, Fig. 4 -/

/-- SPP Karp–Held transition from `s_e` (`L737`). -/
theorem spp_khStep_nil {A : Type*} [Fintype A] (v_in v_ter : A)
    (hv : v_in ≠ v_ter) (a : A) :
    (khSDP (sppDDP A v_in v_ter hv) (sppRel v_ter (Fintype.card A - 1))
        (sppRel_isKHCompatible v_in v_ter hv)).step (Quot.mk _ []) a = Quot.mk _ [a] := rfl

/-- Repaired SPP transition law (`L738`, correcting `l < d - 1` to `l < d` so steps from
`s_{(1, a')}` up to `s_{(d-1, a)}` are included). -/
theorem spp_khStep_lt {A : Type*} [Fintype A] (v_in v_ter : A)
    (hv : v_in ≠ v_ter) {x : List A} (hlt : x.length + 1 < Fintype.card A - 1) (a : A)
    {y : List A} (hy_len : y.length = x.length + 1) (hy_last : y.getLast? = some a) :
    (khSDP (sppDDP A v_in v_ter hv) (sppRel v_ter (Fintype.card A - 1))
        (sppRel_isKHCompatible v_in v_ter hv)).step (Quot.mk _ x) a = Quot.mk _ y := by
  rw [khSDP_step_mk]
  exact Quot.sound (Or.inr (Or.inr (Or.inl ⟨by simp, by simp [hlt], by simp [hy_len],
    by simp [hy_last]⟩)))

/-- SPP Karp–Held final step reaching `s_d` when `x.length + 1 = d` and `a = v_ter` (`L739`). -/
theorem spp_khStep_final {A : Type*} [Fintype A] (v_in v_ter : A)
    (hv : v_in ≠ v_ter) {x : List A} (heq : x.length + 1 = Fintype.card A - 1) :
    let d := Fintype.card A - 1; let hKH := sppRel_isKHCompatible v_in v_ter hv
    (khSDP (sppDDP A v_in v_ter hv) (sppRel v_ter d) hKH).step (Quot.mk _ x) v_ter =
        Quot.mk _ (List.replicate d v_ter) ∧
      (khSDP (sppDDP A v_in v_ter hv) (sppRel v_ter d) hKH).step (Quot.mk _ x) v_ter ∈
        (khSDP (sppDDP A v_in v_ter hv) (sppRel v_ter d) hKH).final := by
  intro d hKH; have hd := one_le_sppDepth hv
  have hfea : x ++ [v_ter] ∈ (sppDDP A v_in v_ter hv).feasible :=
    (sppDDP_feasible_iff v_in v_ter hv _).mpr ⟨by simp, by simp [heq], by simp⟩
  have hrep_last : (List.replicate d v_ter).getLast? = some v_ter := by
    rw [List.getLast?_replicate]; simp [show d ≠ 0 by omega]
  rw [khSDP_step_mk]
  exact ⟨Quot.sound (Or.inr (Or.inr (Or.inr ⟨by simp [d, heq], by simp, List.length_replicate,
    hrep_last⟩))), (mem_khFinal_iff (sppDDP A v_in v_ter hv) (sppRel v_ter d) hKH
      (spp_nil_obj v_in v_ter hv) _).mpr hfea⟩

/-- SPP Karp–Held transition entering `s_∞` (`L740`). -/
theorem spp_khStep_stateInfty {A : Type*} [Fintype A] (v_in v_ter : A)
    (hv : v_in ≠ v_ter) (x : List A) (a : A)
    (hfail : Fintype.card A - 1 ≤ x.length ∨
      (x.length + 1 = Fintype.card A - 1 ∧ a ≠ v_ter)) :
    (khSDP (sppDDP A v_in v_ter hv) (sppRel v_ter (Fintype.card A - 1))
        (sppRel_isKHCompatible v_in v_ter hv)).step (Quot.mk _ x) a =
      @khStateInfty _ A (sppDDP A v_in v_ter hv) (sppRel v_ter (Fintype.card A - 1)) ⟨v_ter⟩
        (sppDDP_isFinite A v_in v_ter hv) := by
  rw [khSDP_step_mk, @eq_khStateInfty_iff _ A (sppDDP A v_in v_ter hv) _ ⟨v_ter⟩
      (sppDDP_isFinite A v_in v_ter hv) (sppRel_isKHCompatible v_in v_ter hv)
      (sppRel_preservesStateInfty v_in v_ter hv), sppDDP_mem_stateInfty_iff]
  rcases hfail with hge | ⟨heq, hne⟩
  · left; simp; omega
  · right; exact ⟨by simp [heq], by simp [hne]⟩

/-- Explicit Karp–Held extension `tg(x; c) = -cost(x.take d)` for SPP (`L787`). -/
def sppExtension {A : Type*} (d : ℕ) (v_in : A) (c : A → A → ℝ) (x : List A) : ℝ :=
  -sppCostFrom c v_in (x.take d)

/-- Explicit incremental reward `ι_SPP(s, a; c)` (`eq:iota_spp`, L792–794). -/
def sppIncrReward {A : Type*} (v_in v_ter : A) (d : ℕ) (s : Quot (sppRel v_ter d)) (a : A)
    (c : A → A → ℝ) : ℝ :=
  Quot.liftOn s (fun x ↦ sppExtension d v_in c (x ++ [a]) - sppExtension d v_in c x)
    (fun x y hxy ↦ by
      have hge : ∀ z : List A, d ≤ z.length → (z ++ [a]).take d = z.take d := fun z hz ↦
        List.take_append_of_le_length hz
      rcases hxy with ⟨rfl, rfl⟩ | ⟨hx, hy⟩ | ⟨_, hlt, hlen, hlast⟩ | ⟨hxd, _, hyd, _⟩
      · rfl
      · have hdx : d ≤ x.length := by rcases hx with h | ⟨h, _⟩ <;> omega
        have hdy : d ≤ y.length := by rcases hy with h | ⟨h, _⟩ <;> omega
        simp only [sppExtension, hge x hdx, hge y hdy, sub_self]
      · have hlen_le : (x ++ [a]).length ≤ d := by simp; omega
        have hylen_le : (y ++ [a]).length ≤ d := by simp [← hlen]; omega
        simp only [sppExtension, List.take_of_length_le hlt.le,
          List.take_of_length_le (hlen ▸ hlt.le), List.take_of_length_le hlen_le,
          List.take_of_length_le hylen_le, sppCostFrom_append, hlast]; ring
      · simp only [sppExtension, hge x hxd.ge, hge y hyd.ge, sub_self])

/-- Value of `sppIncrReward` before reaching depth `d` (`eq:iota_spp`, L792). -/
theorem sppIncrReward_lt {A : Type*} (v_in v_ter : A) {d : ℕ} {x : List A} (hx : x.length < d)
    (a : A) (c : A → A → ℝ) :
    sppIncrReward v_in v_ter d (Quot.mk _ x) a c = -c (x.getLast?.getD v_in) a := by
  change -sppCostFrom c v_in ((x ++ [a]).take d) - (-sppCostFrom c v_in (x.take d)) = _
  rw [List.take_of_length_le hx.le, List.take_of_length_le (by simp; omega), sppCostFrom_append]
  simp [sppCostFrom]

/-- Vanishing of `sppIncrReward` at or beyond depth `d` (`L794`). -/
theorem sppIncrReward_eq_zero_of_ge {A : Type*} (v_in v_ter : A) {d : ℕ} {x : List A}
    (hx : d ≤ x.length) (a : A) (c : A → A → ℝ) :
    sppIncrReward v_in v_ter d (Quot.mk _ x) a c = 0 := by
  change -sppCostFrom c v_in ((x ++ [a]).take d) - (-sppCostFrom c v_in (x.take d)) = 0
  rw [List.take_append_of_le_length hx, sub_self]

/-- Explicit additive Karp–Held SDP representing `sppDDP` (`sec:SPP`, App. B.2). -/
noncomputable def sppSDP (A : Type*) [Fintype A] (v_in v_ter : A)
    (hv : v_in ≠ v_ter) :
    SDP {c : A → A → ℝ // (∀ i j, 0 ≤ c i j) ∧ c v_ter v_ter = 0} A
      (Quot (sppRel v_ter (Fintype.card A - 1))) where
  fintypeA := inferInstance
  fintypeS := @Fintype.ofFinite _ (sppRel_hasFiniteRank v_ter (Fintype.card A - 1))
  s0 := (khSDP (sppDDP A v_in v_ter hv) (sppRel v_ter (Fintype.card A - 1))
    (sppRel_isKHCompatible v_in v_ter hv)).s0
  final := (khSDP (sppDDP A v_in v_ter hv) (sppRel v_ter (Fintype.card A - 1))
    (sppRel_isKHCompatible v_in v_ter hv)).final
  step := (khSDP (sppDDP A v_in v_ter hv) (sppRel v_ter (Fintype.card A - 1))
    (sppRel_isKHCompatible v_in v_ter hv)).step
  rewardStep ξ s a c := ξ + sppIncrReward v_in v_ter (Fintype.card A - 1) s a c.1

theorem sppSDP_isAdditive (A : Type*) [Fintype A] (v_in v_ter : A)
    (hv : v_in ≠ v_ter) :
    (sppSDP A v_in v_ter hv).IsAdditive
      (fun s a c ↦ sppIncrReward v_in v_ter (Fintype.card A - 1) s a c.1) := fun _ _ _ _ ↦ rfl

theorem sppSDP_represents (A : Type*) [Fintype A] (v_in v_ter : A)
    (hv : v_in ≠ v_ter) :
    (sppSDP A v_in v_ter hv).Represents (sppDDP A v_in v_ter hv) :=
  sdp_represents_of_extension (sppDDP A v_in v_ter hv) (sppRel v_ter (Fintype.card A - 1))
    (sppRel_isKHCompatible v_in v_ter hv) (spp_nil_obj v_in v_ter hv) (sppSDP A v_in v_ter hv)
    rfl rfl rfl (fun x c ↦ sppExtension (Fintype.card A - 1) v_in c.1 x)
    (fun s a c ↦ sppIncrReward v_in v_ter (Fintype.card A - 1) s a c.1)
    (sppSDP_isAdditive A v_in v_ter hv) (fun _ _ _ ↦ rfl)
    (fun c ↦ by simp [sppExtension])
    (fun x hx c ↦ by
      simp [sppDDP_obj, sppExtension,
        List.take_of_length_le ((sppDDP_feasible_iff v_in v_ter hv x).mp hx).2.1])

/-- Penalty bound `M = ∑ i, ∑ j, c i j + 1` (`L798`) for SPP's explicit `sppExtension`. -/
theorem sppExtension_penalty_bounds {A : Type*} [Fintype A] (v_in v_ter : A)
    (hv : v_in ≠ v_ter)
    (c : {c : A → A → ℝ // (∀ i j, 0 ≤ c i j) ∧ c v_ter v_ter = 0}) :
    let d := Fintype.card A - 1
    let M : ℝ := (∑ i : A, ∑ j : A, c.1 i j) + 1
    (∀ z : List A, sppExtension d v_in c.1 z - M ≤
        (sppDDP A v_in v_ter hv).optVal (sppDDP_isFinite A v_in v_ter hv) c) ∧
    (∀ x ∉ (sppDDP A v_in v_ter hv).stateInfty, ∀ a' : A,
      x ++ [a'] ∉ (sppDDP A v_in v_ter hv).stateInfty →
      let u : List A := if x.length + 1 = d then [] else [v_ter]
      (x ++ [a']) ++ u ∈ (sppDDP A v_in v_ter hv).feasible ∧
      0 < M + (sppDDP A v_in v_ter hv).obj ((x ++ [a']) ++ u) c - sppExtension d v_in c.1 x) := by
  classical
  intro d M; have hd := one_le_sppDepth hv
  have hsum_eq : ∑ e : A × A, c.1 e.1 e.2 = ∑ i : A, ∑ j : A, c.1 i j :=
    Fintype.sum_prod_type (fun e : A × A ↦ c.1 e.1 e.2)
  have hcell : ∀ i j : A, c.1 i j ≤ ∑ i : A, ∑ j : A, c.1 i j := fun i j ↦
    (Finset.single_le_sum (fun b _ ↦ c.2.1 i b) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ c.2.1 a b) (Finset.mem_univ _))
  have hmem_one : [v_ter] ∈ (sppDDP A v_in v_ter hv).feasible :=
    (sppDDP_feasible_iff v_in v_ter hv [v_ter]).mpr ⟨by simp, by simp [hd], by simp⟩
  have hopt_low : -(∑ i : A, ∑ j : A, c.1 i j) ≤
      (sppDDP A v_in v_ter hv).optVal (sppDDP_isFinite A v_in v_ter hv) c := by
    have hle := (sppDDP A v_in v_ter hv).obj_le_optVal (sppDDP_isFinite A v_in v_ter hv) hmem_one c
    simp only [sppDDP_obj, sppCostFrom, add_zero] at hle; linarith [hcell v_in v_ter]
  constructor
  · intro z; have hnn := sppCostFrom_nonneg c.2.1 v_in (z.take d)
    change -sppCostFrom c.1 v_in (z.take d) - M ≤ _; linarith
  · intro x hx a' hxa u; rw [sppDDP_mem_stateInfty_iff] at hx hxa; push Not at hx hxa
    have hx_lt : x.length < d := by have h1 := hxa.1; simp at h1; omega
    have hdiff : ∀ w : List A,
        (sppDDP A v_in v_ter hv).obj ((x ++ [a']) ++ w) c - sppExtension d v_in c.1 x =
          -(c.1 (x.getLast?.getD v_in) a' + sppCostFrom c.1 a' w) := fun w ↦ by
      simp only [sppDDP_obj, sppExtension, List.take_of_length_le hx_lt.le, List.append_assoc,
        sppCostFrom_append, List.singleton_append, sppCostFrom]; ring
    by_cases hfull : x.length + 1 = d
    · have hu : u = [] := by simp [u, hfull]
      have hlast : a' = v_ter := by have := hxa.2 (by simp [d, hfull]); simpa using this
      refine ⟨(sppDDP_feasible_iff v_in v_ter hv _).mpr ⟨by simp [hu], by simp [d, hu, hfull],
        by simp [hu, hlast]⟩, ?_⟩
      have hobj := hdiff u; rw [hu, sppCostFrom, add_zero] at hobj
      rw [hu]; linarith [hcell (x.getLast?.getD v_in) a']
    · have hu : u = [v_ter] := by simp [u, hfull]
      refine ⟨(sppDDP_feasible_iff v_in v_ter hv _).mpr ⟨by simp [hu], by simp [hu]; omega,
        by simp [hu]⟩, ?_⟩
      have hobj := hdiff u
      simp only [hu, sppCostFrom, add_zero] at hobj
      have hsum2 : c.1 (x.getLast?.getD v_in) a' + c.1 a' v_ter ≤ ∑ i : A, ∑ j : A, c.1 i j := by
        by_cases ha' : a' = v_ter
        · rw [ha', c.2.2, add_zero]; exact hcell (x.getLast?.getD v_in) v_ter
        · have hnd : [(x.getLast?.getD v_in, a'), (a', v_ter)].Nodup := by
            simp [List.nodup_cons, ha']
          have hsub : ([(x.getLast?.getD v_in, a'), (a', v_ter)].map
              fun e : A × A ↦ c.1 e.1 e.2).sum ≤ ∑ e : A × A, c.1 e.1 e.2 := by
            rw [← List.sum_toFinset _ hnd]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun e _ _ ↦ c.2.1 e.1 e.2
          simpa [hsum_eq] using hsub
      rw [hu]; linarith

/-- Instantiation of `prop:V^*_co_problem` and `thm:approximation` on the Karp–Held MDP of SPP. -/
theorem spp_khSDP_approx {A : Type*} [Fintype A] (v_in v_ter : A)
    (hv : v_in ≠ v_ter) (c : {c : A → A → ℝ // (∀ i j, 0 ≤ c i j) ∧ c v_ter v_ter = 0}) :
    let P := sppDDP A v_in v_ter hv; let r := sppRel v_ter (Fintype.card A - 1)
    let hfin := sppDDP_isFinite A v_in v_ter hv; let hKH := sppRel_isKHCompatible v_in v_ter hv
    let hs_inf := sppRel_preservesStateInfty v_in v_ter hv
    let hext := spp_hasBoundedObjectiveExtension v_in v_ter hv
    ∃ M0 > (0 : ℝ), ∀ M ≥ M0,
      @coOptValue _ A P r ⟨v_ter⟩ hfin hKH M (khSDP P r hKH).s0 c = P.optVal hfin c ∧
      ∀ {τ_seq : Fin (P.depth hfin + 2) → ℝ}, IsValidWeightSeq τ_seq →
        ∃ eps0 > (0 : ℝ), ∀ (V : Quot r → ℝ) (ε : ℝ) (π : Quot r → A),
          V (@khStateInfty _ A P r ⟨v_ter⟩ hfin) = 0 →
          @IsTauApprox (Quot r) (@Fintype.ofFinite _ hKH.1.2.1)
            (tauFn (khLayer P r hfin hKH hext) τ_seq) V
            (fun s ↦ @coOptValue _ A P r ⟨v_ter⟩ hfin hKH M s c) ε → ε ≤ eps0 →
          @IsGreedyPolicy (Quot r) A (@Fintype.ofFinite _ hKH.1.2.1) P.fintypeA ⟨v_ter⟩
            (detTrans (khSDP P r hKH).step)
            (fun s a ↦ @modifiedReward _ A P r ⟨v_ter⟩ hfin hKH M s a c) 1 V π →
          let k := @firstHitStep _ A P r ⟨v_ter⟩ hfin hKH hs_inf hext π
          let y := policyActions (khSDP P r hKH).step (khSDP P r hKH).s0 π k
          y ∈ P.feasible ∧
            P.optVal hfin c ≤ 2 * ε * τ_seq 0 * (P.depth hfin + 1 : ℝ) + P.obj y c :=
  @exists_penalty_thm_approximation _ A ⟨v_ter⟩ (sppDDP A v_in v_ter hv)
    (sppRel v_ter (Fintype.card A - 1)) (sppDDP_isFinite A v_in v_ter hv)
    (sppRel_isKHCompatible v_in v_ter hv) (sppRel_preservesStateInfty v_in v_ter hv)
    (spp_hasBoundedObjectiveExtension v_in v_ter hv) (spp_hasPartialToFeasible v_in v_ter hv)
    (spp_nil_obj v_in v_ter hv) c

/-- Concrete state equivalence and repaired transition checks for SPP Figure 4 (`d = 3`,
`L744–783`). -/
theorem sppFig4_witness :
    let hv : (0 : Fin 4) ≠ 3 := by decide
    let P := sppDDP (Fin 4) 0 3 hv; let r := sppRel (3 : Fin 4) 3
    let hKH := sppRel_isKHCompatible (0 : Fin 4) 3 hv
    r [(0 : Fin 4), 1] [1, 1] ∧
    (khSDP P r hKH).step (Quot.mk r [(1 : Fin 4)]) 1 = Quot.mk r [(0 : Fin 4), 1] ∧
    (khSDP P r hKH).step (Quot.mk r [(1 : Fin 4), 2]) 3 = Quot.mk r (List.replicate 3 3) ∧
    (khSDP P r hKH).step (Quot.mk r [(1 : Fin 4), 2]) 3 ∈ (khSDP P r hKH).final ∧
    (khSDP P r hKH).step (Quot.mk r [(1 : Fin 4), 2]) 0 =
      khStateInfty P r (sppDDP_isFinite (Fin 4) 0 3 hv) ∧
    [(3 : Fin 4)] ∈ P.feasible ∧ ¬ r [(3 : Fin 4)] [3, 3, 3] := by
  intro hv P r hKH
  have hstep11 : (khSDP P r hKH).step (Quot.mk r [(1 : Fin 4)]) 1 = Quot.mk r [(0 : Fin 4), 1] :=
    spp_khStep_lt (0 : Fin 4) 3 hv (by decide) 1 (by decide) (by decide)
  have hfin := spp_khStep_final (0 : Fin 4) 3 hv (x := [(1 : Fin 4), 2]) (by decide)
  refine ⟨Or.inr (Or.inr (Or.inl ⟨by decide, by decide, by decide, by decide⟩)),
    hstep11, hfin.1, hfin.2,
    spp_khStep_stateInfty (0 : Fin 4) 3 hv [(1 : Fin 4), 2] 0 (Or.inr ⟨by decide, by decide⟩),
    (sppDDP_feasible_iff (0 : Fin 4) 3 hv [3]).mpr ⟨by decide, by decide, by decide⟩, ?_⟩
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hlen, _⟩ | ⟨h, _⟩)
  · cases h
  · rcases h with h1 | ⟨h1, _⟩ <;> simp at h1
  · simp at hlen
  · simp at h

end SPP

end Papers.arxiv_2512_08601
