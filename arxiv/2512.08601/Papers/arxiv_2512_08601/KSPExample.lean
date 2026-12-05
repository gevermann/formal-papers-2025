module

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
# Multi-Constrained Bounded Knapsack Problem (KSP) Example

Formalization of the Multi-constrained Bounded Knapsack Problem instantiation (`ex:ksp`,
L210–221, L290–328, L547–589, and Figure 2) of Davidovich–Shtern–Wasserkrug–Megiddo
(`arXiv:2512.08601v1`):

- `kspDDP`, `kspPrefixOk`, `kspRel`, Karp–Held conditions (`kspRel_isKHCompatible`),
  Assumptions 3–5 (`ksp_hasBoundedObjectiveExtension`, `kspRel_preservesStateInfty`,
  `ksp_hasPartialToFeasible`).
- Explicit transition law (`ksp_khStep_lt`, `ksp_khStep_final`, `ksp_khStep_stateInfty`),
  extension `kspExtension` (`tg`), incremental reward `kspIncrReward` (`eq:iota_ksp`),
  and additive SDP `kspSDP` representing `kspDDP`.
- Explicit penalty threshold `M = n * ∑ j, |c j| + 1` (`kspExtension_penalty_bounds`),
  `thm:approximation` instantiation (`ksp_khSDP_approx`), and Figure 2 witness
  (`kspFig2_witness`).
-/

@[expose] public section

open ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2512_08601

section KSP

/-- Linear functional `∑_{j=0}^{d-1} f_j x_j` over a word `x : List (Fin n)`, zero-padded. -/
def kspLinSum {d n : ℕ} [NeZero n] (f : Fin d → ℝ) (x : List (Fin n)) : ℝ :=
  ∑ j : Fin d, f j * (((x[j.1]?.getD 0).1 : ℕ) : ℝ)

@[simp]
theorem kspLinSum_nil {d n : ℕ} [NeZero n] (f : Fin d → ℝ) :
    kspLinSum f ([] : List (Fin n)) = 0 := by simp [kspLinSum]

@[simp]
theorem kspLinSum_replicate_zero {d n : ℕ} [NeZero n] (f : Fin d → ℝ) (k : ℕ) :
    kspLinSum f (List.replicate k (0 : Fin n)) = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by rw [List.getElem?_replicate]; split_ifs <;> simp

private lemma kspLinSum_append {d n : ℕ} [NeZero n] (f : Fin d → ℝ) (x u : List (Fin n)) :
    kspLinSum f (x ++ u) = kspLinSum f x +
      ∑ j : Fin d, if x.length ≤ j.1 then f j * ((u[j.1 - x.length]?.getD 0).1 : ℝ) else 0 := by
  rw [kspLinSum, kspLinSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.1 < x.length
  · rw [List.getElem?_append_left hj, ite_eq_right (Nat.not_le_of_gt hj), add_zero]
  · have hge := Nat.le_of_not_gt hj
    rw [List.getElem?_append_right hge, List.getElem?_eq_none hge, ite_eq_left hge]; simp

private lemma kspLinSum_append_singleton_of_lt {d n : ℕ} [NeZero n] (f : Fin d → ℝ)
    {x : List (Fin n)} (hx : x.length < d) (a : Fin n) :
    kspLinSum f (x ++ [a]) = kspLinSum f x + f ⟨x.length, hx⟩ * (a.1 : ℝ) := by
  rw [kspLinSum_append]; congr 1
  have ht : ∀ j : Fin d, (if x.length ≤ j.1 then
      f j * ((([a] : List (Fin n))[j.1 - x.length]?.getD 0).1 : ℝ) else 0) =
      if j = ⟨x.length, hx⟩ then f ⟨x.length, hx⟩ * (a.1 : ℝ) else 0 := fun j ↦ by
    by_cases hj : j = ⟨x.length, hx⟩
    · rw [hj]; simp
    · rw [ite_eq_right hj]; split_ifs with hge
      · have : j.1 ≠ x.length := fun h ↦ hj (Fin.ext h)
        rw [List.getElem?_eq_none (by simp; omega)]; simp
      · rfl
  simp_rw [ht]; simp

private lemma kspLinSum_append_replicate_zero {d n : ℕ} [NeZero n] (f : Fin d → ℝ)
    (x : List (Fin n)) (k : ℕ) : kspLinSum f (x ++ List.replicate k 0) = kspLinSum f x := by
  rw [kspLinSum_append, Finset.sum_eq_zero (fun j _ ↦ by
    split_ifs <;> [rw [List.getElem?_replicate]; rfl]; split_ifs <;> simp), add_zero]

private lemma kspLinSum_le_append {d n : ℕ} [NeZero n] {f : Fin d → ℝ} (hf : ∀ j, 0 ≤ f j)
    (x u : List (Fin n)) : kspLinSum f x ≤ kspLinSum f (x ++ u) := by
  rw [kspLinSum_append]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ by
    split_ifs <;> [exact mul_nonneg (hf j) (Nat.cast_nonneg _); exact le_rfl])

private lemma kspLinSum_abs_le {d n : ℕ} [NeZero n] (f : Fin d → ℝ) (x : List (Fin n)) :
    |kspLinSum f x| ≤ (n : ℝ) * ∑ j : Fin d, |f j| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, mul_comm, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (x[j.1]?.getD 0).2.le) (abs_nonneg _)

/-- Multi-constrained bounded knapsack problem (`ex:ksp`, L210–221) as a
`(Fin d → ℝ)`-parametrized DDP over `Fin n`. -/
def kspDDP (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) : DDP (Fin d → ℝ) (Fin n) where
  fintypeA := inferInstance
  feasible := {x : List (Fin n) | x.length = d ∧ ∀ i : Fin m, kspLinSum (w i) x ≤ b i}
  feasible_nonempty := ⟨List.replicate d 0, List.length_replicate, fun i ↦ by
    rw [kspLinSum_replicate_zero]; exact hb i⟩
  obj x c := kspLinSum c x

@[simp, grind =]
theorem kspDDP_feasible_iff (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) (x : List (Fin n)) :
    x ∈ (kspDDP d m n w b hb).feasible ↔
      x.length = d ∧ ∀ i : Fin m, kspLinSum (w i) x ≤ b i := Iff.rfl

@[simp, grind =]
theorem kspDDP_obj (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) (x : List (Fin n)) (c : Fin d → ℝ) :
    (kspDDP d m n w b hb).obj x c = kspLinSum c x := rfl

theorem kspDDP_isFinite (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) : (kspDDP d m n w b hb).IsFinite :=
  ddp_isFinite_of_bounded d fun x hx ↦ ((kspDDP_feasible_iff d m n w b hb x).mp hx).1.le

theorem kspDDP_depth (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) :
    (kspDDP d m n w b hb).depth (kspDDP_isFinite d m n w b hb) = d :=
  ddp_depth_eq _ d (fun x hx ↦ ((kspDDP_feasible_iff d m n w b hb x).mp hx).1.le)
    ⟨List.replicate d 0, ⟨List.length_replicate, fun i ↦ by
      rw [kspLinSum_replicate_zero]; exact hb i⟩, List.length_replicate⟩

/-- Partial capacity-feasibility predicate `length ≤ d ∧ ∀ i, W_i(x) ≤ b_i` for KSP. -/
def kspPrefixOk (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (x : List (Fin n)) : Prop :=
  x.length ≤ d ∧ ∀ i : Fin m, kspLinSum (w i) x ≤ b i

private lemma kspPrefixOk_nil {d m n : ℕ} [NeZero n] (w : Fin m → Fin d → ℝ) {b : Fin m → ℝ}
    (hb : ∀ i, 0 ≤ b i) : kspPrefixOk d m n w b [] :=
  ⟨Nat.zero_le _, fun i ↦ by rw [kspLinSum_nil]; exact hb i⟩

theorem kspDDP_mem_stateInfty_iff (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i j, 0 ≤ w i j) (x : List (Fin n)) :
    x ∈ (kspDDP d m n w b hb).stateInfty ↔ ¬ kspPrefixOk d m n w b x := by
  rw [DDP.mem_stateInfty_iff, kspPrefixOk, not_and_or, not_le, not_forall]; constructor
  · intro hne; by_contra hok; push Not at hok; apply hne
    refine ⟨List.replicate (d - x.length) 0, ?_⟩
    rw [kspDDP_feasible_iff, List.length_append, List.length_replicate]
    exact ⟨by omega, fun i ↦ by rw [kspLinSum_append_replicate_zero]; exact hok.2 i⟩
  · rintro (hgt | ⟨i, hi⟩) ⟨u, hu⟩
    · have h1 := ((kspDDP_feasible_iff d m n w b hb _).mp hu).1
      rw [List.length_append] at h1; omega
    · have hw_le := kspLinSum_le_append (hw i) x u
      have hb_le := ((kspDDP_feasible_iff d m n w b hb _).mp hu).2 i; linarith

/-- Knapsack state equivalence `kspRel` (`L296–306`): equates dead-end strings (`¬ kspPrefixOk`),
the initial empty string `[]`, all feasible solutions (`s_d`), and partial prefixes of the same
length `< d` with identical partial capacities `W_i(x) = W_i(y) ≤ b_i`. -/
def kspRel (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (x y : List (Fin n)) : Prop :=
  (¬ kspPrefixOk d m n w b x ∧ ¬ kspPrefixOk d m n w b y) ∨
  (kspPrefixOk d m n w b x ∧ kspPrefixOk d m n w b y ∧
    ((x = [] ∧ y = []) ∨ (x.length = d ∧ y.length = d) ∨
     (0 < x.length ∧ x.length < d ∧ x.length = y.length ∧
       ∀ i : Fin m, kspLinSum (w i) x = kspLinSum (w i) y)))

private lemma kspRel_equivalence (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ) :
    Equivalence (kspRel d m n w b) where
  refl x := by
    by_cases hx : kspPrefixOk d m n w b x
    · right; refine ⟨hx, hx, ?_⟩
      by_cases hd : x.length = d
      · exact Or.inr (Or.inl ⟨hd, hd⟩)
      · cases hl : x.length with
        | zero => have h := List.length_eq_zero_iff.mp hl; exact Or.inl ⟨h, h⟩
        | succ _ => have := hx.1; exact Or.inr (Or.inr ⟨by omega, by omega, rfl, fun _ ↦ rfl⟩)
    · exact Or.inl ⟨hx, hx⟩
  symm := by
    rintro x y (⟨hx, hy⟩ | ⟨hx, hy, ⟨rfl, rfl⟩ | ⟨hxd, hyd⟩ | ⟨_, _, hlen, hw⟩⟩)
    · exact Or.inl ⟨hy, hx⟩
    · exact Or.inr ⟨hy, hx, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hy, hx, Or.inr (Or.inl ⟨hyd, hxd⟩)⟩
    · exact Or.inr ⟨hy, hx, Or.inr (Or.inr ⟨by omega, by omega, hlen.symm, fun i ↦ (hw i).symm⟩)⟩
  trans := by
    rintro x y z (⟨hx, hy⟩ | ⟨hx, hy, hxy'⟩) (⟨hy2, hz⟩ | ⟨hy2, hz, hyz'⟩)
    · exact Or.inl ⟨hx, hz⟩
    · exact False.elim (hy hy2)
    · exact False.elim (hy2 hy)
    · right; refine ⟨hx, hz, ?_⟩
      rcases hxy' with ⟨rfl, rfl⟩ | ⟨hxd, hyd⟩ | ⟨hx1, hx2, hxy, hw1⟩ <;>
        rcases hyz' with ⟨hy0, hz0⟩ | ⟨hyd2, hzd⟩ | ⟨hy1, _, hyz, hw2⟩
      · exact Or.inl ⟨rfl, hz0⟩
      · exact Or.inr (Or.inl ⟨hyd2, hzd⟩)
      · simp at hy1
      · rw [hy0, List.length_nil] at hyd; exact Or.inr (Or.inl ⟨hxd, by simp [hz0, hyd]⟩)
      · exact Or.inr (Or.inl ⟨hxd, hzd⟩)
      · omega
      · rw [hy0, List.length_nil] at hxy; omega
      · omega
      · exact Or.inr (Or.inr ⟨hx1, hx2, hxy.trans hyz, fun i ↦ (hw1 i).trans (hw2 i)⟩)

/-- `kspRel` is a right congruence on `List (Fin n)` when weights `w i j ≥ 0`. -/
theorem kspRel_isRightCongruence (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) : IsRightCongruence (kspRel d m n w b) := by
  refine ⟨kspRel_equivalence d m n w b, fun x y u hxy ↦ ?_⟩
  have hmono : ∀ z : List (Fin n), ¬ kspPrefixOk d m n w b z →
      ¬ kspPrefixOk d m n w b (z ++ u) := fun z hnz hzu ↦ hnz
    ⟨by have h1 := hzu.1; rw [List.length_append] at h1; omega,
     fun i ↦ (kspLinSum_le_append (hw i) z u).trans (hzu.2 i)⟩
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy, hcase⟩
  · exact Or.inl ⟨hmono x hx, hmono y hy⟩
  · rcases hcase with ⟨rfl, rfl⟩ | ⟨hxd, hyd⟩ | ⟨_, _, hlen, hweights⟩
    · exact (kspRel_equivalence d m n w b).refl u
    · cases u with
      | nil =>
        rw [List.append_nil, List.append_nil]
        exact Or.inr ⟨hx, hy, Or.inr (Or.inl ⟨hxd, hyd⟩)⟩
      | cons a u' =>
        have hbad : ∀ z, z.length = d → ¬ kspPrefixOk d m n w b (z ++ a :: u') := fun z hz h ↦ by
          have h1 := h.1; simp only [List.length_append, List.length_cons, hz] at h1; omega
        exact Or.inl ⟨hbad x hxd, hbad y hyd⟩
    · have hweq : ∀ i : Fin m, kspLinSum (w i) (x ++ u) = kspLinSum (w i) (y ++ u) := fun i ↦ by
        rw [kspLinSum_append, kspLinSum_append, ← hlen, hweights i]
      by_cases hxu : kspPrefixOk d m n w b (x ++ u)
      · have hyu : kspPrefixOk d m n w b (y ++ u) :=
          ⟨by have h1 := hxu.1; rw [List.length_append] at h1 ⊢; omega,
           fun i ↦ by rw [← hweq i]; exact hxu.2 i⟩
        right; refine ⟨hxu, hyu, ?_⟩
        by_cases hfull : (x ++ u).length = d
        · exact Or.inr (Or.inl ⟨hfull, by rw [List.length_append] at hfull ⊢; omega⟩)
        · exact Or.inr (Or.inr ⟨by rw [List.length_append]; omega, lt_of_le_of_ne hxu.1 hfull,
            by simp [hlen], hweq⟩)
      · exact Or.inl ⟨hxu, fun hok ↦ hxu
          ⟨by have h1 := hok.1; rw [List.length_append] at h1 ⊢; omega,
           fun i ↦ by rw [hweq i]; exact hok.2 i⟩⟩

/-- `kspRel` has finite rank over `List (Fin n)`. -/
theorem kspRel_hasFiniteRank (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ) :
    HasFiniteRank (kspRel d m n w b) :=
  hasFiniteRank_of_bounded (kspRel d m n w b) d (List.replicate (d + 1) 0) fun x ↦
    if h : x.length ≤ d then Or.inl h
    else Or.inr (Or.inl ⟨fun h1 ↦ h h1.1, fun h1 ↦ by have := h1.1; simp at this⟩)

/-- `kspRel` preserves `stateInfty` (`assum:s_infinity`). -/
theorem kspRel_preservesStateInfty (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i j, 0 ≤ w i j) :
    PreservesStateInfty (kspDDP d m n w b hb) (kspRel d m n w b) := fun x hx y hy ↦ by
  rw [kspDDP_mem_stateInfty_iff d m n w b hb hw] at hx hy; exact Or.inl ⟨hx, hy⟩

/-- Verification of Karp–Held compatibility (`thm:KH` conditions (i)–(ii)) for KSP. -/
theorem kspRel_isKHCompatible (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i j, 0 ≤ w i j) :
    IsKHCompatible (kspDDP d m n w b hb) (kspRel d m n w b) := by
  refine ⟨⟨kspRel_isRightCongruence d m n w b hw, kspRel_hasFiniteRank d m n w b, ?_⟩, ?_⟩
  · intro x y hxy; rw [DDP.simPi_iff_forall]; intro u
    rcases (kspRel_isRightCongruence d m n w b hw).2 x y u hxy with
      ⟨h1, h2⟩ | ⟨h1, h2, ⟨hx0, hy0⟩ | ⟨hxd, hyd⟩ | ⟨_, _, _, _⟩⟩
    · exact iff_of_false (fun h ↦ h1 ⟨h.1.le, h.2⟩) (fun h ↦ h2 ⟨h.1.le, h.2⟩)
    · simp only [kspDDP_feasible_iff, hx0, hy0]
    · exact iff_of_true ⟨hxd, h1.2⟩ ⟨hyd, h2.2⟩
    · simp only [kspDDP_feasible_iff]; exact iff_of_false (fun h ↦ by omega) (fun h ↦ by omega)
  · intro x y u v hxy hxu _ c
    have hx_ni : x ∉ (kspDDP d m n w b hb).stateInfty := fun hx ↦ hx ⟨u, hxu⟩
    rw [kspDDP_mem_stateInfty_iff d m n w b hb hw] at hx_ni
    have hlen : x.length = y.length := by
      rcases hxy with ⟨hx, _⟩ | ⟨_, _, ⟨rfl, rfl⟩ | ⟨hxd, hyd⟩ | ⟨_, _, hl, _⟩⟩
      · exact False.elim (hx_ni hx)
      · rfl
      · exact hxd.trans hyd.symm
      · exact hl
    have happ : ∀ w_ext : List (Fin n),
        (kspDDP d m n w b hb).obj (x ++ w_ext) c - (kspDDP d m n w b hb).obj (y ++ w_ext) c =
          kspLinSum c x - kspLinSum c y := fun w_ext ↦ by
      simp only [kspDDP_obj]; rw [kspLinSum_append, kspLinSum_append, ← hlen]; ring
    rw [happ u, happ v]

/-- Verification of Assumption 3 (`assum:x_extension`) for KSP. -/
theorem ksp_hasBoundedObjectiveExtension (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ)
    (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i) :
    HasBoundedObjectiveExtension (kspDDP d m n w b hb) (kspDDP_isFinite d m n w b hb) := by
  intro x hx; refine ⟨[], by simpa using hx, ?_, fun _ ↦ by simp⟩
  rw [List.append_nil, ((kspDDP_feasible_iff d m n w b hb x).mp hx).1, kspDDP_depth]

/-- Verification of Assumption 5 (`assum:partial_to_feasible`) for KSP. -/
theorem ksp_hasPartialToFeasible (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i j, 0 ≤ w i j) :
    HasPartialToFeasible (kspDDP d m n w b hb) (kspRel d m n w b) := by
  intro x hx; rw [kspDDP_mem_stateInfty_iff d m n w b hb hw, not_not] at hx
  refine ⟨List.replicate (d - x.length) 0, x ++ List.replicate (d - x.length) 0, ?_,
    (kspRel_equivalence d m n w b).refl _⟩
  rw [kspDDP_feasible_iff, List.length_append, List.length_replicate]
  exact ⟨by have := hx.1; omega, fun i ↦ by rw [kspLinSum_append_replicate_zero]; exact hx.2 i⟩

/-- Empty-word normalization for `kspDDP`. -/
theorem ksp_nil_obj (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) : ([] : List (Fin n)) ∈ (kspDDP d m n w b hb).feasible →
      ∀ c : Fin d → ℝ, (kspDDP d m n w b hb).obj [] c = 0 := fun _ c ↦ kspLinSum_nil c

/-! #### KSP Transition Law (`L310–314`), Explicit `tg` / `ι`, Penalty `M`, and Fig. 2 -/

/-- KSP Karp–Held transition step when `length + 1 < d` and capacity constraints hold (`L311`). -/
theorem ksp_khStep_lt {d m n : ℕ} [NeZero n] {w : Fin m → Fin d → ℝ} {b : Fin m → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i j, 0 ≤ w i j) {x : List (Fin n)} (hlt : x.length + 1 < d)
    (a : Fin n)
    (hcap : ∀ i : Fin m, kspLinSum (w i) x + w i ⟨x.length, by omega⟩ * (a.1 : ℝ) ≤ b i)
    {y : List (Fin n)} (hy_len : y.length = x.length + 1)
    (hy_w : ∀ i : Fin m,
      kspLinSum (w i) y = kspLinSum (w i) x + w i ⟨x.length, by omega⟩ * (a.1 : ℝ)) :
    (khSDP (kspDDP d m n w b hb) (kspRel d m n w b)
        (kspRel_isKHCompatible d m n w b hb hw)).step (Quot.mk _ x) a = Quot.mk _ y := by
  rw [khSDP_step_mk]
  refine Quot.sound (Or.inr ⟨⟨by simp; omega, fun i ↦ ?_⟩,
      ⟨by omega, fun i ↦ by rw [hy_w i]; exact hcap i⟩,
      Or.inr (Or.inr ⟨by simp, by simp [hlt], by simp [hy_len], fun i ↦ ?_⟩)⟩)
  · rw [kspLinSum_append_singleton_of_lt (w i) (by omega) a]; exact hcap i
  · rw [kspLinSum_append_singleton_of_lt (w i) (by omega) a, hy_w i]

/-- KSP Karp–Held transition step reaching final class `s_d` when `length + 1 = d` (`L312`). -/
theorem ksp_khStep_final {d m n : ℕ} [NeZero n] {w : Fin m → Fin d → ℝ} {b : Fin m → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i j, 0 ≤ w i j) {x : List (Fin n)} (heq : x.length + 1 = d)
    (a : Fin n)
    (hcap : ∀ i : Fin m, kspLinSum (w i) x + w i ⟨x.length, by omega⟩ * (a.1 : ℝ) ≤ b i) :
    let hKH := kspRel_isKHCompatible d m n w b hb hw
    (khSDP (kspDDP d m n w b hb) (kspRel d m n w b) hKH).step (Quot.mk _ x) a =
        Quot.mk _ (List.replicate d 0) ∧
      (khSDP (kspDDP d m n w b hb) (kspRel d m n w b) hKH).step (Quot.mk _ x) a ∈
        (khSDP (kspDDP d m n w b hb) (kspRel d m n w b) hKH).final := by
  intro hKH
  have hfea : x ++ [a] ∈ (kspDDP d m n w b hb).feasible := by
    rw [kspDDP_feasible_iff, List.length_append, List.length_singleton]
    exact ⟨heq, fun i ↦ by rw [kspLinSum_append_singleton_of_lt (w i) (by omega) a]; exact hcap i⟩
  rw [khSDP_step_mk]
  exact ⟨Quot.sound (Or.inr ⟨⟨by simp [heq], ((kspDDP_feasible_iff d m n w b hb _).mp hfea).2⟩,
      ⟨by simp, fun i ↦ by rw [kspLinSum_replicate_zero]; exact hb i⟩,
      Or.inr (Or.inl ⟨by simp [heq], List.length_replicate⟩)⟩),
    (mem_khFinal_iff (kspDDP d m n w b hb) (kspRel d m n w b) hKH
      (ksp_nil_obj d m n w b hb) _).mpr hfea⟩

/-- KSP Karp–Held transition step entering `s_∞` on capacity or depth violation (`L313`). -/
theorem ksp_khStep_stateInfty {d m n : ℕ} [NeZero n] {w : Fin m → Fin d → ℝ} {b : Fin m → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i j, 0 ≤ w i j) (x : List (Fin n)) (a : Fin n)
    (hfail : d ≤ x.length ∨ ∃ i : Fin m, b i < kspLinSum (w i) x +
      (if h : x.length < d then w i ⟨x.length, h⟩ * (a.1 : ℝ) else 0)) :
    (khSDP (kspDDP d m n w b hb) (kspRel d m n w b)
        (kspRel_isKHCompatible d m n w b hb hw)).step (Quot.mk _ x) a =
      khStateInfty (kspDDP d m n w b hb) (kspRel d m n w b) (kspDDP_isFinite d m n w b hb) := by
  rw [khSDP_step_mk, eq_khStateInfty_iff (kspDDP d m n w b hb) (kspRel d m n w b)
      (kspDDP_isFinite d m n w b hb) (kspRel_isKHCompatible d m n w b hb hw)
      (kspRel_preservesStateInfty d m n w b hb hw), kspDDP_mem_stateInfty_iff d m n w b hb hw]
  intro hok; rcases hfail with hge | ⟨i, hi⟩
  · have h1 := hok.1; simp at h1; omega
  · by_cases hlt : x.length < d
    · rw [dite_eq_left hlt] at hi
      have h2 := hok.2 i; rw [kspLinSum_append_singleton_of_lt (w i) hlt a] at h2; linarith
    · have h1 := hok.1; simp at h1; omega

/-- Longest valid prefix length `max L(x)` (or `0` when `L(x) = ∅`) for KSP (`L319–321`). -/
noncomputable def kspValidLen (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (x : List (Fin n)) : ℕ :=
  validPrefixLen (kspPrefixOk d m n w b) x

/-- Explicit Karp–Held objective extension `tg(x; c)` for KSP (`L319`). -/
noncomputable def kspExtension (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (x : List (Fin n)) (c : Fin d → ℝ) : ℝ :=
  kspLinSum c (x.take (kspValidLen d m n w b x))

/-- Agreement of `kspExtension` with `kspLinSum` on capacity-feasible prefixes. -/
theorem kspExtension_eq_obj_of_prefixOk {d m n : ℕ} [NeZero n] (w : Fin m → Fin d → ℝ)
    {b : Fin m → ℝ} (hb : ∀ i, 0 ≤ b i) {x : List (Fin n)} (hx : kspPrefixOk d m n w b x)
    (c : Fin d → ℝ) : kspExtension d m n w b x c = kspLinSum c x := by
  rw [kspExtension, kspValidLen, validPrefixLen_eq_of (kspPrefixOk_nil w hb) hx, List.take_length]

/-- Constancy of `kspExtension` across infeasible singleton extensions. -/
theorem kspExtension_append_singleton_of_bad {d m n : ℕ} [NeZero n] (w : Fin m → Fin d → ℝ)
    {b : Fin m → ℝ} (hb : ∀ i, 0 ≤ b i) {x : List (Fin n)} (a : Fin n)
    (hbad : ¬ kspPrefixOk d m n w b (x ++ [a])) (c : Fin d → ℝ) :
    kspExtension d m n w b (x ++ [a]) c = kspExtension d m n w b x c := by
  rw [kspExtension, kspExtension, kspValidLen, kspValidLen,
    take_validPrefixLen_append_singleton_of_bad (kspPrefixOk_nil w hb) a hbad]

/-- Explicit incremental reward `ι_KSP(s, a; c) = g̃(xa; c) - g̃(x; c)` (`eq:iota_ksp`,
L325–327) on `Quot (kspRel d m n w b)`. -/
noncomputable def kspIncrReward (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i j, 0 ≤ w i j) (s : Quot (kspRel d m n w b))
    (a : Fin n) (c : Fin d → ℝ) : ℝ :=
  Quot.liftOn s (fun x ↦ kspExtension d m n w b (x ++ [a]) c - kspExtension d m n w b x c)
    (fun x y hxy ↦ by
      rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy, ⟨rfl, rfl⟩ | ⟨hxd, hyd⟩ | ⟨_, hx_lt, hlen, hweights⟩⟩
      · have hbad : ∀ z, ¬ kspPrefixOk d m n w b z → ¬ kspPrefixOk d m n w b (z ++ [a]) :=
          fun z hnz hok ↦ hnz ⟨by have h1 := hok.1; simp at h1; omega,
            fun i ↦ (kspLinSum_le_append (hw i) z [a]).trans (hok.2 i)⟩
        rw [kspExtension_append_singleton_of_bad w hb a (hbad x hx) c,
          kspExtension_append_singleton_of_bad w hb a (hbad y hy) c, sub_self, sub_self]
      · rfl
      · have hbx : ¬ kspPrefixOk d m n w b (x ++ [a]) := fun h ↦ by have h1 := h.1; simp [hxd] at h1
        have hby : ¬ kspPrefixOk d m n w b (y ++ [a]) := fun h ↦ by have h1 := h.1; simp [hyd] at h1
        rw [kspExtension_append_singleton_of_bad w hb a hbx c,
          kspExtension_append_singleton_of_bad w hb a hby c, sub_self, sub_self]
      · have hy_lt : y.length < d := by omega
        have hfin : (⟨x.length, hx_lt⟩ : Fin d) = ⟨y.length, hy_lt⟩ := Fin.ext hlen
        have hweq : ∀ i, kspLinSum (w i) (x ++ [a]) = kspLinSum (w i) (y ++ [a]) := fun i ↦ by
          rw [kspLinSum_append_singleton_of_lt (w i) hx_lt a,
            kspLinSum_append_singleton_of_lt (w i) hy_lt a, hweights i, hfin]
        by_cases hxa : kspPrefixOk d m n w b (x ++ [a])
        · have hya : kspPrefixOk d m n w b (y ++ [a]) :=
            ⟨by simp at *; omega, fun i ↦ by rw [← hweq i]; exact hxa.2 i⟩
          rw [kspExtension_eq_obj_of_prefixOk w hb hxa c, kspExtension_eq_obj_of_prefixOk w hb hx c,
            kspExtension_eq_obj_of_prefixOk w hb hya c, kspExtension_eq_obj_of_prefixOk w hb hy c,
            kspLinSum_append_singleton_of_lt c hx_lt a,
            kspLinSum_append_singleton_of_lt c hy_lt a, hfin]; ring
        · have hya : ¬ kspPrefixOk d m n w b (y ++ [a]) := fun hok ↦ hxa
            ⟨by simp at *; omega, fun i ↦ by rw [hweq i]; exact hok.2 i⟩
          rw [kspExtension_append_singleton_of_bad w hb a hxa c,
            kspExtension_append_singleton_of_bad w hb a hya c, sub_self, sub_self])

/-- Value of `kspIncrReward` along a feasible transition step (`eq:iota_ksp`, L325). -/
theorem kspIncrReward_eq_of_prefixOk {d m n : ℕ} [NeZero n] (w : Fin m → Fin d → ℝ)
    (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i) (hw : ∀ i j, 0 ≤ w i j) {x : List (Fin n)}
    (hx : kspPrefixOk d m n w b x) (hlt : x.length < d) (a : Fin n)
    (hxa : kspPrefixOk d m n w b (x ++ [a])) (c : Fin d → ℝ) :
    kspIncrReward d m n w b hb hw (Quot.mk _ x) a c = c ⟨x.length, hlt⟩ * (a.1 : ℝ) := by
  change kspExtension d m n w b (x ++ [a]) c - kspExtension d m n w b x c = _
  rw [kspExtension_eq_obj_of_prefixOk w hb hxa c, kspExtension_eq_obj_of_prefixOk w hb hx c,
    kspLinSum_append_singleton_of_lt c hlt a]; ring

/-- Vanishing of `kspIncrReward` upon entering `s_∞` (`L327`). -/
theorem kspIncrReward_eq_zero_of_bad {d m n : ℕ} [NeZero n] (w : Fin m → Fin d → ℝ)
    (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i) (hw : ∀ i j, 0 ≤ w i j) (x : List (Fin n)) (a : Fin n)
    (hbad : ¬ kspPrefixOk d m n w b (x ++ [a])) (c : Fin d → ℝ) :
    kspIncrReward d m n w b hb hw (Quot.mk _ x) a c = 0 := by
  change kspExtension d m n w b (x ++ [a]) c - kspExtension d m n w b x c = 0
  rw [kspExtension_append_singleton_of_bad w hb a hbad c, sub_self]

/-- Explicit additive Karp–Held SDP representing `kspDDP` with incremental reward `eq:iota_ksp`. -/
noncomputable def kspSDP (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i j, 0 ≤ w i j) :
    SDP (Fin d → ℝ) (Fin n) (Quot (kspRel d m n w b)) where
  fintypeA := inferInstance
  fintypeS := @Fintype.ofFinite _ (kspRel_hasFiniteRank d m n w b)
  s0 := (khSDP (kspDDP d m n w b hb) (kspRel d m n w b)
    (kspRel_isKHCompatible d m n w b hb hw)).s0
  final := (khSDP (kspDDP d m n w b hb) (kspRel d m n w b)
    (kspRel_isKHCompatible d m n w b hb hw)).final
  step := (khSDP (kspDDP d m n w b hb) (kspRel d m n w b)
    (kspRel_isKHCompatible d m n w b hb hw)).step
  rewardStep ξ s a c := ξ + kspIncrReward d m n w b hb hw s a c

theorem kspSDP_isAdditive (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i j, 0 ≤ w i j) :
    (kspSDP d m n w b hb hw).IsAdditive (kspIncrReward d m n w b hb hw) := fun _ _ _ _ ↦ rfl

theorem kspSDP_represents (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i j, 0 ≤ w i j) :
    (kspSDP d m n w b hb hw).Represents (kspDDP d m n w b hb) :=
  sdp_represents_of_extension (kspDDP d m n w b hb) (kspRel d m n w b)
    (kspRel_isKHCompatible d m n w b hb hw) (ksp_nil_obj d m n w b hb) (kspSDP d m n w b hb hw)
    rfl rfl rfl (kspExtension d m n w b) (kspIncrReward d m n w b hb hw)
    (kspSDP_isAdditive d m n w b hb hw) (fun _ _ _ ↦ rfl)
    (fun c ↦ by rw [kspExtension_eq_obj_of_prefixOk w hb (kspPrefixOk_nil w hb) c, kspLinSum_nil])
    (fun x hx c ↦ let h := (kspDDP_feasible_iff d m n w b hb x).mp hx
      kspExtension_eq_obj_of_prefixOk w hb ⟨h.1.le, h.2⟩ c)

/-- Penalty bound `M = n * ∑ j, |c j| + 1` (`L550`) for KSP's explicit `kspExtension`. -/
theorem kspExtension_penalty_bounds (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ)
    (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i) (hw : ∀ i j, 0 ≤ w i j) (c : Fin d → ℝ) :
    let M : ℝ := (n : ℝ) * (∑ j : Fin d, |c j|) + 1
    (∀ z ∉ (kspDDP d m n w b hb).stateInfty,
      kspExtension d m n w b z c - M ≤
        (kspDDP d m n w b hb).optVal (kspDDP_isFinite d m n w b hb) c) ∧
    (∀ x ∉ (kspDDP d m n w b hb).stateInfty, ∀ a' : Fin n,
      x ++ [a'] ∉ (kspDDP d m n w b hb).stateInfty →
      0 < M + (kspDDP d m n w b hb).obj ((x ++ [a']) ++ List.replicate (d - (x.length + 1)) 0) c -
        kspExtension d m n w b x c) := by
  intro M
  have hopt_nn : 0 ≤ (kspDDP d m n w b hb).optVal (kspDDP_isFinite d m n w b hb) c := by
    have hmem : List.replicate d (0 : Fin n) ∈ (kspDDP d m n w b hb).feasible :=
      ⟨List.length_replicate, fun i ↦ by rw [kspLinSum_replicate_zero]; exact hb i⟩
    have hle := (kspDDP d m n w b hb).obj_le_optVal (kspDDP_isFinite d m n w b hb) hmem c
    rwa [kspDDP_obj, kspLinSum_replicate_zero] at hle
  constructor
  · intro z hz; rw [kspDDP_mem_stateInfty_iff d m n w b hb hw, not_not] at hz
    rw [kspExtension_eq_obj_of_prefixOk w hb hz c]
    have hbound := (abs_le.mp (kspLinSum_abs_le c z)).2; linarith
  · intro x hx a' hxa; rw [kspDDP_mem_stateInfty_iff d m n w b hb hw, not_not] at hx hxa
    rw [kspDDP_obj, kspLinSum_append_replicate_zero, kspExtension_eq_obj_of_prefixOk w hb hx c]
    have hlt : x.length < d := by have h1 := hxa.1; simp at h1; omega
    rw [kspLinSum_append_singleton_of_lt c hlt a']
    have hterm : |c ⟨x.length, hlt⟩ * (a'.1 : ℝ)| ≤ (n : ℝ) * ∑ j : Fin d, |c j| := by
      rw [abs_mul, mul_comm, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (by exact_mod_cast a'.2.le)
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j)) (Finset.mem_univ _))
        (abs_nonneg _) (Nat.cast_nonneg _)
    have hlow := (abs_le.mp hterm).1; linarith

/-- Instantiation of `prop:V^*_co_problem` and `thm:approximation` on the Karp–Held MDP of KSP. -/
theorem ksp_khSDP_approx (d m n : ℕ) [NeZero n] (w : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i j, 0 ≤ w i j) (c : Fin d → ℝ) :
    let P := kspDDP d m n w b hb; let r := kspRel d m n w b
    let hfin := kspDDP_isFinite d m n w b hb; let hKH := kspRel_isKHCompatible d m n w b hb hw
    let hs_inf := kspRel_preservesStateInfty d m n w b hb hw
    let hext := ksp_hasBoundedObjectiveExtension d m n w b hb
    ∃ M0 > (0 : ℝ), ∀ M ≥ M0,
      coOptValue P r hfin hKH M (khSDP P r hKH).s0 c = P.optVal hfin c ∧
      ∀ {τ_seq : Fin (P.depth hfin + 2) → ℝ}, IsValidWeightSeq τ_seq →
        ∃ eps0 > (0 : ℝ), ∀ (V : Quot r → ℝ) (ε : ℝ) (π : Quot r → Fin n),
          V (khStateInfty P r hfin) = 0 →
          @IsTauApprox (Quot r) (@Fintype.ofFinite _ hKH.1.2.1)
            (tauFn (khLayer P r hfin hKH hext) τ_seq) V
            (fun s ↦ coOptValue P r hfin hKH M s c) ε → ε ≤ eps0 →
          @IsGreedyPolicy (Quot r) (Fin n) (@Fintype.ofFinite _ hKH.1.2.1) P.fintypeA _
            (detTrans (khSDP P r hKH).step)
            (fun s a ↦ modifiedReward P r hfin hKH M s a c) 1 V π →
          let k := firstHitStep P r hfin hKH hs_inf hext π
          let y := policyActions (khSDP P r hKH).step (khSDP P r hKH).s0 π k
          y ∈ P.feasible ∧
            P.optVal hfin c ≤ 2 * ε * τ_seq 0 * (P.depth hfin + 1 : ℝ) + P.obj y c :=
  exists_penalty_thm_approximation (kspDDP d m n w b hb) (kspRel d m n w b)
    (kspDDP_isFinite d m n w b hb) (kspRel_isKHCompatible d m n w b hb hw)
    (kspRel_preservesStateInfty d m n w b hb hw) (ksp_hasBoundedObjectiveExtension d m n w b hb)
    (ksp_hasPartialToFeasible d m n w b hb hw) (ksp_nil_obj d m n w b hb) c

/-- Concrete KSP weight matrix `w = (2, 1, 2)` from Figure 2 (`eq:ksp_example`, L553–558). -/
def kspFig2W : Fin 1 → Fin 3 → ℝ := fun _ j ↦ ![2, 1, 2] j

/-- Concrete KSP budget `b = 4` from Figure 2 (`eq:ksp_example`, L555). -/
def kspFig2B : Fin 1 → ℝ := fun _ ↦ 4

/-- Concrete state equivalence, transition, and objective check for Figure 2 (`L553–558`). -/
theorem kspFig2_witness :
    let hb : ∀ i, 0 ≤ kspFig2B i := fun _ ↦ by norm_num [kspFig2B]
    let hw : ∀ i j, 0 ≤ kspFig2W i j := fun _ j ↦ by fin_cases j <;> norm_num [kspFig2W]
    let P := kspDDP 3 1 5 kspFig2W kspFig2B hb; let r := kspRel 3 1 5 kspFig2W kspFig2B
    let hKH := kspRel_isKHCompatible 3 1 5 kspFig2W kspFig2B hb hw
    r [(1 : Fin 5), 0] [0, 2] ∧ ¬ r [(1 : Fin 5), 0] [0, 1] ∧
    (khSDP P r hKH).step (Quot.mk r [(2 : Fin 5), 0]) 1 =
      khStateInfty P r (kspDDP_isFinite 3 1 5 kspFig2W kspFig2B hb) ∧
    (khSDP P r hKH).step (Quot.mk r [(2 : Fin 5), 0]) 0 = Quot.mk r (List.replicate 3 0) ∧
    (khSDP P r hKH).step (Quot.mk r [(2 : Fin 5), 0]) 0 ∈ (khSDP P r hKH).final ∧
    P.obj [(2 : Fin 5), 0, 0] (fun _ ↦ 1) = 2 := by
  intro hb hw P r hKH
  have hw10 : kspLinSum (kspFig2W 0) [(1 : Fin 5), 0] = 2 := by
    simp [kspLinSum, Fin.sum_univ_three, kspFig2W]
  have hw02 : kspLinSum (kspFig2W 0) [(0 : Fin 5), 2] = 2 := by
    simp [kspLinSum, Fin.sum_univ_three, kspFig2W]
  have hw01 : kspLinSum (kspFig2W 0) [(0 : Fin 5), 1] = 1 := by
    simp [kspLinSum, Fin.sum_univ_three, kspFig2W]
  have hw20 : kspLinSum (kspFig2W 0) [(2 : Fin 5), 0] = 4 := by
    simp [kspLinSum, Fin.sum_univ_three, kspFig2W]; norm_num
  have hok10 : kspPrefixOk 3 1 5 kspFig2W kspFig2B [(1 : Fin 5), 0] :=
    ⟨by decide, fun i ↦ by rw [Fin.eq_zero i, hw10]; norm_num [kspFig2B]⟩
  have hok02 : kspPrefixOk 3 1 5 kspFig2W kspFig2B [(0 : Fin 5), 2] :=
    ⟨by decide, fun i ↦ by rw [Fin.eq_zero i, hw02]; norm_num [kspFig2B]⟩
  have hfin20 := ksp_khStep_final hb hw (x := [(2 : Fin 5), 0]) (by decide) 0 fun i ↦ by
    rw [Fin.eq_zero i, hw20]; norm_num [kspFig2W, kspFig2B]
  refine ⟨Or.inr ⟨hok10, hok02, Or.inr (Or.inr ⟨by decide, by decide, rfl, fun i ↦ by
      rw [Fin.eq_zero i, hw10, hw02]⟩)⟩, ?_, ?_, hfin20.1, hfin20.2, ?_⟩
  · rintro (⟨hbad, _⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, hw_eq⟩⟩)
    · exact hbad hok10
    · cases h1
    · cases h1
    · have he := hw_eq 0; rw [hw10, hw01] at he; norm_num at he
  · exact ksp_khStep_stateInfty hb hw [(2 : Fin 5), 0] 1 (Or.inr ⟨0, by
      rw [hw20]; norm_num [kspFig2W, kspFig2B]⟩)
  · simp [P, kspDDP_obj, kspLinSum, Fin.sum_univ_three]

end KSP

end Papers.arxiv_2512_08601
