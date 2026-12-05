module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis and Shannon M. Tefft,
   "Examining $H$-Closed Ducci Sequences on $\mathbb{Z}_m^n$", arXiv:2502.03345 (v1),
   https://arxiv.org/abs/2502.03345. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2502_03345.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Ducci Cycles, Periods, Cycle Subgroups, and $H$-Closedness

This module defines Ducci cycles (`Papers.arxiv_2502_03345.cycle`),
lengths $\mathrm{Len}(\mathbf{u})$
(`Papers.arxiv_2502_03345.len`),
periods $\mathrm{Per}(\mathbf{u})$ (`Papers.arxiv_2502_03345.per`),
the basic Ducci sequence and $L_m(n), P_m(n)$, the cycle subgroup $K(\mathbb{Z}_m^n)$,
connected components $S(\mathbf{u})$ of the transition graph, and the notions of $H$-closed and
weakly $H$-closed Ducci sequences and spaces.

## Main declarations

- `Papers.arxiv_2502_03345.cycle`, `Papers.arxiv_2502_03345.len`,
  `Papers.arxiv_2502_03345.per`, `Papers.arxiv_2502_03345.cycleEquiv`,
  `Papers.arxiv_2502_03345.cycle_natCard`: Ducci cycle, length, period, and cardinality.
- `Papers.arxiv_2502_03345.basicTuple`, `Papers.arxiv_2502_03345.maxLen`,
  `Papers.arxiv_2502_03345.maxPer`, `Papers.arxiv_2502_03345.len_le_maxLen`,
  `Papers.arxiv_2502_03345.per_dvd_maxPer`: basic Ducci sequence, maximum length $L_m(n)$,
  maximum period $P_m(n)$, and Breuer's Lemma 1 bounds.
- `Papers.arxiv_2502_03345.cycleAddSubgroup`, `Papers.arxiv_2502_03345.cycleSubgroup`: the
  subgroup $K(\mathbb{Z}_m^n)$ of tuples belonging to some Ducci cycle.
- `Papers.arxiv_2502_03345.transitionComp`: the connected component $S(\mathbf{u})$ of
  $\mathbf{u}$ in the transition graph of $\mathbb{Z}_m^n$.
- `Papers.arxiv_2502_03345.IsHClosedSeq`, `Papers.arxiv_2502_03345.IsHClosed`,
  `Papers.arxiv_2502_03345.IsWeaklyHClosedSeq`, `Papers.arxiv_2502_03345.IsWeaklyHClosed`:
  $H$-closed and weakly $H$-closed sequences and spaces.

## Source correspondence

- Abstract & Section 1, line 49: `Papers.arxiv_2502_03345.exists_map_iterate_add_eq`
- Section 1, lines 60 & 69 (`(0, 1, 4) ∈ ℤ_6^3` example):
  `Papers.arxiv_2502_03345.seq_example_zmod6_zero`..`seq_example_zmod6_seven`,
  `Papers.arxiv_2502_03345.len_example_zmod6`, `Papers.arxiv_2502_03345.per_example_zmod6`,
  `Papers.arxiv_2502_03345.cycle_natCard_example_zmod6`
- Section 1, Definition 1, lines 62–68: `Papers.arxiv_2502_03345.cycle`,
  `Papers.arxiv_2502_03345.len`, `Papers.arxiv_2502_03345.per`,
  `Papers.arxiv_2502_03345.cycleEquiv`, `Papers.arxiv_2502_03345.cycle_natCard`
- Section 1, line 71 (Breuer Lemma 1): `Papers.arxiv_2502_03345.basicTuple`,
  `Papers.arxiv_2502_03345.maxLen`, `Papers.arxiv_2502_03345.maxPer`,
  `Papers.arxiv_2502_03345.len_le_maxLen`, `Papers.arxiv_2502_03345.per_dvd_maxPer`
- Section 1, line 74 (Breuer Def 4 / Paper1 Thm 1): `Papers.arxiv_2502_03345.cycleAddSubgroup`,
  `Papers.arxiv_2502_03345.cycleSubgroup`, `Papers.arxiv_2502_03345.shiftZPow_mem_cycleSubgroup`
- Section 1, line 79: `Papers.arxiv_2502_03345.IsHClosedSeq`,
  `Papers.arxiv_2502_03345.IsHClosed`
- Section 2, lines 155–157: `Papers.arxiv_2502_03345.transitionComp`,
  `Papers.arxiv_2502_03345.mem_transitionComp_iff_cycle_eq`,
  `Papers.arxiv_2502_03345.isHClosedSeq_iff_transitionComp_eq`
- Section 2, lines 228–231:
  `Papers.arxiv_2502_03345.isHClosedSeq_iff_exists_iterate_eq_shift`,
  `Papers.arxiv_2502_03345.IsWeaklyHClosedSeq`, `Papers.arxiv_2502_03345.IsWeaklyHClosed`,
  `Papers.arxiv_2502_03345.IsHClosedSeq.isWeaklyHClosedSeq`,
  `Papers.arxiv_2502_03345.isWeaklyHClosedSeq_iff_exists_iterate_eq_shiftZPow`
- Section 2, line 257: `Papers.arxiv_2502_03345.eq_sum_smul_shiftZPow_basicTuple`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_03345

section CycleAndPeriod

variable {n : ℕ} {R : Type*}

private lemma iterate_add_eq_of_ge {α : Type*} (f : α → α) {x : α} {α₀ β γ : ℕ}
    (h : (f^[α₀ + β]) x = (f^[α₀]) x) (hγ : α₀ ≤ γ) :
    (f^[γ + β]) x = (f^[γ]) x := by
  have h1 : γ + β = (γ - α₀) + (α₀ + β) := by omega
  have h2 : γ = (γ - α₀) + α₀ := by omega
  rw [h1, Function.iterate_add_apply, h, ← Function.iterate_add_apply, ← h2]

private lemma iterate_add_mul_eq_of_ge {α : Type*} (f : α → α) {x : α} {α₀ β γ : ℕ}
    (h : (f^[α₀ + β]) x = (f^[α₀]) x) (hγ : α₀ ≤ γ) (k : ℕ) :
    (f^[γ + k * β]) x = (f^[γ]) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show γ + (k + 1) * β = (γ + k * β) + β by rw [Nat.add_one_mul, Nat.add_assoc],
      iterate_add_eq_of_ge f h (by omega), ih]

variable [Add R]

/-- The Ducci cycle of $\mathbf{u}$:
$\{\mathbf{v} \mid \exists \alpha \in \mathbb{N}, \beta > 0,\,
\mathbf{v} = D^{\alpha + \beta}(\mathbf{u}) = D^\alpha(\mathbf{u})\}$. -/
def cycle (u : Fin n → R) : Set (Fin n → R) :=
  {v | ∃ α : ℕ, ∃ β > 0, v = (map^[α + β]) u ∧ (map^[α + β]) u = (map^[α]) u}

@[simp]
lemma mem_cycle_def (u v : Fin n → R) :
    v ∈ cycle u ↔ ∃ α : ℕ, ∃ β > 0, v = (map^[α + β]) u ∧ (map^[α + β]) u = (map^[α]) u :=
  Iff.rfl

lemma map_iterate_add_eq_shiftZPow_iff (u : Fin n → R) (β : ℤ) (α δ : ℕ) :
    (map^[α + δ]) (shiftZPow β u) = (map^[α]) (shiftZPow β u) ↔
      (map^[α + δ]) u = (map^[α]) u := by
  rw [map_iterate_shiftZPow, map_iterate_shiftZPow]
  exact (shiftZPow_injective β).eq_iff

variable [Finite R]

/-- Every Ducci sequence on `Fin n → R` for a finite carrier `R` enters a cycle. -/
lemma exists_map_iterate_add_eq (u : Fin n → R) :
    ∃ α : ℕ, ∃ β > 0, (map^[α + β]) u = (map^[α]) u := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (map^[k]) u)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i, j - i, Nat.sub_pos_of_lt hlt, by rw [Nat.add_sub_of_le (Nat.le_of_lt hlt), heq]⟩
  · exact ⟨j, i - j, Nat.sub_pos_of_lt hgt, by rw [Nat.add_sub_of_le (Nat.le_of_lt hgt), heq.symm]⟩

lemma exists_pos_exists_map_iterate_add_eq (u : Fin n → R) :
    ∃ β : ℕ, 0 < β ∧ ∃ α : ℕ, (map^[α + β]) u = (map^[α]) u := by
  obtain ⟨α, β, hβ, heq⟩ := exists_map_iterate_add_eq u
  exact ⟨β, hβ, α, heq⟩

/-- The Ducci length $\mathrm{Len}(\mathbf{u})$: the smallest $\alpha \in \mathbb{N}$
such that $D^{\alpha + \beta}(\mathbf{u}) = D^\alpha(\mathbf{u})$ for some $\beta > 0$. -/
noncomputable def len (u : Fin n → R) : ℕ := by
  classical
  exact Nat.find (exists_map_iterate_add_eq u)

/-- The Ducci period $\mathrm{Per}(\mathbf{u})$: the smallest $\beta > 0$ such that
$D^{\alpha + \beta}(\mathbf{u}) = D^\alpha(\mathbf{u})$ for some $\alpha \in \mathbb{N}$. -/
noncomputable def per (u : Fin n → R) : ℕ := by
  classical
  exact Nat.find (exists_pos_exists_map_iterate_add_eq u)

lemma exists_pos_map_iterate_len_add_eq (u : Fin n → R) :
    ∃ β > 0, (map^[len u + β]) u = (map^[len u]) u := by
  classical
  exact Nat.find_spec (exists_map_iterate_add_eq u)

lemma len_le_of_iterate_eq {u : Fin n → R} {α β : ℕ} (hβ : 0 < β)
    (h : (map^[α + β]) u = (map^[α]) u) :
    len u ≤ α := by
  classical
  exact Nat.find_min' (exists_map_iterate_add_eq u) ⟨β, hβ, h⟩

lemma per_pos (u : Fin n → R) : 0 < per u := by
  classical
  exact (Nat.find_spec (exists_pos_exists_map_iterate_add_eq u)).1

lemma exists_map_iterate_add_per_eq (u : Fin n → R) :
    ∃ α : ℕ, (map^[α + per u]) u = (map^[α]) u := by
  classical
  exact (Nat.find_spec (exists_pos_exists_map_iterate_add_eq u)).2

lemma per_le_of_iterate_eq {u : Fin n → R} {α β : ℕ} (hβ : 0 < β)
    (h : (map^[α + β]) u = (map^[α]) u) :
    per u ≤ β := by
  classical
  exact Nat.find_min' (exists_pos_exists_map_iterate_add_eq u) ⟨hβ, α, h⟩

@[simp]
lemma map_iterate_len_add_per (u : Fin n → R) :
    (map^[len u + per u]) u = (map^[len u]) u := by
  obtain ⟨β₀, hβ₀, hlen⟩ := exists_pos_map_iterate_len_add_eq u
  obtain ⟨α₀, hper⟩ := exists_map_iterate_add_per_eq u
  have hmul : α₀ ≤ α₀ * β₀ := Nat.le_mul_of_pos_right α₀ hβ₀
  calc
    (map^[len u + per u]) u
      = (map^[(len u + per u) + α₀ * β₀]) u :=
        (iterate_add_mul_eq_of_ge map hlen (Nat.le_add_right _ _) α₀).symm
    _ = (map^[(len u + α₀ * β₀) + per u]) u := by rw [Nat.add_right_comm]
    _ = (map^[len u + α₀ * β₀]) u := iterate_add_eq_of_ge map hper (by omega)
    _ = (map^[len u]) u := iterate_add_mul_eq_of_ge map hlen le_rfl α₀

lemma map_iterate_add_per_of_ge {u : Fin n → R} {α : ℕ} (hα : len u ≤ α) :
    (map^[α + per u]) u = (map^[α]) u :=
  iterate_add_eq_of_ge map (map_iterate_len_add_per u) hα

lemma map_iterate_add_mul_per_of_ge {u : Fin n → R} {α : ℕ} (hα : len u ≤ α) (k : ℕ) :
    (map^[α + k * per u]) u = (map^[α]) u :=
  iterate_add_mul_eq_of_ge map (map_iterate_len_add_per u) hα k

lemma per_dvd_of_iterate_eq {u : Fin n → R} {α β : ℕ} (h : (map^[α + β]) u = (map^[α]) u) :
    per u ∣ β := by
  rcases Nat.eq_zero_or_pos β with rfl | hβ
  · exact dvd_zero (per u)
  · have hlen : len u ≤ α := len_le_of_iterate_eq hβ h
    have hdiv : (α + β % per u) + (β / per u) * per u = α + β := by
      have hdm := Nat.div_add_mod β (per u)
      rw [Nat.mul_comm] at hdm
      omega
    have hr_eq : (map^[α + β % per u]) u = (map^[α]) u := by
      rw [← map_iterate_add_mul_per_of_ge (by omega) (β / per u), hdiv, h]
    rcases Nat.eq_zero_or_pos (β % per u) with hr0 | hr_pos
    · exact Nat.dvd_of_mod_eq_zero hr0
    · have hle := per_le_of_iterate_eq hr_pos hr_eq
      have hlt := Nat.mod_lt β (per_pos u)
      omega

lemma map_iterate_add_eq_iff_per_dvd {u : Fin n → R} {α d : ℕ} (hα : len u ≤ α) :
    (map^[α + d]) u = (map^[α]) u ↔ per u ∣ d := by
  refine ⟨per_dvd_of_iterate_eq, fun ⟨k, hk⟩ ↦ ?_⟩
  rw [hk, mul_comm]
  exact map_iterate_add_mul_per_of_ge hα k

lemma mem_cycle_iff_exists_ge_len (u v : Fin n → R) :
    v ∈ cycle u ↔ ∃ α ≥ len u, v = (map^[α]) u := by
  constructor
  · rintro ⟨α, β, hβ, rfl, heq⟩
    have hlen : len u ≤ α := len_le_of_iterate_eq hβ heq
    exact ⟨α + β, by omega, rfl⟩
  · rintro ⟨α, hα, rfl⟩
    exact ⟨α, per u, per_pos u,
      (map_iterate_add_per_of_ge hα).symm, map_iterate_add_per_of_ge hα⟩

lemma mem_cycle_iff_exists_lt_per (u v : Fin n → R) :
    v ∈ cycle u ↔ ∃ k < per u, v = (map^[len u + k]) u := by
  rw [mem_cycle_iff_exists_ge_len]
  constructor
  · rintro ⟨α, hα, rfl⟩
    let d := α - len u
    refine ⟨d % per u, Nat.mod_lt d (per_pos u), ?_⟩
    have hα_eq : α = (len u + d % per u) + (d / per u) * per u := by
      have hdiv := Nat.div_add_mod d (per u)
      rw [Nat.mul_comm] at hdiv
      omega
    rw [hα_eq, map_iterate_add_mul_per_of_ge (Nat.le_add_right _ _)]
  · rintro ⟨k, _, rfl⟩
    exact ⟨len u + k, Nat.le_add_right _ _, rfl⟩

lemma mem_cycle_self_iff_len_eq_zero (u : Fin n → R) :
    u ∈ cycle u ↔ len u = 0 := by
  constructor
  · rintro ⟨α, β, hβ, heq1, heq2⟩
    have hu : (map^[0 + β]) u = (map^[0]) u := by
      calc
        (map^[0 + β]) u = (map^[β]) ((map^[α]) u) := by
          rw [zero_add]; exact congrArg (map^[β]) (heq1.trans heq2)
        _ = (map^[α + β]) u := by rw [← Function.iterate_add_apply, add_comm]
        _ = (map^[0]) u := heq1.symm
    exact Nat.eq_zero_of_le_zero (len_le_of_iterate_eq hβ hu)
  · intro h0
    exact (mem_cycle_iff_exists_ge_len u u).mpr ⟨0, by omega, rfl⟩

lemma mem_cycle_self_iff_exists_pos_iterate_eq (u : Fin n → R) :
    u ∈ cycle u ↔ ∃ β > 0, (map^[β]) u = u := by
  constructor
  · intro hu
    have h0 : len u = 0 := (mem_cycle_self_iff_len_eq_zero u).mp hu
    exact ⟨per u, per_pos u, by simpa [h0] using map_iterate_len_add_per u⟩
  · rintro ⟨β, hβ, heq⟩
    exact ⟨0, β, hβ, by simpa using heq.symm, by simpa using heq⟩

lemma mem_cycle_self_iff_iterate_per_eq (u : Fin n → R) :
    u ∈ cycle u ↔ (map^[per u]) u = u := by
  constructor
  · intro hu
    have h0 : len u = 0 := (mem_cycle_self_iff_len_eq_zero u).mp hu
    simpa [h0] using map_iterate_len_add_per u
  · intro hper
    exact (mem_cycle_self_iff_exists_pos_iterate_eq u).mpr ⟨per u, per_pos u, hper⟩

lemma map_iterate_len_add_injective (u : Fin n → R) :
    Function.Injective (fun k : Fin (per u) ↦ (map^[len u + k.val]) u) := by
  intro i j hij
  dsimp at hij
  rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
  · rw [show len u + j.val = (len u + i.val) + (j.val - i.val) by omega] at hij
    have := per_le_of_iterate_eq (Nat.sub_pos_of_lt hlt) hij.symm
    omega
  · exact Fin.ext heq
  · rw [show len u + i.val = (len u + j.val) + (i.val - j.val) by omega] at hij
    have := per_le_of_iterate_eq (Nat.sub_pos_of_lt hgt) hij
    omega

/-- Canonical bijection between `Fin (per u)` and `cycle u`. -/
noncomputable def cycleEquiv (u : Fin n → R) : Fin (per u) ≃ cycle u :=
  Equiv.ofBijective
    (fun k ↦ ⟨(map^[len u + k.val]) u, (mem_cycle_iff_exists_lt_per u _).mpr ⟨k.val, k.isLt, rfl⟩⟩)
    ⟨fun _ _ hij ↦ map_iterate_len_add_injective u (Subtype.ext_iff.mp hij),
      fun ⟨v, hv⟩ ↦ by
        obtain ⟨k, hk, rfl⟩ := (mem_cycle_iff_exists_lt_per u v).mp hv
        exact ⟨⟨k, hk⟩, rfl⟩⟩

/-- The cardinality of the Ducci cycle of $\mathbf{u}$ equals $\mathrm{Per}(\mathbf{u})$. -/
lemma cycle_natCard (u : Fin n → R) : Nat.card (cycle u) = per u := by
  rw [← Nat.card_congr (cycleEquiv u), Nat.card_fin]

@[simp]
lemma cycle_map_iterate (r : ℕ) (u : Fin n → R) : cycle ((map^[r]) u) = cycle u := by
  ext v
  constructor
  · rintro ⟨α, β, hβ, rfl, heq⟩
    refine ⟨α + r, β, hβ, ?_, ?_⟩
    · rw [← Function.iterate_add_apply, Nat.add_right_comm]
    · rwa [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_right_comm] at heq
  · intro hv
    obtain ⟨α, hα, rfl⟩ := (mem_cycle_iff_exists_ge_len u v).mp hv
    have hle : r ≤ r * per u := Nat.le_mul_of_pos_right r (per_pos u)
    let m := α + r * per u - r
    have hm : m + r = α + r * per u := by omega
    have hαr : len u ≤ α + r * per u := by omega
    refine ⟨m, per u, per_pos u, ?_, ?_⟩
    · rw [← Function.iterate_add_apply, Nat.add_right_comm, hm,
        map_iterate_add_per_of_ge hαr, map_iterate_add_mul_per_of_ge hα r]
    · rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_right_comm, hm,
        map_iterate_add_per_of_ge hαr]

@[simp]
lemma per_map_iterate (r : ℕ) (u : Fin n → R) : per ((map^[r]) u) = per u := by
  rw [← cycle_natCard, cycle_map_iterate, cycle_natCard]

@[simp]
lemma len_shiftZPow (β : ℤ) (u : Fin n → R) : len (shiftZPow β u) = len u := by
  apply le_antisymm
  · obtain ⟨d, hd, heq⟩ := exists_pos_map_iterate_len_add_eq u
    exact len_le_of_iterate_eq hd ((map_iterate_add_eq_shiftZPow_iff u β _ _).mpr heq)
  · obtain ⟨d, hd, heq⟩ := exists_pos_map_iterate_len_add_eq (shiftZPow β u)
    exact len_le_of_iterate_eq hd ((map_iterate_add_eq_shiftZPow_iff u β _ _).mp heq)

@[simp]
lemma per_shiftZPow (β : ℤ) (u : Fin n → R) : per (shiftZPow β u) = per u := by
  apply le_antisymm
  · obtain ⟨α, heq⟩ := exists_map_iterate_add_per_eq u
    exact per_le_of_iterate_eq (per_pos u) ((map_iterate_add_eq_shiftZPow_iff u β _ _).mpr heq)
  · obtain ⟨α, heq⟩ := exists_map_iterate_add_per_eq (shiftZPow β u)
    exact per_le_of_iterate_eq (per_pos _) ((map_iterate_add_eq_shiftZPow_iff u β _ _).mp heq)

lemma cycle_shiftZPow (β : ℤ) (u : Fin n → R) :
    cycle (shiftZPow β u) = shiftZPow β '' cycle u := by
  ext v
  simp only [Set.mem_image, mem_cycle_iff_exists_ge_len, len_shiftZPow]
  constructor
  · rintro ⟨α, hα, rfl⟩
    refine ⟨(map^[α]) u, ⟨α, hα, rfl⟩, ?_⟩
    exact (map_iterate_shiftZPow α β u).symm
  · rintro ⟨w, ⟨α, hα, rfl⟩, rfl⟩
    exact ⟨α, hα, (map_iterate_shiftZPow α β u).symm⟩

lemma exists_mem_cycle_iff_mem_cycle_self (u : Fin n → R) :
    (∃ w : Fin n → R, u ∈ cycle w) ↔ u ∈ cycle u := by
  refine ⟨?_, fun hu ↦ ⟨u, hu⟩⟩
  rintro ⟨w, hw⟩
  obtain ⟨α, hα, rfl⟩ := (mem_cycle_iff_exists_ge_len w u).mp hw
  refine (mem_cycle_self_iff_exists_pos_iterate_eq _).mpr ⟨per w, per_pos w, ?_⟩
  rw [← Function.iterate_add_apply, add_comm, map_iterate_add_per_of_ge hα]

lemma cycle_eq_of_mem_cycle {u v : Fin n → R} (hv : v ∈ cycle u) : cycle v = cycle u := by
  obtain ⟨α, _, rfl⟩ := (mem_cycle_iff_exists_ge_len u v).mp hv
  exact cycle_map_iterate α u

end CycleAndPeriod

section ZeroTupleAndExampleZMod6

variable {n : ℕ} {R : Type*}

@[simp]
lemma cycle_zero [AddZeroClass R] : cycle (0 : Fin n → R) = {0} := by
  ext v
  simp only [mem_cycle_def, Set.mem_singleton_iff]
  refine ⟨fun ⟨α, _, _, hv, _⟩ ↦ hv.trans (map_iterate_zero _), ?_⟩
  rintro rfl
  exact ⟨0, 1, Nat.zero_lt_one, (map_iterate_zero 1).symm, map_iterate_zero 1⟩

@[simp]
lemma len_zero [AddZeroClass R] [Finite R] : len (0 : Fin n → R) = 0 := by
  rw [← mem_cycle_self_iff_len_eq_zero, cycle_zero, Set.mem_singleton_iff]

@[simp]
lemma per_zero [AddZeroClass R] [Finite R] : per (0 : Fin n → R) = 1 :=
  le_antisymm (per_le_of_iterate_eq (α := 0) Nat.zero_lt_one (by simp)) (per_pos _)

/-- Sequence terms 0..7 for the introductory example $(0, 1, 4) \in \mathbb{Z}_6^3$. -/
lemma seq_example_zmod6_zero : seq (![0, 1, 4] : Fin 3 → ZMod 6) 0 = ![0, 1, 4] := rfl
lemma seq_example_zmod6_one : seq (![0, 1, 4] : Fin 3 → ZMod 6) 1 = ![1, 5, 4] := by decide
lemma seq_example_zmod6_two : seq (![0, 1, 4] : Fin 3 → ZMod 6) 2 = ![0, 3, 5] := by decide
lemma seq_example_zmod6_three : seq (![0, 1, 4] : Fin 3 → ZMod 6) 3 = ![3, 2, 5] := by decide
lemma seq_example_zmod6_four : seq (![0, 1, 4] : Fin 3 → ZMod 6) 4 = ![5, 1, 2] := by decide
lemma seq_example_zmod6_five : seq (![0, 1, 4] : Fin 3 → ZMod 6) 5 = ![0, 3, 1] := by decide
lemma seq_example_zmod6_six : seq (![0, 1, 4] : Fin 3 → ZMod 6) 6 = ![3, 4, 1] := by decide
lemma seq_example_zmod6_seven : seq (![0, 1, 4] : Fin 3 → ZMod 6) 7 = ![1, 5, 4] := by decide

private lemma map_iterate_example_zmod6_cycle :
    (map^[1 + 6]) (![0, 1, 4] : Fin 3 → ZMod 6) = (map^[1]) (![0, 1, 4] : Fin 3 → ZMod 6) := by
  decide

/-- Period of $(0, 1, 4) \in \mathbb{Z}_6^3$ is $\mathrm{Per}(0, 1, 4) = 6$. -/
lemma per_example_zmod6 : per (![0, 1, 4] : Fin 3 → ZMod 6) = 6 := by
  have hdvd : per (![0, 1, 4] : Fin 3 → ZMod 6) ∣ 6 :=
    per_dvd_of_iterate_eq map_iterate_example_zmod6_cycle
  have hle : per (![0, 1, 4] : Fin 3 → ZMod 6) ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  have hlen : len (![0, 1, 4] : Fin 3 → ZMod 6) ≤ 1 :=
    len_le_of_iterate_eq (by decide) map_iterate_example_zmod6_cycle
  have hndvd2 : ¬ per (![0, 1, 4] : Fin 3 → ZMod 6) ∣ 2 := by
    rw [← map_iterate_add_eq_iff_per_dvd hlen]; decide
  have hndvd3 : ¬ per (![0, 1, 4] : Fin 3 → ZMod 6) ∣ 3 := by
    rw [← map_iterate_add_eq_iff_per_dvd hlen]; decide
  have hpos := per_pos (![0, 1, 4] : Fin 3 → ZMod 6)
  set d := per (![0, 1, 4] : Fin 3 → ZMod 6)
  have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases hcases with h | h | h | h | h | h
  · exact absurd (by rw [h]; exact one_dvd 2) hndvd2
  · exact absurd (by rw [h]) hndvd2
  · exact absurd (by rw [h]) hndvd3
  · rw [h] at hdvd; exact absurd hdvd (by decide)
  · rw [h] at hdvd; exact absurd hdvd (by decide)
  · exact h

/-- Length of $(0, 1, 4) \in \mathbb{Z}_6^3$ is $\mathrm{Len}(0, 1, 4) = 1$. -/
lemma len_example_zmod6 : len (![0, 1, 4] : Fin 3 → ZMod 6) = 1 := by
  have hlen : len (![0, 1, 4] : Fin 3 → ZMod 6) ≤ 1 :=
    len_le_of_iterate_eq (by decide) map_iterate_example_zmod6_cycle
  have hne0 : len (![0, 1, 4] : Fin 3 → ZMod 6) ≠ 0 := by
    intro h0
    have heq : (map^[0 + 6]) (![0, 1, 4] : Fin 3 → ZMod 6) =
        (map^[0]) (![0, 1, 4] : Fin 3 → ZMod 6) := by
      have := map_iterate_len_add_per (![0, 1, 4] : Fin 3 → ZMod 6)
      rwa [h0, per_example_zmod6] at this
    revert heq; decide
  omega

/-- Cardinality of the Ducci cycle of $(0, 1, 4) \in \mathbb{Z}_6^3$ is $6$. -/
lemma cycle_natCard_example_zmod6 :
    Nat.card (cycle (![0, 1, 4] : Fin 3 → ZMod 6)) = 6 := by
  rw [cycle_natCard, per_example_zmod6]

end ZeroTupleAndExampleZMod6

section BasicTupleAndCycleSubgroup

variable {m n : ℕ} {R : Type*}

/-- Additive subgroup $K(R^n)$ of tuples belonging to some Ducci cycle in `Fin n → R`. -/
def cycleAddSubgroup (R : Type*) (n : ℕ) [AddCommGroup R] [Finite R] :
    AddSubgroup (Fin n → R) where
  carrier := {u | ∃ w : Fin n → R, u ∈ cycle w}
  zero_mem' := ⟨0, by simp⟩
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq, exists_mem_cycle_iff_mem_cycle_self,
      mem_cycle_self_iff_exists_pos_iterate_eq] at hu hv ⊢
    rcases hu with ⟨β₁, hβ₁, hu_eq⟩
    rcases hv with ⟨β₂, hβ₂, hv_eq⟩
    refine ⟨β₁ * β₂, Nat.mul_pos hβ₁ hβ₂, ?_⟩
    rw [map_iterate_add,
      show (map^[β₁ * β₂]) u = u by
        rw [mul_comm]
        simpa using iterate_add_mul_eq_of_ge map (α₀ := 0) (by simpa using hu_eq) le_rfl β₂,
      show (map^[β₁ * β₂]) v = v by
        simpa using iterate_add_mul_eq_of_ge map (α₀ := 0) (by simpa using hv_eq) le_rfl β₁]
  neg_mem' {u} hu := by
    rw [Set.mem_ofPred_eq, exists_mem_cycle_iff_mem_cycle_self,
      mem_cycle_self_iff_exists_pos_iterate_eq] at hu ⊢
    rcases hu with ⟨β, hβ, hu_eq⟩
    exact ⟨β, hβ, by rw [map_iterate_neg, hu_eq]⟩

/-- Cycle subgroup $K(\mathbb{Z}_m^n)$ of tuples belonging to some Ducci cycle in
$\mathbb{Z}_m^n$. -/
abbrev cycleSubgroup (m n : ℕ) [NeZero m] : AddSubgroup (Fin n → ZMod m) :=
  cycleAddSubgroup (ZMod m) n

@[simp]
lemma mem_cycleAddSubgroup_iff [AddCommGroup R] [Finite R] (u : Fin n → R) :
    u ∈ cycleAddSubgroup R n ↔ ∃ w : Fin n → R, u ∈ cycle w :=
  Iff.rfl

lemma mem_cycleAddSubgroup_iff_mem_cycle_self [AddCommGroup R] [Finite R] (u : Fin n → R) :
    u ∈ cycleAddSubgroup R n ↔ u ∈ cycle u :=
  exists_mem_cycle_iff_mem_cycle_self u

lemma mem_cycleAddSubgroup_iff_len_eq_zero [AddCommGroup R] [Finite R] (u : Fin n → R) :
    u ∈ cycleAddSubgroup R n ↔ len u = 0 :=
  (mem_cycleAddSubgroup_iff_mem_cycle_self u).trans (mem_cycle_self_iff_len_eq_zero u)

lemma mem_cycleSubgroup_iff_mem_cycle_self [NeZero m] (u : Fin n → ZMod m) :
    u ∈ cycleSubgroup m n ↔ u ∈ cycle u :=
  mem_cycleAddSubgroup_iff_mem_cycle_self u

lemma mem_cycleSubgroup_iff_len_eq_zero [NeZero m] (u : Fin n → ZMod m) :
    u ∈ cycleSubgroup m n ↔ len u = 0 :=
  mem_cycleAddSubgroup_iff_len_eq_zero u

lemma shiftZPow_mem_cycleAddSubgroup [AddCommGroup R] [Finite R] {u : Fin n → R}
    (hu : u ∈ cycleAddSubgroup R n) (β : ℤ) :
    shiftZPow β u ∈ cycleAddSubgroup R n := by
  rw [mem_cycleAddSubgroup_iff_mem_cycle_self] at hu ⊢
  rw [cycle_shiftZPow]
  exact Set.mem_image_of_mem _ hu

/-- If $\mathbf{u} \in K(\mathbb{Z}_m^n)$, then $H^\beta(\mathbf{u}) \in K(\mathbb{Z}_m^n)$. -/
lemma shiftZPow_mem_cycleSubgroup [NeZero m] {u : Fin n → ZMod m}
    (hu : u ∈ cycleSubgroup m n) (β : ℤ) :
    shiftZPow β u ∈ cycleSubgroup m n :=
  shiftZPow_mem_cycleAddSubgroup hu β

/-- Basic tuple $(0, \dots, 0, 1) \in \mathbb{Z}_m^n$. -/
def basicTuple (m n : ℕ) : Fin n → ZMod m :=
  fun i ↦ if i.val + 1 = n then 1 else 0

lemma basicTuple_apply (m n : ℕ) (i : Fin n) :
    basicTuple m n i = if i.val + 1 = n then 1 else 0 :=
  rfl

@[simp]
lemma basicTuple_last [NeZero n] (m : ℕ) :
    basicTuple m n ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = 1 := by
  rw [basicTuple_apply]
  simp [Nat.sub_add_cancel (NeZero.pos n)]

@[simp]
lemma basicTuple_three (m : ℕ) : basicTuple m 3 = ![0, 0, 1] := by
  ext i
  fin_cases i <;> rfl

private lemma shiftZPow_neg_succ_basicTuple_apply (j i : Fin n) :
    shiftZPow (-((j.val + 1 : ℕ) : ℤ)) (basicTuple m n) i = if i = j then 1 else 0 := by
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  have hmod : -((j.val + 1 : ℕ) : ℤ) ≡ ((n - 1 - j.val : ℕ) : ℤ) [ZMOD n] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨1, by omega⟩
  rw [shiftZPow_eq_of_modEq hmod, shiftZPow_ofNat, shift_iterate_apply_mk, basicTuple_apply]
  have hiff : (i.val + (n - 1 - j.val)) % n + 1 = n ↔ i = j := by
    rcases le_or_gt i.val j.val with hle | hgt
    · rw [Nat.mod_eq_of_lt (by omega), Fin.ext_iff]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Fin.ext_iff]; omega
  simp only [hiff]

/-- Every tuple $\mathbf{u} = (x_1, \dots, x_n) \in \mathbb{Z}_m^n$ decomposes as
$\sum_{s=1}^n x_s H^{-s}(0, \dots, 0, 1)$. -/
lemma eq_sum_smul_shiftZPow_basicTuple (u : Fin n → ZMod m) :
    u = ∑ j : Fin n, u j • shiftZPow (-((j.val + 1 : ℕ) : ℤ)) (basicTuple m n) := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single i (fun j hj ↦ by
    rw [shiftZPow_neg_succ_basicTuple_apply]; simp [hj.symm]),
    shiftZPow_neg_succ_basicTuple_apply]
  simp

/-- Linearity of $D^r$ on $\mathbb{Z}_m^n$:
$D^r(\mathbf{u}) = \sum_{s=1}^n u_s H^{-s}(D^r(0, \dots, 0, 1))$. -/
lemma map_iterate_eq_sum_smul_basicTuple (r : ℕ) (u : Fin n → ZMod m) :
    (map^[r]) u =
      ∑ j : Fin n, u j • shiftZPow (-((j.val + 1 : ℕ) : ℤ)) ((map^[r]) (basicTuple m n)) := by
  conv_lhs => rw [eq_sum_smul_shiftZPow_basicTuple u]
  rw [map_iterate_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_iterate_smul, map_iterate_shiftZPow]

lemma map_iterate_eq_of_basicTuple_eq {r₁ r₂ : ℕ}
    (h : (map^[r₁]) (basicTuple m n) = (map^[r₂]) (basicTuple m n)) (u : Fin n → ZMod m) :
    (map^[r₁]) u = (map^[r₂]) u := by
  rw [map_iterate_eq_sum_smul_basicTuple r₁ u, map_iterate_eq_sum_smul_basicTuple r₂ u, h]

/-- Maximum Ducci period $P_m(n) = \mathrm{Per}(0, \dots, 0, 1)$ on $\mathbb{Z}_m^n$. -/
noncomputable def maxPer (m n : ℕ) [NeZero m] : ℕ :=
  per (basicTuple m n)

/-- Maximum Ducci length $L_m(n) = \mathrm{Len}(0, \dots, 0, 1)$ on $\mathbb{Z}_m^n$. -/
noncomputable def maxLen (m n : ℕ) [NeZero m] : ℕ :=
  len (basicTuple m n)

lemma maxPer_def (m n : ℕ) [NeZero m] : maxPer m n = per (basicTuple m n) := rfl
lemma maxLen_def (m n : ℕ) [NeZero m] : maxLen m n = len (basicTuple m n) := rfl
lemma maxPer_pos (m n : ℕ) [NeZero m] : 0 < maxPer m n := per_pos (basicTuple m n)

variable [NeZero m]

@[simp]
lemma map_iterate_maxLen_add_maxPer (u : Fin n → ZMod m) :
    (map^[maxLen m n + maxPer m n]) u = (map^[maxLen m n]) u :=
  map_iterate_eq_of_basicTuple_eq (map_iterate_len_add_per (basicTuple m n)) u

/-- Breuer's Lemma 1 (length bound): for every $\mathbf{u} \in \mathbb{Z}_m^n$,
$\mathrm{Len}(\mathbf{u}) \le L_m(n)$. -/
lemma len_le_maxLen (u : Fin n → ZMod m) : len u ≤ maxLen m n :=
  len_le_of_iterate_eq (maxPer_pos m n) (map_iterate_maxLen_add_maxPer u)

/-- Breuer's Lemma 1 (period divisibility): for every $\mathbf{u} \in \mathbb{Z}_m^n$,
$\mathrm{Per}(\mathbf{u}) \mid P_m(n)$. -/
lemma per_dvd_maxPer (u : Fin n → ZMod m) : per u ∣ maxPer m n :=
  per_dvd_of_iterate_eq (map_iterate_maxLen_add_maxPer u)

lemma mem_cycleSubgroup_iff_iterate_maxPer_eq (u : Fin n → ZMod m) :
    u ∈ cycleSubgroup m n ↔ (map^[maxPer m n]) u = u := by
  rw [mem_cycleSubgroup_iff_mem_cycle_self]
  refine ⟨fun hu ↦ ?_, fun h ↦ (mem_cycle_self_iff_exists_pos_iterate_eq u).mpr
    ⟨maxPer m n, maxPer_pos m n, h⟩⟩
  have h0 : len u = 0 := (mem_cycle_self_iff_len_eq_zero u).mp hu
  have h := (map_iterate_add_eq_iff_per_dvd (n := n) (R := ZMod m)
    (u := u) (α := 0) (d := maxPer m n) (by omega)).mpr (per_dvd_maxPer u)
  simpa using h

lemma map_iterate_maxLen_mem_cycleSubgroup (u : Fin n → ZMod m) :
    (map^[maxLen m n]) u ∈ cycleSubgroup m n := by
  rw [mem_cycleSubgroup_iff_iterate_maxPer_eq, ← Function.iterate_add_apply, add_comm]
  exact map_iterate_maxLen_add_maxPer u

end BasicTupleAndCycleSubgroup

section TransitionComponentsAndHClosed

variable {n : ℕ} {R : Type*}

/-- Connected component $S(\mathbf{u})$ of $\mathbf{u}$ in the Ducci transition graph. -/
def transitionComp [Add R] (u : Fin n → R) : Set (Fin n → R) :=
  {v | Relation.EqvGen (fun a b ↦ map a = b) u v}

lemma mem_transitionComp_def [Add R] (u v : Fin n → R) :
    v ∈ transitionComp u ↔ Relation.EqvGen (fun a b ↦ map a = b) u v :=
  Iff.rfl

@[simp]
lemma mem_transitionComp_self [Add R] (u : Fin n → R) : u ∈ transitionComp u :=
  Relation.EqvGen.refl u

lemma mem_transitionComp_iff_exists_iterate_eq [Add R] (u v : Fin n → R) :
    v ∈ transitionComp u ↔ ∃ a b : ℕ, (map^[a]) u = (map^[b]) v := by
  constructor
  · intro h
    induction h with
    | rel x y hxy => exact ⟨1, 0, by simpa using hxy⟩
    | refl x => exact ⟨0, 0, rfl⟩
    | symm x y _ ih =>
      rcases ih with ⟨a, b, hab⟩
      exact ⟨b, a, hab.symm⟩
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with ⟨a₁, b₁, h1⟩
      rcases ih2 with ⟨a₂, b₂, h2⟩
      refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
      calc
        (map^[a₁ + a₂]) x = (map^[a₂]) ((map^[a₁]) x) := by
          rw [add_comm, Function.iterate_add_apply]
        _ = (map^[a₂]) ((map^[b₁]) y) := by rw [h1]
        _ = (map^[b₁]) ((map^[a₂]) y) := by
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
        _ = (map^[b₁]) ((map^[b₂]) z) := by rw [h2]
        _ = (map^[b₁ + b₂]) z := by rw [← Function.iterate_add_apply]
  · rintro ⟨a, b, hab⟩
    have hpath : ∀ (k : ℕ) (w : Fin n → R),
        Relation.EqvGen (fun x y ↦ map x = y) w ((map^[k]) w) := by
      intro k w
      induction k with
      | zero => exact Relation.EqvGen.refl w
      | succ k ih =>
        exact Relation.EqvGen.trans _ _ _ ih
          (Relation.EqvGen.rel _ _ (Function.iterate_succ_apply' map k w).symm)
    refine Relation.EqvGen.trans _ ((map^[a]) u) _ (hpath a u) ?_
    rw [hab]
    exact Relation.EqvGen.symm _ _ (hpath b v)

/-- Two tuples lie in the same connected component $S(\mathbf{u})$ iff they share the same
Ducci cycle. -/
lemma mem_transitionComp_iff_cycle_eq [Add R] [Finite R] (u v : Fin n → R) :
    v ∈ transitionComp u ↔ cycle v = cycle u := by
  rw [mem_transitionComp_iff_exists_iterate_eq]
  constructor
  · rintro ⟨a, b, hab⟩
    rw [← cycle_map_iterate b v, ← cycle_map_iterate a u, hab]
  · intro hcyc
    have hv_mem : (map^[len v]) v ∈ cycle v :=
      (mem_cycle_iff_exists_ge_len v _).mpr ⟨len v, le_rfl, rfl⟩
    rw [hcyc, mem_cycle_iff_exists_ge_len] at hv_mem
    rcases hv_mem with ⟨a, _, ha⟩
    exact ⟨a, len v, ha.symm⟩

lemma transitionComp_eq_iff_mem [Add R] (u v : Fin n → R) :
    transitionComp v = transitionComp u ↔ v ∈ transitionComp u := by
  constructor
  · intro h
    rw [← h]
    exact mem_transitionComp_self v
  · intro h
    ext w
    rw [mem_transitionComp_def, mem_transitionComp_def]
    exact ⟨fun hvw ↦ Relation.EqvGen.trans _ _ _ h hvw,
      fun huw ↦ Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) huw⟩

lemma transitionComp_shiftZPow [Add R] (β : ℤ) (u : Fin n → R) :
    transitionComp (shiftZPow β u) = shiftZPow β '' transitionComp u := by
  ext w
  simp only [Set.mem_image, mem_transitionComp_iff_exists_iterate_eq]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨shiftZPow (-β) w, ⟨a, b, ?_⟩, shiftZPow_cancel_neg β w⟩
    have := congrArg (shiftZPow (-β)) hab
    rwa [← map_iterate_shiftZPow, shiftZPow_neg_cancel, ← map_iterate_shiftZPow] at this
  · rintro ⟨z, ⟨a, b, hab⟩, rfl⟩
    refine ⟨a, b, ?_⟩
    rw [map_iterate_shiftZPow, map_iterate_shiftZPow, hab]

/-- A Ducci sequence of $\mathbf{u}$ is $H$-closed if for every $\mathbf{v}$ in the Ducci cycle
of $\mathbf{u}$ and every $-n < \beta < n$, $H^\beta(\mathbf{v})$ also belongs to the Ducci cycle
of $\mathbf{u}$. -/
def IsHClosedSeq [Add R] (u : Fin n → R) : Prop :=
  ∀ v ∈ cycle u, ∀ β : ℤ, -(n : ℤ) < β → β < n → shiftZPow β v ∈ cycle u

lemma isHClosedSeq_def [Add R] (u : Fin n → R) :
    IsHClosedSeq u ↔
      ∀ v ∈ cycle u, ∀ β : ℤ, -(n : ℤ) < β → β < n → shiftZPow β v ∈ cycle u :=
  Iff.rfl

/-- $\mathbb{Z}_m^n$ is $H$-closed if every Ducci sequence in $\mathbb{Z}_m^n$ is $H$-closed. -/
def IsHClosed (m n : ℕ) : Prop :=
  ∀ u : Fin n → ZMod m, IsHClosedSeq u

lemma isHClosed_def (m n : ℕ) :
    IsHClosed m n ↔ ∀ u : Fin n → ZMod m, IsHClosedSeq u :=
  Iff.rfl

/-- A Ducci sequence of $\mathbf{u}$ is weakly $H$-closed if there exists $-n < \beta < n$,
$\beta \neq 0$, such that $S(\mathbf{u}) = S(H^\beta(\mathbf{u}))$. -/
def IsWeaklyHClosedSeq [Add R] (u : Fin n → R) : Prop :=
  ∃ β : ℤ, -(n : ℤ) < β ∧ β < n ∧ β ≠ 0 ∧
    transitionComp (shiftZPow β u) = transitionComp u

lemma isWeaklyHClosedSeq_def [Add R] (u : Fin n → R) :
    IsWeaklyHClosedSeq u ↔ ∃ β : ℤ, -(n : ℤ) < β ∧ β < n ∧ β ≠ 0 ∧
      transitionComp (shiftZPow β u) = transitionComp u :=
  Iff.rfl

/-- $\mathbb{Z}_m^n$ is weakly $H$-closed if every Ducci sequence in $\mathbb{Z}_m^n$ is weakly
$H$-closed. -/
def IsWeaklyHClosed (m n : ℕ) : Prop :=
  ∀ u : Fin n → ZMod m, IsWeaklyHClosedSeq u

lemma isWeaklyHClosed_def (m n : ℕ) :
    IsWeaklyHClosed m n ↔ ∀ u : Fin n → ZMod m, IsWeaklyHClosedSeq u :=
  Iff.rfl

lemma isHClosedSeq_iff_forall_shift_mem [Add R] (u : Fin n → R) :
    IsHClosedSeq u ↔ ∀ v ∈ cycle u, shift v ∈ cycle u := by
  constructor
  · intro h v hv
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · obtain rfl : n = 0 := by omega
      have : shift v = v := funext fun i ↦ Fin.elim0 i
      rwa [this]
    · have : shift v = v := by ext i; fin_cases i; rfl
      rwa [this]
    · simpa using h v hv 1 (by omega) (by omega)
  · intro h v hv β _ _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : shiftZPow β v = v := funext fun i ↦ Fin.elim0 i
      rwa [this]
    · rw [shiftZPow_eq_iterate_mod hn]
      induction (β % (n : ℤ)).toNat with
      | zero => simpa
      | succ r ih =>
        rw [Function.iterate_succ_apply']
        exact h _ ih

/-- A Ducci sequence of $\mathbf{u}$ is $H$-closed iff $S(H^\beta(\mathbf{u})) = S(\mathbf{u})$
for every $-n < \beta < n$. -/
lemma isHClosedSeq_iff_transitionComp_eq [Add R] [Finite R] (u : Fin n → R) :
    IsHClosedSeq u ↔
      ∀ β : ℤ, -(n : ℤ) < β → β < n → transitionComp (shiftZPow β u) = transitionComp u := by
  constructor
  · intro h β hlo hhi
    rw [transitionComp_eq_iff_mem, mem_transitionComp_iff_cycle_eq]
    have hmem0 : (map^[len u]) u ∈ cycle u :=
      (mem_cycle_iff_exists_ge_len u _).mpr ⟨len u, le_rfl, rfl⟩
    have hmem1 : shiftZPow β ((map^[len u]) u) ∈ cycle u := h _ hmem0 β hlo hhi
    rw [← map_iterate_shiftZPow] at hmem1
    have hcyc := cycle_eq_of_mem_cycle hmem1
    rwa [cycle_map_iterate] at hcyc
  · intro h v hv β hlo hhi
    have htc := h β hlo hhi
    rw [transitionComp_eq_iff_mem, mem_transitionComp_iff_cycle_eq] at htc
    rw [← htc, cycle_shiftZPow]
    exact Set.mem_image_of_mem _ hv

/-- Every $H$-closed sequence of length $n \ge 2$ is weakly $H$-closed. -/
lemma IsHClosedSeq.isWeaklyHClosedSeq [Add R] [Finite R] (hn : 2 ≤ n) {u : Fin n → R}
    (hu : IsHClosedSeq u) : IsWeaklyHClosedSeq u :=
  ⟨1, by omega, by omega, by decide,
    (isHClosedSeq_iff_transitionComp_eq u).mp hu 1 (by omega) (by omega)⟩

lemma IsHClosed.isWeaklyHClosed {m n : ℕ} [NeZero m] (hn : 2 ≤ n) (h : IsHClosed m n) :
    IsWeaklyHClosed m n :=
  fun u ↦ (h u).isWeaklyHClosedSeq hn

private lemma map_iterate_mul_eq_shiftZPow_mul [Add R] {α : ℕ} {β : ℤ} {c : Fin n → R}
    (hstep : ∀ v ∈ cycle c, (map^[α]) v = shiftZPow β v)
    (hcyc : ∀ k : ℕ, (map^[k * α]) c ∈ cycle c) :
    ∀ k : ℕ, (map^[k * α]) c = shiftZPow ((k : ℤ) * β) c := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_one_mul, add_comm (k * α) α, Function.iterate_add_apply, hstep _ (hcyc k), ih,
      ← shiftZPow_add, Nat.cast_add, Nat.cast_one, add_one_mul, add_comm]

/-- A Ducci sequence of $\mathbf{u}$ is $H$-closed iff there exists $\alpha > 0$ with
$D^\alpha(\mathbf{v}) = H(\mathbf{v})$ for every $\mathbf{v}$ in the cycle of $\mathbf{u}$. -/
lemma isHClosedSeq_iff_exists_iterate_eq_shift [Add R] [Finite R] (u : Fin n → R) :
    IsHClosedSeq u ↔ ∃ α > 0, ∀ v ∈ cycle u, (map^[α]) v = shift v := by
  constructor
  · intro hu
    have h0 : (map^[len u]) u ∈ cycle u :=
      (mem_cycle_iff_exists_ge_len u _).mpr ⟨len u, le_rfl, rfl⟩
    have h1 : shift ((map^[len u]) u) ∈ cycle u :=
      (isHClosedSeq_iff_forall_shift_mem u).mp hu _ h0
    rw [mem_cycle_iff_exists_ge_len] at h1
    rcases h1 with ⟨γ, hγ, heq⟩
    refine ⟨γ - len u + per u, by have := per_pos u; omega, ?_⟩
    intro v hv
    obtain ⟨k, _, rfl⟩ := (mem_cycle_iff_exists_lt_per u v).mp hv
    have hidx : (γ - len u + per u) + (len u + k) = (γ + k) + per u := by omega
    rw [← Function.iterate_add_apply, hidx, map_iterate_add_per_of_ge (by omega),
      add_comm γ k, Function.iterate_add_apply, ← heq, map_iterate_shift,
      ← Function.iterate_add_apply, add_comm k (len u)]
  · rintro ⟨α, _, hstep⟩
    rw [isHClosedSeq_iff_forall_shift_mem]
    intro v hv
    rw [← hstep v hv]
    obtain ⟨γ, hγ, rfl⟩ := (mem_cycle_iff_exists_ge_len u v).mp hv
    rw [← Function.iterate_add_apply]
    exact (mem_cycle_iff_exists_ge_len u _).mpr ⟨α + γ, by omega, rfl⟩

lemma IsHClosedSeq.exists_iterate_eq_shiftZPow [Add R] [Finite R] (hn : 2 ≤ n) {u : Fin n → R}
    (hu : IsHClosedSeq u) :
    ∃ α > 0, ∃ β : ℤ, -(n : ℤ) < β ∧ β < n ∧ β ≠ 0 ∧
      ∀ v ∈ cycle u, (map^[α]) v = shiftZPow β v := by
  obtain ⟨α, hα, hstep⟩ := (isHClosedSeq_iff_exists_iterate_eq_shift u).mp hu
  exact ⟨α, hα, 1, by omega, by omega, by decide, fun v hv ↦ by simpa using hstep v hv⟩

lemma isHClosedSeq_iff_exists_iterate_eq_shiftZPow_coprime [Add R] [Finite R] (hn : 2 ≤ n)
    (u : Fin n → R) :
    IsHClosedSeq u ↔ ∃ α > 0, ∃ β : ℤ, -(n : ℤ) < β ∧ β < n ∧ Nat.Coprime β.natAbs n ∧
      ∀ v ∈ cycle u, (map^[α]) v = shiftZPow β v := by
  constructor
  · intro hu
    obtain ⟨α, hα, hstep⟩ := (isHClosedSeq_iff_exists_iterate_eq_shift u).mp hu
    exact ⟨α, hα, 1, by omega, by omega, Nat.coprime_one_left n,
      fun v hv ↦ by simpa using hstep v hv⟩
  · rintro ⟨α, _, β, _, _, hcop, hstep⟩
    rw [isHClosedSeq_iff_forall_shift_mem]
    intro v hv
    have hmul : ∀ k : ℕ, (map^[k * α]) v = shiftZPow ((k : ℤ) * β) v := by
      apply map_iterate_mul_eq_shiftZPow_mul (c := v)
      · intro w hw
        rw [cycle_eq_of_mem_cycle hv] at hw
        exact hstep w hw
      · intro k
        rw [cycle_eq_of_mem_cycle hv]
        obtain ⟨γ, hγ, rfl⟩ := (mem_cycle_iff_exists_ge_len u v).mp hv
        rw [← Function.iterate_add_apply]
        exact (mem_cycle_iff_exists_ge_len u _).mpr ⟨k * α + γ, by omega, rfl⟩
    have hg : ((Nat.gcd β.natAbs n : ℕ) : ℤ) = (β : ℤ) * Nat.gcdA β.natAbs n *
        (if 0 ≤ β then 1 else -1) + (n : ℤ) * Nat.gcdB β.natAbs n := by
      have hbez := Nat.gcd_eq_gcd_ab β.natAbs n
      split_ifs with hβ
      · rw [Int.natAbs_of_nonneg hβ] at hbez
        linarith
      · have hneg : (β.natAbs : ℤ) = -β := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hβ)
        rw [hneg] at hbez
        linarith
    let a : ℤ := Nat.gcdA β.natAbs n * (if 0 ≤ β then 1 else -1)
    have ha : (1 : ℤ) = a * β + (Nat.gcdB β.natAbs n) * (n : ℤ) := by
      have h1 : (Nat.gcd β.natAbs n : ℤ) = 1 := by exact_mod_cast hcop
      dsimp [a]
      linarith
    have hn_pos : 0 < n := by omega
    let k : ℕ := (a % (n : ℤ)).toNat
    have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn_pos.ne'
    have hk : (k : ℤ) = a % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hn0)
    have hmod_kb : (k : ℤ) * β ≡ 1 [ZMOD n] := by
      rw [Int.modEq_iff_dvd]
      have hdiv : a - (k : ℤ) = (n : ℤ) * (a / (n : ℤ)) := by
        have hdm := Int.mul_ediv_add_emod a n
        linarith
      refine ⟨(a / (n : ℤ)) * β + Nat.gcdB β.natAbs n, ?_⟩
      calc
        1 - (k : ℤ) * β = (a * β + Nat.gcdB β.natAbs n * (n : ℤ)) - (k : ℤ) * β := by
          rw [← ha]
        _ = (a - (k : ℤ)) * β + Nat.gcdB β.natAbs n * (n : ℤ) := by
          rw [sub_mul, add_sub_right_comm]
        _ = (n : ℤ) * ((a / (n : ℤ)) * β + Nat.gcdB β.natAbs n) := by
          rw [hdiv, mul_assoc, mul_add, mul_comm (Nat.gcdB β.natAbs n) (n : ℤ)]
    have hshift : shift v = (map^[k * α]) v := by
      rw [hmul k, ← shiftZPow_one v]
      exact (shiftZPow_eq_of_modEq hmod_kb v).symm
    rw [hshift]
    obtain ⟨γ, hγ, rfl⟩ := (mem_cycle_iff_exists_ge_len u v).mp hv
    rw [← Function.iterate_add_apply]
    exact (mem_cycle_iff_exists_ge_len u _).mpr ⟨k * α + γ, by omega, rfl⟩

/-- A Ducci sequence of $\mathbf{u}$ is weakly $H$-closed iff there exist $\alpha > 0$ and
$-n < \beta < n$, $\beta \neq 0$, such that $D^\alpha(\mathbf{v}) = H^\beta(\mathbf{v})$ for
every $\mathbf{v}$ in the cycle of $\mathbf{u}$. -/
lemma isWeaklyHClosedSeq_iff_exists_iterate_eq_shiftZPow [Add R] [Finite R] (u : Fin n → R) :
    IsWeaklyHClosedSeq u ↔ ∃ α > 0, ∃ β : ℤ, -(n : ℤ) < β ∧ β < n ∧ β ≠ 0 ∧
      ∀ v ∈ cycle u, (map^[α]) v = shiftZPow β v := by
  constructor
  · rintro ⟨β, hlo, hhi, hne, htc⟩
    rw [transitionComp_eq_iff_mem, mem_transitionComp_iff_cycle_eq] at htc
    have hmem : shiftZPow β ((map^[len u]) u) ∈ cycle u := by
      rw [← htc, cycle_shiftZPow]
      exact Set.mem_image_of_mem _ ((mem_cycle_iff_exists_ge_len u _).mpr ⟨len u, le_rfl, rfl⟩)
    rw [mem_cycle_iff_exists_ge_len] at hmem
    rcases hmem with ⟨γ, hγ, heq⟩
    refine ⟨γ - len u + per u, by have := per_pos u; omega, β, hlo, hhi, hne, ?_⟩
    intro v hv
    obtain ⟨k, _, rfl⟩ := (mem_cycle_iff_exists_lt_per u v).mp hv
    have hidx : (γ - len u + per u) + (len u + k) = (γ + k) + per u := by omega
    rw [← Function.iterate_add_apply, hidx, map_iterate_add_per_of_ge (by omega),
      add_comm γ k, Function.iterate_add_apply, ← heq, map_iterate_shiftZPow,
      ← Function.iterate_add_apply, add_comm k (len u)]
  · rintro ⟨α, _, β, hlo, hhi, hne, hstep⟩
    refine ⟨β, hlo, hhi, hne, ?_⟩
    rw [transitionComp_eq_iff_mem, mem_transitionComp_iff_cycle_eq]
    have hmem0 : (map^[len u]) u ∈ cycle u :=
      (mem_cycle_iff_exists_ge_len u _).mpr ⟨len u, le_rfl, rfl⟩
    have hmem1 : (map^[α]) ((map^[len u]) u) ∈ cycle u := by
      rw [← Function.iterate_add_apply, add_comm]
      exact (mem_cycle_iff_exists_ge_len u _).mpr ⟨len u + α, Nat.le_add_right _ _, rfl⟩
    rw [hstep _ hmem0, ← map_iterate_shiftZPow] at hmem1
    have hcyc := cycle_eq_of_mem_cycle hmem1
    rwa [cycle_map_iterate] at hcyc

/-- Non-vacuity witness for `Papers.arxiv_2502_03345.IsHClosedSeq`: $(1, 2, 3) \in \mathbb{Z}_6^3$
satisfies
$D^2(1, 2, 3) = (2, 3, 1) = H(1, 2, 3)$ and belongs to its own cycle. -/
lemma exists_isHClosedSeq :
    ∃ u : Fin 3 → ZMod 6, u ≠ 0 ∧ IsHClosedSeq u := by
  refine ⟨![1, 2, 3], by decide, ?_⟩
  rw [isHClosedSeq_iff_exists_iterate_eq_shift]
  refine ⟨2, by decide, fun v hv ↦ ?_⟩
  have hcyc : (map^[6]) (![1, 2, 3] : Fin 3 → ZMod 6) = ![1, 2, 3] := by decide
  have h0 : len (![1, 2, 3] : Fin 3 → ZMod 6) = 0 :=
    (mem_cycle_self_iff_len_eq_zero _).mp
      ((mem_cycle_self_iff_exists_pos_iterate_eq _).mpr ⟨6, by decide, hcyc⟩)
  obtain ⟨k, _, rfl⟩ := (mem_cycle_iff_exists_lt_per _ v).mp hv
  rw [h0, zero_add]
  have h2 : (map^[2]) (![1, 2, 3] : Fin 3 → ZMod 6) = shift ![1, 2, 3] := by decide
  rw [← Function.iterate_add_apply, add_comm 2 k, Function.iterate_add_apply, h2,
    map_iterate_shift]

/-- Non-tautology witness: $(0, 1, 4) \in \mathbb{Z}_6^3$ is not $H$-closed. -/
lemma exists_not_isHClosedSeq : ∃ u : Fin 3 → ZMod 6, ¬ IsHClosedSeq u := by
  refine ⟨![0, 1, 4], ?_⟩
  rw [isHClosedSeq_iff_forall_shift_mem]
  intro h
  have hmem : (map^[1]) (![0, 1, 4] : Fin 3 → ZMod 6) ∈ cycle (![0, 1, 4] : Fin 3 → ZMod 6) :=
    (mem_cycle_iff_exists_ge_len _ _).mpr ⟨1, by rw [len_example_zmod6], rfl⟩
  have hsh := h _ hmem
  rw [mem_cycle_iff_exists_lt_per, len_example_zmod6, per_example_zmod6] at hsh
  rcases hsh with ⟨k, hk, heq⟩
  interval_cases k <;> exact absurd heq (by decide)

end TransitionComponentsAndHClosed

end Papers.arxiv_2502_03345
