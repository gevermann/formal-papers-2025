module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saintan Wu, Sen-Peng Eu, Kuo-Han Ku,
   Yu-Sheng Shih, "Combinatorial proofs of Petrie Pieri rule and Plethystic Pieri rule",
   arXiv:2509.16872, https://arxiv.org/abs/2509.16872v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2509_16872.CycleReversalWeight

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Combinatorial Detour on Cycle Petrie Matrices

Formalizes Sections 8.1.1 and 8.1.2 of Wu--Eu--Ku--Shih (`arXiv:2509.16872v2`;
`\label{prop:extendTotallyPetrie}` in Section 8.1 is formalized in `ExtendTotallyPetrie.lean`):
1. Nonnesting cycle permutations, `spiralPlus`, the 2-to-1 correspondence between
   `(m + 2) × (m + 1)` cycle Petrie matrices (`1 ≤ m`) and nonnesting `(m + 2)`-cycles,
   `spiralPlus = invCount`, `|spiralPlus π - spiralPlus π⁻¹| = [2 ∣ n]`, and the `n = 2`
   counterexample.
2. Polygonal lines `L(τ_σ)`, simplicity for `1 ≤ m`, the `n = 2` retracing counterexample,
   closed-curve parity for even `m + 2`, and endpoint monotonicity (`n = 2, 4` and odd `n = 3`).

## Main declarations

- `IsNonnestingPerm`, `IsNonnestingCyclePerm`, `spiralPlus`, `cyclePermOfOrientation`,
  `isNonnestingCyclePerm_cyclePermOfOrientation`,
  `existsUnique_cyclePetrie_of_isNonnestingCyclePerm`, `spiralPlus_cyclePermOfOrientation`,
  `exists_nonnesting_cycle_two_counterexample`, `abs_spiralPlus_sub_inv_eq`.
- `polygonalAscentDiff`, `polygonalVertex`, `polygonalPointReal`,
  `disjoint_openSegment_polygonalPointReal`, `mem_segment_polygonalPointReal_inter_iff`,
  `exists_polygonal_two_self_inter_counterexample`, `polygonalAscentDiff_last_eq_zero_of_even`,
  `polygonalVertex_last_eq_zero_of_even`, `IsPolygonalEndpointMonotone`,
  `PolygonalEndpointMonotoneForEven`, `polygonalEndpointMonotoneForEven_zero`,
  `polygonalEndpointMonotoneForEven_one`, `exists_odd_not_polygonalEndpointMonotone`.

## Source correspondence

Source: `Rev1-Petri.tex` (`arXiv:2509.16872v2`):
* `\label{Cor:cycleCaseCor}` (§8.1.1): `IsNonnestingPerm`, `IsNonnestingCyclePerm`, `spiralPlus`,
  `cyclePermOfOrientation`, `spiralPlus_cyclePermOfOrientation`, `abs_spiralPlus_sub_inv_eq`,
  `existsUnique_cyclePetrie_of_isNonnestingCyclePerm`,
  `exists_nonnesting_cycle_two_counterexample`.
* §8.1.2 (Polygonal line, Lemma `L2256`, Conjecture `L2365`): `polygonalAscentDiff`,
  `polygonalVertex`, `polygonalPointReal`, `disjoint_openSegment_polygonalPointReal`,
  `mem_segment_polygonalPointReal_inter_iff`, `exists_polygonal_two_self_inter_counterexample`,
  `polygonalVertex_last_eq_zero_of_even`, `IsPolygonalEndpointMonotone`,
  `PolygonalEndpointMonotoneForEven`, `polygonalEndpointMonotoneForEven_zero`,
  `polygonalEndpointMonotoneForEven_one`, `exists_odd_not_polygonalEndpointMonotone`.

## Formalization notes

* `\label{Cor:cycleCaseCor}` (§8.1.1) and the polygonal simplicity lemma (§8.1.2, `L2256`) require
  `n ≥ 3` (`1 ≤ m` with `n = m + 2`); both fail at `n = 2`, as witnessed by
  `exists_nonnesting_cycle_two_counterexample` and
  `exists_polygonal_two_self_inter_counterexample`.
-/

public section

namespace Papers.arxiv_2509_16872

open Finset

section NonnestingCyclePerm
/-! ### §8.1.1 Nonnesting Cycle Permutations and `spiralPlus` -/

/-- A permutation `π` of `Fin n` is **nonnesting** if no two distinct indices `i ≠ j` have strictly
nested intervals `[min i (π i), max i (π i)]` and `[min j (π j), max j (π j)]`. -/
def IsNonnestingPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i ≠ j → ¬ (min i (π i) < min j (π j) ∧ max j (π j) < max i (π i))

/-- Unfolding characterization of `IsNonnestingPerm`. -/
theorem isNonnestingPerm_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsNonnestingPerm π ↔
      ∀ i j : Fin n, i ≠ j → ¬ (min i (π i) < min j (π j) ∧ max j (π j) < max i (π i)) :=
  Iff.rfl

/-- Decidability instance for `IsNonnestingPerm`. -/
scoped instance instDecidableIsNonnestingPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Decidable (IsNonnestingPerm π) :=
  decidable_of_iff _ (isNonnestingPerm_iff π).symm

/-- `IsNonnestingPerm` is invariant under inversion. -/
theorem IsNonnestingPerm.inv {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsNonnestingPerm π) :
    IsNonnestingPerm π⁻¹ := by
  intro i j hij ⟨hmin, hmax⟩
  refine hπ (π⁻¹ i) (π⁻¹ j) (π⁻¹.injective.ne hij) ⟨?_, ?_⟩
  · rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      min_comm _ i, min_comm _ j]; exact hmin
  · rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      max_comm _ i, max_comm _ j]; exact hmax

/-- A permutation `π : Equiv.Perm (Fin n)` is a **nonnesting full cycle** if it is a single cycle
with full support `Finset.univ` and satisfies `IsNonnestingPerm`. -/
def IsNonnestingCyclePerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  π.IsCycle ∧ π.support = Finset.univ ∧ IsNonnestingPerm π

/-- Unfolding characterization of `IsNonnestingCyclePerm`. -/
theorem isNonnestingCyclePerm_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsNonnestingCyclePerm π ↔ π.IsCycle ∧ π.support = Finset.univ ∧ IsNonnestingPerm π :=
  Iff.rfl

/-- `IsNonnestingCyclePerm` is invariant under inversion. -/
theorem IsNonnestingCyclePerm.inv {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsNonnestingCyclePerm π) : IsNonnestingCyclePerm π⁻¹ :=
  ⟨hπ.1.inv, by rw [Equiv.Perm.support_inv, hπ.2.1], hπ.2.2.inv⟩

/-- The `spiral⁺` statistic of `π : Equiv.Perm (Fin n)`: pairs `(i, j)` with `i ≤ π j < π i ≤ j`. -/
def spiralPlus {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  #((univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 ≤ π p.2 ∧ π p.2 < π p.1 ∧ π p.1 ≤ p.2)

/-- Definitional formula for `spiralPlus`. -/
theorem spiralPlus_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    spiralPlus π =
      #((univ : Finset (Fin n × Fin n)).filter fun p ↦
        p.1 ≤ π p.2 ∧ π p.2 < π p.1 ∧ π p.1 ≤ p.2) :=
  (rfl)

/-- Avoid-last cycle-edge-set projection for `IsCyclePetrieMatrix`. -/
theorem IsCyclePetrieMatrix.isCycleEdgeSet {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin n) ℤ}
    (hA : IsCyclePetrieMatrix A) :
    IsCycleEdgeSet (petrieMatrixEndpoints (appendZeroCol A)) Finset.univ :=
  ((isCyclePetrieMatrix_iff A).mp hA).2

/-- The full `(m + 2)`-cycle permutation `π_σ` induced by a good orientation `σ` of an
`(m + 2) × (m + 1)` cycle Petrie matrix `A`, mapping the head of each oriented row to its tail. -/
noncomputable def cyclePermOfOrientation {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A)
    (σ : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A))) :
    Equiv.Perm (Fin (m + 2)) :=
  σ.perm * (GoodOrientation.reverseCycle hA.isCycleEdgeSet σ).perm⁻¹

/-- Definitional formula for `cyclePermOfOrientation`. -/
theorem cyclePermOfOrientation_def {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A)
    (σ : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A))) :
    cyclePermOfOrientation hA σ =
      σ.perm * (GoodOrientation.reverseCycle hA.isCycleEdgeSet σ).perm⁻¹ :=
  (rfl)

/-- Reversing the cycle orientation inverts `cyclePermOfOrientation`. -/
@[simp] theorem cyclePermOfOrientation_reverseCycle {m : ℕ}
    {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ} (hA : IsCyclePetrieMatrix A)
    (σ : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A))) :
    cyclePermOfOrientation hA (GoodOrientation.reverseCycle hA.isCycleEdgeSet σ) =
      (cyclePermOfOrientation hA σ)⁻¹ := by
  rw [cyclePermOfOrientation_def, GoodOrientation.reverseCycle_reverseCycle,
    cyclePermOfOrientation_def, mul_inv_rev, inv_inv]

private theorem perm_apply_eq_orientTail {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ)
    (σ : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A))) (r : Fin (m + 2)) :
    σ.perm r = orientTail (petrieMatrixEndpoints A r) (σ.1 r) := by
  apply Fin.castSucc_injective
  rw [σ.castSucc_perm_apply, petrieMatrixEndpoints_appendZeroCol]
  cases σ.1 r <;> simp

private theorem reverseCycle_perm_apply_eq_orientHead {m : ℕ}
    {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ} (hA : IsCyclePetrieMatrix A)
    (σ : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A))) (r : Fin (m + 2)) :
    (GoodOrientation.reverseCycle hA.isCycleEdgeSet σ).perm r =
      orientHead (petrieMatrixEndpoints A r) (σ.1 r) := by
  rw [perm_apply_eq_orientTail, GoodOrientation.reverseCycle_apply, ite_eq_left (mem_univ r)]
  cases σ.1 r <;> simp

/-- `cyclePermOfOrientation hA σ` sends the head of row `r` under `σ` to its tail `σ.perm r`. -/
@[simp] theorem cyclePermOfOrientation_orientHead {m : ℕ}
    {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ} (hA : IsCyclePetrieMatrix A)
    (σ : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A))) (r : Fin (m + 2)) :
    cyclePermOfOrientation hA σ (orientHead (petrieMatrixEndpoints A r) (σ.1 r)) =
      orientTail (petrieMatrixEndpoints A r) (σ.1 r) := by
  rw [cyclePermOfOrientation_def, ← reverseCycle_perm_apply_eq_orientHead hA σ r,
    Equiv.Perm.mul_apply, perm_apply_eq_orientTail]; simp

/-- Equivalently, `(cyclePermOfOrientation hA σ)⁻¹ (σ.perm r)` is the head of row `r`. -/
theorem inv_cyclePermOfOrientation_perm {m : ℕ}
    {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ} (hA : IsCyclePetrieMatrix A)
    (σ : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A))) (r : Fin (m + 2)) :
    (cyclePermOfOrientation hA σ)⁻¹ (σ.perm r) =
      orientHead (petrieMatrixEndpoints A r) (σ.1 r) := by
  rw [perm_apply_eq_orientTail, Equiv.Perm.inv_eq_iff_eq, cyclePermOfOrientation_orientHead]

private theorem min_max_orient_eq {α : Type*} [LinearOrder α] {p : α × α} (h : p.1 ≤ p.2)
    (b : Bool) :
    min (orientHead p b) (orientTail p b) = p.1 ∧
    max (orientHead p b) (orientTail p b) = p.2 := by
  cases b <;> simp [min_eq_left h, min_eq_right h, max_eq_left h, max_eq_right h]

private theorem cycle_decomp_of_isCyclePetrieMatrix {m : ℕ}
    {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ} (hA : IsCyclePetrieMatrix A) :
    ∃ (es vs' : Fin (m + 2) → Fin (m + 2)),
      Function.Bijective es ∧ Function.Bijective vs' ∧
      ∀ s : Fin (m + 2),
        let nxt : Fin (m + 2) := ⟨(s.1 + 1) % (m + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩
        (vs' s = (petrieMatrixEndpoints A (es s)).1 ∧
          vs' nxt = (petrieMatrixEndpoints A (es s)).2) ∨
        (vs' s = (petrieMatrixEndpoints A (es s)).2 ∧
          vs' nxt = (petrieMatrixEndpoints A (es s)).1) := by
  obtain ⟨k, _, es, vs, hes, hvs, hlast, hcov, hlink⟩ :=
    (isCycleEdgeSet_iff _ _).mp hA.isCycleEdgeSet
  have hkeq : k = m + 2 := by
    have h1 := Fintype.card_le_of_injective es hes
    have h2 := Fintype.card_le_of_surjective es fun x ↦ (hcov x).mp (mem_univ x)
    simp only [Fintype.card_fin] at h1 h2; omega
  subst hkeq
  let vs' : Fin (m + 2) → Fin (m + 2) := fun s ↦
    ⟨(vs s).1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (vs s).2) fun h ↦ hlast s (Fin.ext h)⟩
  have hcast : ∀ s, (vs' s).castSucc = vs s := fun _ ↦ Fin.ext rfl
  refine ⟨es, vs', (Finite.injective_iff_bijective).mp hes,
    (Finite.injective_iff_bijective).mp (fun _ _ h ↦ hvs (by rw [← hcast, ← hcast, h])), fun s ↦ ?_⟩
  have hl := (isLink_petrieGraphOfEndpoints_iff _ (es s) (vs s) _).mp (hlink s)
  rw [petrieMatrixEndpoints_appendZeroCol] at hl; simpa only [← hcast, Fin.castSucc_inj] using hl

/-- Every good orientation of a cycle Petrie matrix induces a nonnesting full `(m + 2)`-cycle. -/
theorem isNonnestingCyclePerm_cyclePermOfOrientation {m : ℕ}
    {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ} (hA : IsCyclePetrieMatrix A)
    (σ : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A))) :
    IsNonnestingCyclePerm (cyclePermOfOrientation hA σ) := by
  obtain ⟨es, vs', hes, hvs', hlink⟩ := cycle_decomp_of_isCyclePetrieMatrix hA
  let nxt (s : Fin (m + 2)) : Fin (m + 2) := ⟨(s.1 + 1) % (m + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hne_nxt : ∀ s, s ≠ nxt s := fun s h ↦ by
    have hv := congrArg Fin.val h; dsimp [nxt] at hv
    rcases Nat.lt_or_eq_of_le (show s.1 + 1 ≤ m + 2 from s.2) with h1 | h1 <;>
      [rw [Nat.mod_eq_of_lt h1] at hv; rw [h1, Nat.mod_self] at hv] <;> omega
  have hiter_val : ∀ d (s : Fin (m + 2)), (nxt^[d] s).1 = (s.1 + d) % (m + 2) := fun d s ↦ by
    induction d with
    | zero => simp [Nat.mod_eq_of_lt s.2]
    | succ d ih =>
      rw [Function.iterate_succ_apply', show (nxt _).1 = ((nxt^[d] s).1 + 1) % (m + 2) from rfl,
        ih, Nat.mod_add_mod, Nat.add_assoc]
  have hmem_ends : ∀ s,
      (σ.perm (es s) = vs' s ∧
        orientHead (petrieMatrixEndpoints A (es s)) (σ.1 (es s)) = vs' (nxt s)) ∨
      (σ.perm (es s) = vs' (nxt s) ∧
        orientHead (petrieMatrixEndpoints A (es s)) (σ.1 (es s)) = vs' s) := fun s ↦ by
    rw [perm_apply_eq_orientTail]
    rcases hlink s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [change vs' s = _ at h1; change vs' s = _ at h1] <;>
      change vs' (nxt s) = _ at h2 <;> cases σ.1 (es s) <;>
      simp [orientTail_false, orientTail_true, orientHead_false, orientHead_true, ← h1, ← h2]
  have hdich : (∀ s, σ.perm (es s) = vs' s ∧
        orientHead (petrieMatrixEndpoints A (es s)) (σ.1 (es s)) = vs' (nxt s)) ∨
      (∀ s, σ.perm (es s) = vs' (nxt s) ∧
        orientHead (petrieMatrixEndpoints A (es s)) (σ.1 (es s)) = vs' s) := by
    by_cases hex : ∃ s₀, σ.perm (es s₀) = vs' (nxt s₀) ∧
        orientHead (petrieMatrixEndpoints A (es s₀)) (σ.1 (es s₀)) = vs' s₀
    · obtain ⟨s₀, hs₀⟩ := hex; right
      have hstep : ∀ d, σ.perm (es (nxt^[d] s₀)) = vs' (nxt (nxt^[d] s₀)) ∧
          orientHead (petrieMatrixEndpoints A (es (nxt^[d] s₀))) (σ.1 (es (nxt^[d] s₀))) =
            vs' (nxt^[d] s₀) := fun d ↦ by
        induction d with
        | zero => exact hs₀
        | succ d ih =>
          rw [Function.iterate_succ_apply']
          exact (hmem_ends _).resolve_left fun h1 ↦
            absurd (hes.1 (σ.perm.injective (ih.1.trans h1.1.symm))) (hne_nxt _)
      intro s
      have heq : nxt^[m + 2 - s₀.1 + s.1] s₀ = s := Fin.ext (by
        rw [hiter_val, show s₀.1 + (m + 2 - s₀.1 + s.1) = (m + 2) + s.1 by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt s.2])
      simpa [heq] using hstep (m + 2 - s₀.1 + s.1)
    · push Not at hex; exact Or.inl fun s ↦ (hmem_ends s).resolve_right fun h2 ↦ hex s h2.1 h2.2
  let l := List.ofFn vs'; have hl_nodup : l.Nodup := List.nodup_ofFn.mpr hvs'.1
  have hl_len : l.length = m + 2 := List.length_ofFn; let c := l.formPerm
  have hc_cyc : c.IsCycle := List.isCycle_formPerm hl_nodup (by rw [hl_len]; omega)
  have hc_supp : c.support = Finset.univ := by
    rw [List.support_formPerm_of_nodup l hl_nodup fun x hx ↦ by
      have := congrArg List.length hx; simp only [List.length_singleton, hl_len] at this; omega]
    ext v; simp only [List.mem_toFinset, mem_univ, iff_true, l, List.mem_ofFn]; exact hvs'.2 v
  have hc_apply : ∀ s, c (vs' s) = vs' (nxt s) := fun s ↦ by
    have h := List.formPerm_apply_getElem l hl_nodup s.1 (by rw [hl_len]; exact s.2)
    have hlhs : l[s.1]'(by rw [hl_len]; exact s.2) = vs' s :=
      List.getElem_ofFn (by rw [hl_len]; exact s.2)
    have hrhs : l[(s.1 + 1) % l.length]'(Nat.mod_lt _ (by rw [hl_len]; omega)) = vs' (nxt s) := by
      rw [List.getElem_ofFn]; exact congrArg vs' (Fin.ext (by dsimp [nxt]; rw [hl_len]))
    rwa [hlhs, hrhs] at h
  have hπ_eq : cyclePermOfOrientation hA σ = c⁻¹ ∨ cyclePermOfOrientation hA σ = c := by
    rcases hdich with h1 | h2
    · left; refine Equiv.Perm.ext fun v ↦ ?_; obtain ⟨s, rfl⟩ := hvs'.2 v
      obtain ⟨s₀, hs₀⟩ : ∃ s₀, nxt s₀ = s :=
        ⟨⟨(s.1 + (m + 1)) % (m + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩, Fin.ext (by
          dsimp [nxt]; rw [Nat.mod_add_mod, show s.1 + (m + 1) + 1 = s.1 + (m + 2) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt s.2])⟩
      have heq1 := cyclePermOfOrientation_orientHead hA σ (es s₀)
      rw [(h1 s₀).2, hs₀, ← perm_apply_eq_orientTail, (h1 s₀).1] at heq1
      rw [heq1, ← hs₀]; exact (Equiv.Perm.inv_eq_iff_eq.mpr (hc_apply s₀).symm).symm
    · right; refine Equiv.Perm.ext fun v ↦ ?_; obtain ⟨s, rfl⟩ := hvs'.2 v
      have heq2 := cyclePermOfOrientation_orientHead hA σ (es s)
      rw [(h2 s).2, ← perm_apply_eq_orientTail, (h2 s).1] at heq2; rw [heq2, hc_apply]
  have hnn : IsNonnestingPerm (cyclePermOfOrientation hA σ) := by
    intro u v _ ⟨hmin, hmax⟩
    let σ' := GoodOrientation.reverseCycle hA.isCycleEdgeSet σ
    have hpt : ∀ r, min (σ'.perm r) (cyclePermOfOrientation hA σ (σ'.perm r)) =
          (petrieMatrixEndpoints A r).1 ∧
        max (σ'.perm r) (cyclePermOfOrientation hA σ (σ'.perm r)) =
          (petrieMatrixEndpoints A r).2 := fun r ↦ by
      rw [reverseCycle_perm_apply_eq_orientHead hA σ r, cyclePermOfOrientation_orientHead]
      exact min_max_orient_eq (petrieMatrixEndpoints_fst_le_snd A r) (σ.1 r)
    have hr1 := hpt (σ'.perm.symm u); have hr2 := hpt (σ'.perm.symm v)
    simp only [Equiv.apply_symm_apply] at hr1 hr2; rw [hr1.1, hr2.1] at hmin
    rw [hr1.2, hr2.2] at hmax; rcases le_total (σ'.perm.symm u) (σ'.perm.symm v) with hr | hr
    · exact not_le_of_gt hmax (hA.rowEnd_mono (Nat.succ_pos m) hr)
    · exact not_le_of_gt hmin (hA.rowStart_mono (Nat.succ_pos m) hr)
  rcases hπ_eq with h | h <;> rw [h] at hnn ⊢
  · exact ⟨hc_cyc.inv, by rw [Equiv.Perm.support_inv, hc_supp], hnn⟩
  · exact ⟨hc_cyc, hc_supp, hnn⟩

private theorem apply_ne_self_of_full_cycle {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hsupp : π.support = Finset.univ) (u : Fin n) : π u ≠ u :=
  Equiv.Perm.mem_support.mp (hsupp ▸ mem_univ u)

private theorem apply_apply_ne_self_of_one_le {m : ℕ} (hm : 1 ≤ m)
    {π : Equiv.Perm (Fin (m + 2))} (hcyc : π.IsCycle) (hsupp : π.support = Finset.univ)
    (u : Fin (m + 2)) : π (π u) ≠ u := by
  intro h2; let S : Finset (Fin (m + 2)) := {u, π u}
  have hS_lt : S.card < (Finset.univ : Finset (Fin (m + 2))).card :=
    (card_insert_le u {π u}).trans_lt (by rw [card_singleton, card_univ, Fintype.card_fin]; omega)
  obtain ⟨w, _, hwS⟩ := exists_mem_notMem_of_card_lt_card hS_lt
  obtain ⟨z, rfl⟩ := hcyc.sameCycle (apply_ne_self_of_full_cycle hsupp u)
    (apply_ne_self_of_full_cycle hsupp w)
  have hinv_u : π⁻¹ u = π u := Equiv.Perm.inv_eq_iff_eq.mpr h2.symm
  have hpow : ∀ k : ℕ, (π ^ k) u ∈ S ∧ (π⁻¹ ^ k) u ∈ S := fun k ↦ by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]; refine ⟨?_, ?_⟩
      · rcases mem_insert.mp ih.1 with h | h <;> [rw [h]; rw [mem_singleton.mp h, h2]] <;> simp [S]
      · rcases mem_insert.mp ih.2 with h | h
        · rw [h, hinv_u]; simp [S]
        · rw [mem_singleton.mp h, Equiv.Perm.inv_def, Equiv.symm_apply_apply]; simp [S]
  cases z with
  | ofNat k => exact hwS (hpow k).1
  | negSucc k => rw [zpow_negSucc, ← inv_pow] at hwS; exact hwS (hpow (k + 1)).2

private theorem eq_of_min_max_eq_of_one_le {m : ℕ} (hm : 1 ≤ m)
    {π : Equiv.Perm (Fin (m + 2))} (hcyc : π.IsCycle) (hsupp : π.support = Finset.univ)
    {u v : Fin (m + 2)}
    (hmin : min u (π u) = min v (π v)) (hmax : max u (π u) = max v (π v)) : u = v := by
  by_cases h1 : u ≤ π u <;> by_cases h2 : v ≤ π v
  · rwa [min_eq_left h1, min_eq_left h2] at hmin
  · exact absurd ((by rwa [min_eq_left h1, min_eq_right (le_of_not_ge h2)] at hmin : u = π v) ▸
      (by rwa [max_eq_right h1, max_eq_left (le_of_not_ge h2)] at hmax : π u = v))
      (apply_apply_ne_self_of_one_le hm hcyc hsupp v)
  · exact absurd ((by rwa [max_eq_left (le_of_not_ge h1), max_eq_right h2] at hmax : u = π v) ▸
      (by rwa [min_eq_right (le_of_not_ge h1), min_eq_left h2] at hmin : π u = v))
      (apply_apply_ne_self_of_one_le hm hcyc hsupp v)
  · rwa [max_eq_left (le_of_not_ge h1), max_eq_left (le_of_not_ge h2)] at hmax

private theorem cycle_pow_bijective {m : ℕ} {π : Equiv.Perm (Fin (m + 2))}
    (hcyc : π.IsCycle) (hsupp : π.support = Finset.univ) :
    orderOf π = m + 2 ∧ π ^ (m + 2) = 1 ∧
      Function.Bijective (fun k : Fin (m + 2) ↦ (π ^ k.1) 0) := by
  have hord : orderOf π = m + 2 := by rw [hcyc.orderOf, hsupp, card_univ, Fintype.card_fin]
  refine ⟨hord, (congrArg (π ^ ·) hord.symm).trans (pow_orderOf_eq_one π),
    (Finite.injective_iff_bijective).mp fun i j hij ↦ ?_⟩
  by_contra hne; wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm (Ne.symm hne)
      (Nat.lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hne (Fin.ext h.symm))
  have hd0 : (π ^ (j.1 - i.1)) 0 = 0 := (π ^ i.1).injective <| by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact hij.symm
  have hd1 : π ^ (j.1 - i.1) = 1 := Equiv.Perm.ext fun x ↦ by
    obtain ⟨z, rfl⟩ := hcyc.sameCycle (apply_ne_self_of_full_cycle hsupp 0)
      (apply_ne_self_of_full_cycle hsupp x)
    have hc : (π ^ ((j.1 - i.1 : ℕ) : ℤ) * π ^ z) 0 = (π ^ z) 0 := by
      rw [← zpow_add, add_comm ((j.1 - i.1 : ℕ) : ℤ) z, zpow_add, Equiv.Perm.mul_apply,
        zpow_natCast, hd0]
    simpa [Equiv.Perm.mul_apply] using hc
  have := Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hd1); omega

/-- For `1 ≤ m` (`n = m + 2 ≥ 3`), the two orientations of a cycle Petrie matrix induce distinct
cycle permutations (`π ≠ π⁻¹`). -/
theorem cyclePermOfOrientation_ne_inv_of_one_le {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ} (hA : IsCyclePetrieMatrix A)
    (σ : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A))) :
    cyclePermOfOrientation hA σ ≠ (cyclePermOfOrientation hA σ)⁻¹ := by
  intro heq; have hcyc := isNonnestingCyclePerm_cyclePermOfOrientation hA σ
  let π := cyclePermOfOrientation hA σ
  exact apply_apply_ne_self_of_one_le hm hcyc.1 hcyc.2.1 0 <|
    (congrArg (fun f : Equiv.Perm (Fin (m + 2)) ↦ f (π 0)) heq).trans
      (by rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply])

/-- For `1 ≤ m` (`n = m + 2 ≥ 3`), the row endpoint map `petrieMatrixEndpoints A` of a cycle
Petrie matrix `A` is injective (no two rows have the same `[start, end]` interval). -/
theorem petrieMatrixEndpoints_injective_of_one_le {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ} (hA : IsCyclePetrieMatrix A) :
    Function.Injective (petrieMatrixEndpoints A) := by
  intro r₁ r₂ heq; let σ := cycleCaseFirst hA; let π := cyclePermOfOrientation hA σ
  have hcyc := isNonnestingCyclePerm_cyclePermOfOrientation hA σ
  have hp : ∀ r, min (orientHead (petrieMatrixEndpoints A r) (σ.1 r))
        (π (orientHead (petrieMatrixEndpoints A r) (σ.1 r))) = (petrieMatrixEndpoints A r).1 ∧
      max (orientHead (petrieMatrixEndpoints A r) (σ.1 r))
        (π (orientHead (petrieMatrixEndpoints A r) (σ.1 r))) = (petrieMatrixEndpoints A r).2 :=
    fun r ↦ by rw [cyclePermOfOrientation_orientHead]
               exact min_max_orient_eq (petrieMatrixEndpoints_fst_le_snd A r) (σ.1 r)
  have hu := eq_of_min_max_eq_of_one_le hm hcyc.1 hcyc.2.1
    ((hp r₁).1.trans (congrArg Prod.fst heq) |>.trans (hp r₂).1.symm)
    ((hp r₁).2.trans (congrArg Prod.snd heq) |>.trans (hp r₂).2.symm)
  rw [← reverseCycle_perm_apply_eq_orientHead hA σ r₁,
    ← reverseCycle_perm_apply_eq_orientHead hA σ r₂] at hu
  exact (GoodOrientation.reverseCycle hA.isCycleEdgeSet σ).perm.injective hu

/-- Every cycle Petrie matrix has exactly two good orientations (one for each traversal of the
cycle). -/
theorem card_goodOrientation_appendZeroCol {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) :
    Fintype.card (GoodOrientation (petrieMatrixEndpoints (appendZeroCol A))) = 2 := by
  have hc := cycleCase_goodOrientations hA
  have hne : cycleCaseFirst hA ≠ cycleCaseSecond hA := fun h ↦ by
    have ht := congrArg (fun τ : GoodOrientation _ ↦ τ.1 0) h
    rw [hc.1, hc.2.1] at ht; exact Bool.false_ne_true ht
  have huniv : (univ : Finset (GoodOrientation (petrieMatrixEndpoints (appendZeroCol A)))) =
      {cycleCaseFirst hA, cycleCaseSecond hA} := by
    ext ρ; simp only [mem_univ, mem_insert, mem_singleton, true_iff]; exact hc.2.2 ρ
  rw [← card_univ, huniv, card_pair hne]

/-- **2-to-1 Correspondence (§8.1.1)**: for `1 ≤ m` (`n = m + 2 ≥ 3`), every nonnesting full
`(m + 2)`-cycle `π` arises as `cyclePermOfOrientation hA σ` for a unique cycle Petrie matrix `A`
and a unique good orientation `σ` of `appendZeroCol A`. -/
theorem existsUnique_cyclePetrie_of_isNonnestingCyclePerm {m : ℕ} (hm : 1 ≤ m)
    {π : Equiv.Perm (Fin (m + 2))} (hπ : IsNonnestingCyclePerm π) :
    ∃! p : Σ A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ,
        GoodOrientation (petrieMatrixEndpoints (appendZeroCol A)),
      ∃ hA : IsCyclePetrieMatrix p.1, cyclePermOfOrientation hA p.2 = π := by
  let ep (u : Fin (m + 2)) : Fin (m + 2) × Fin (m + 2) := (min u (π u), max u (π u))
  have hep_lt : ∀ u, (ep u).1 < (ep u).2 := fun u ↦ by
    rcases lt_or_gt_of_ne (apply_ne_self_of_full_cycle hπ.2.1 u) with h | h <;>
      simp [ep, h, h.le]
  have hep_inj : Function.Injective ep := fun u v heq ↦
    eq_of_min_max_eq_of_one_le hm hπ.1 hπ.2.1 (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  let key (u : Fin (m + 2)) : ℕ := (ep u).1.1 * (m + 2) + (ep u).2.1
  have hkey_le_iff : ∀ u v, key u ≤ key v ↔ (ep u).1 ≤ (ep v).1 ∧ (ep u).2 ≤ (ep v).2 :=
    fun u v ↦ ⟨fun hk ↦ by
      by_cases huv : u = v; · subst huv; exact ⟨le_rfl, le_rfl⟩
      · have hnn1 := hπ.2.2 u v huv; have h1 := (ep u).2.isLt; have h2 := (ep v).2.isLt
        dsimp [key] at hk; change ¬ ((ep u).1 < (ep v).1 ∧ (ep v).2 < (ep u).2) at hnn1
        have ha_le : (ep u).1.1 ≤ (ep v).1.1 := by
          by_contra hgt; rw [not_le] at hgt
          have hmul := Nat.mul_le_mul_right (m + 2) (Nat.succ_le_of_lt hgt)
          rw [Nat.succ_mul] at hmul; omega
        simp only [Fin.lt_def, Fin.le_def, not_and, not_lt] at hnn1 ⊢
        rcases ha_le.eq_or_lt with heq | hlt <;>
          [exact ⟨ha_le, by rw [heq] at hk; omega⟩; exact ⟨ha_le, hnn1 hlt⟩],
      fun ⟨h1, h2⟩ ↦ Nat.add_le_add (Nat.mul_le_mul_right _ h1) h2⟩
  have hkey_inj : Function.Injective key := fun u v hk ↦
    let h1 := (hkey_le_iff u v).mp hk.le; let h2 := (hkey_le_iff v u).mp hk.symm.le
    hep_inj (Prod.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2 h2.2))
  let φ : Equiv.Perm (Fin (m + 2)) := Tuple.sort key; have hφ_mono := Tuple.monotone_sort key
  let A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ :=
    Matrix.of fun r j ↦ intervalVec (ep (φ r)).1 (ep (φ r)).2 j
  have hTP : IsTotallyPetrie A := isTotallyPetrie_of_monotone_intervalVec _ _
    (fun _ _ hr ↦ ((hkey_le_iff _ _).mp (hφ_mono hr)).1)
    (fun _ _ hr ↦ ((hkey_le_iff _ _).mp (hφ_mono hr)).2) (fun r ↦ (hep_lt (φ r)).le)
  have hA_ep : ∀ r, petrieMatrixEndpoints A r = ep (φ r) := fun r ↦
    petrieMatrixEndpoints_eq_of_lt A r (hep_lt (φ r)) (funext fun _ ↦ rfl)
  obtain ⟨_, hpow_one, hvs_bij⟩ := cycle_pow_bijective hπ.1 hπ.2.1
  let vs' (s : Fin (m + 2)) : Fin (m + 2) := (π ^ s.1) 0
  have hcyc_A : IsCycleEdgeSet (petrieMatrixEndpoints (appendZeroCol A)) Finset.univ := by
    rw [isCycleEdgeSet_iff]
    refine ⟨m + 2, Nat.succ_pos _, fun s ↦ φ.symm (vs' s), fun s ↦ (vs' s).castSucc,
      φ.symm.injective.comp hvs_bij.1, (Fin.castSucc_injective _).comp hvs_bij.1,
      fun _ ↦ Fin.castSucc_ne_last _, fun i ↦ ?_, fun s ↦ ?_⟩
    · obtain ⟨s, hs⟩ := hvs_bij.2 (φ i); refine ⟨fun _ ↦ ⟨s, ?_⟩, fun _ ↦ mem_univ _⟩
      exact (congrArg φ.symm hs).trans (Equiv.symm_apply_apply φ i)
    · rw [isLink_petrieGraphOfEndpoints_iff, petrieMatrixEndpoints_appendZeroCol, hA_ep,
        Equiv.apply_symm_apply]; simp only [Fin.castSucc_inj]
      have hnxt : vs' ⟨(s.1 + 1) % (m + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩ = π (vs' s) := by
        dsimp [vs']; rcases Nat.lt_or_eq_of_le (show s.1 + 1 ≤ m + 2 from s.2) with hlt | heq
        · rw [Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.mul_apply]
        · rw [heq, Nat.mod_self, pow_zero, Equiv.Perm.one_apply,
            show π ((π ^ s.1) 0) = (π ^ (s.1 + 1)) 0 by rw [pow_succ', Equiv.Perm.mul_apply],
            heq, hpow_one, Equiv.Perm.one_apply]
      rw [hnxt]; dsimp only [ep]; rcases le_total (vs' s) (π (vs' s)) with hle | hle
      · exact Or.inl ⟨(min_eq_left hle).symm, (max_eq_right hle).symm⟩
      · exact Or.inr ⟨(max_eq_left hle).symm, (min_eq_right hle).symm⟩
  have hA : IsCyclePetrieMatrix A := (isCyclePetrieMatrix_iff A).mpr ⟨hTP, hcyc_A⟩
  let σ_fn (r : Fin (m + 2)) : Bool := decide (φ r < π (φ r))
  have hσ_ends : ∀ r, orientTail (petrieMatrixEndpoints A r) (σ_fn r) = π (φ r) ∧
      orientHead (petrieMatrixEndpoints A r) (σ_fn r) = φ r := fun r ↦ by
    rw [hA_ep r]; dsimp only [σ_fn, ep]
    rcases lt_or_gt_of_ne (apply_ne_self_of_full_cycle hπ.2.1 (φ r)) with hlt | hgt <;>
      [rw [decide_eq_false (not_lt.mpr hlt.le), orientTail_false, orientHead_false,
        min_eq_right hlt.le, max_eq_left hlt.le];
       rw [decide_eq_true hgt, orientTail_true, orientHead_true,
        min_eq_left hgt.le, max_eq_right hgt.le]] <;> exact ⟨rfl, rfl⟩
  let σ : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A)) :=
    ⟨σ_fn, (isGoodOrientation_iff _ _).mpr ⟨fun r ↦ by
        rw [petrieMatrixEndpoints_appendZeroCol]; cases σ_fn r <;> simp [Fin.castSucc_ne_last],
      fun r₁ r₂ hr ↦ by
        dsimp only at hr; rw [petrieMatrixEndpoints_appendZeroCol,
          petrieMatrixEndpoints_appendZeroCol] at hr
        have hc : ∀ r, orientTail ((petrieMatrixEndpoints A r).1.castSucc,
              (petrieMatrixEndpoints A r).2.castSucc) (σ_fn r) =
            (orientTail (petrieMatrixEndpoints A r) (σ_fn r)).castSucc := fun r ↦ by
          cases σ_fn r <;> simp [orientTail_false, orientTail_true]
        rw [hc r₁, hc r₂] at hr
        have hr' := Fin.castSucc_injective _ hr
        rw [(hσ_ends r₁).1, (hσ_ends r₂).1] at hr'; exact φ.injective (π.injective hr')⟩⟩
  have hπ_eq : cyclePermOfOrientation hA σ = π := Equiv.Perm.ext fun u ↦ by
    obtain ⟨r, rfl⟩ := φ.surjective u
    have heq := cyclePermOfOrientation_orientHead hA σ r; rwa [(hσ_ends r).2, (hσ_ends r).1] at heq
  refine ⟨⟨A, σ⟩, ⟨hA, hπ_eq⟩, ?_⟩; rintro ⟨A', σ'⟩ ⟨hA', hπ'⟩; dsimp only at hA' hπ'
  let ψ := (GoodOrientation.reverseCycle hA'.isCycleEdgeSet σ').perm
  have hA'_ep : ∀ r, petrieMatrixEndpoints A' r = ep (ψ r) := fun r ↦ by
    have hhd := (reverseCycle_perm_apply_eq_orientHead hA' σ' r).symm
    have htl : orientTail (petrieMatrixEndpoints A' r) (σ'.1 r) = π (ψ r) := by
      rw [← hπ', ← hhd, cyclePermOfOrientation_orientHead]
    have hmm := min_max_orient_eq (petrieMatrixEndpoints_fst_le_snd A' r) (σ'.1 r)
    rw [hhd, htl] at hmm; exact Prod.ext hmm.1.symm hmm.2.symm
  have hψ_mono : Monotone (key ∘ ψ) := fun _ _ hr ↦ (hkey_le_iff _ _).mpr
    ⟨by rw [← hA'_ep, ← hA'_ep]; exact hA'.rowStart_mono (Nat.succ_pos m) hr,
     by rw [← hA'_ep, ← hA'_ep]; exact hA'.rowEnd_mono (Nat.succ_pos m) hr⟩
  have hφψ : φ = ψ := Equiv.Perm.ext fun r ↦
    hkey_inj (congrFun (Tuple.unique_monotone hφ_mono hψ_mono) r)
  have hAA' : A' = A := Matrix.ext fun r j ↦ by
    rw [← congrFun (hA'.isPetrieMatrix.intervalVec_petrieMatrixEndpoints r) j,
      ← congrFun (hA.isPetrieMatrix.intervalVec_petrieMatrixEndpoints r) j, hA'_ep, ← hφψ, hA_ep]
  subst hAA'; refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun r ↦ ?_)))
  have htl' : orientTail (petrieMatrixEndpoints A r) (σ'.1 r) = π (φ r) := by
    have hhd := (reverseCycle_perm_apply_eq_orientHead hA' σ' r).symm
    rw [← hπ', hφψ]; change orientTail _ _ = cyclePermOfOrientation hA' σ' (ψ r)
    rw [← hhd, cyclePermOfOrientation_orientHead]
  have htl := (hσ_ends r).1; have hne := (hA.row_lt (Nat.succ_pos m) r).ne
  cases hb' : σ'.1 r <;> cases hb : σ_fn r <;> try exact hb.symm
  · rw [hb'] at htl'; rw [hb] at htl; exact absurd (by simpa using htl'.trans htl.symm) hne
  · rw [hb'] at htl'; rw [hb] at htl; exact absurd (by simpa using htl.trans htl'.symm) hne

/-- **Key Identity (`\label{Cor:cycleCaseCor}` proof)**: for `1 ≤ m` (`n = m + 2 ≥ 3`), the
`spiralPlus` statistic of `cyclePermOfOrientation hA σ` equals the inversion count `σ.invCount` of
`τ_σ = σ.perm`. -/
theorem spiralPlus_cyclePermOfOrientation {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ} (hA : IsCyclePetrieMatrix A)
    (σ : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A))) :
    spiralPlus (cyclePermOfOrientation hA σ) = σ.invCount := by
  rw [spiralPlus_def, σ.invCount_eq_inversions_perm]
  let π := cyclePermOfOrientation hA σ
  let ψ := (GoodOrientation.reverseCycle hA.isCycleEdgeSet σ).perm
  have hinj_ep := petrieMatrixEndpoints_injective_of_one_le hm hA
  refine (Finset.card_bij (fun p _ ↦ (ψ p.1, ψ p.2)) (fun ⟨r, s⟩ hrs ↦ ?_)
    (fun ⟨r₁, s₁⟩ _ ⟨r₂, s₂⟩ _ heq ↦ Prod.ext (ψ.injective (congrArg Prod.fst heq))
      (ψ.injective (congrArg Prod.snd heq))) (fun ⟨i, j⟩ hij ↦ ?_)).symm
  · obtain ⟨_, _, hrs_lt, hinv⟩ := Finset.mem_inversions.mp hrs; dsimp only at hrs_lt hinv ⊢
    have ha := hA.rowStart_mono (Nat.succ_pos m) hrs_lt.le
    have hb := hA.rowEnd_mono (Nat.succ_pos m) hrs_lt.le
    have hlt_s := hA.row_lt (Nat.succ_pos m) s; simp only [mem_filter, mem_univ, true_and]
    dsimp only [ψ]
    rw [perm_apply_eq_orientTail A σ s, perm_apply_eq_orientTail A σ r] at hinv
    rw [reverseCycle_perm_apply_eq_orientHead hA σ r, reverseCycle_perm_apply_eq_orientHead hA σ s,
      cyclePermOfOrientation_orientHead hA σ s, cyclePermOfOrientation_orientHead hA σ r]
    cases hbr : σ.1 r <;> cases hbs : σ.1 s <;>
      simp only [hbr, hbs, orientTail_false, orientTail_true, orientHead_true, orientHead_false]
        at hinv ⊢
    exacts [absurd hinv (not_lt_of_ge ha), absurd hinv (not_lt_of_ge (ha.trans hlt_s.le)),
      ⟨ha, hinv, hb⟩, absurd hinv (not_lt_of_ge hb)]
  · simp only [mem_filter, mem_univ, true_and] at hij; let r := ψ.symm i; let s := ψ.symm j
    refine ⟨(r, s), Finset.mem_inversions.mpr ?_, by simp [r, s]⟩; dsimp only
    have hi : i = orientHead (petrieMatrixEndpoints A r) (σ.1 r) :=
      (Equiv.apply_symm_apply ψ i).symm.trans (reverseCycle_perm_apply_eq_orientHead hA σ r)
    have hj : j = orientHead (petrieMatrixEndpoints A s) (σ.1 s) :=
      (Equiv.apply_symm_apply ψ j).symm.trans (reverseCycle_perm_apply_eq_orientHead hA σ s)
    have hπi : π i = orientTail (petrieMatrixEndpoints A r) (σ.1 r) := by
      rw [hi, cyclePermOfOrientation_orientHead]
    have hπj : π j = orientTail (petrieMatrixEndpoints A s) (σ.1 s) := by
      rw [hj, cyclePermOfOrientation_orientHead]
    have hlt_r := hA.row_lt (Nat.succ_pos m) r; have hlt_s := hA.row_lt (Nat.succ_pos m) s
    rw [hπi, hπj, hi, hj] at hij
    have hbr : σ.1 r = true := by
      cases hb : σ.1 r <;> [skip; rfl]; rw [hb] at hij
      simp only [orientHead_false, orientTail_false] at hij
      exact absurd (hij.1.trans_lt hij.2.1) (not_lt_of_ge hlt_r.le)
    have hbs : σ.1 s = false := by
      cases hb : σ.1 s <;> [rfl; skip]; rw [hb] at hij
      simp only [orientHead_true, orientTail_true] at hij
      exact absurd (hij.2.1.trans_le hij.2.2) (not_lt_of_ge hlt_s.le)
    rw [hbr, hbs, orientHead_true, orientTail_false, orientTail_true, orientHead_false] at hij
    have hrs_ne : r ≠ s := fun heq ↦ by rw [heq, hbs] at hbr; cases hbr
    refine ⟨mem_univ r, mem_univ s, (lt_or_gt_of_ne hrs_ne).resolve_right fun h ↦
      absurd (hinj_ep (Prod.ext (le_antisymm hij.1 (hA.rowStart_mono (Nat.succ_pos m) h.le))
        (le_antisymm hij.2.2 (hA.rowEnd_mono (Nat.succ_pos m) h.le)))) hrs_ne, ?_⟩
    rw [perm_apply_eq_orientTail, perm_apply_eq_orientTail, hbr, hbs]
    simpa only [orientTail_true, orientTail_false] using hij.2.1

/-- **`n = 2` Counterexample to `\label{Cor:cycleCaseCor}`**: at `n = 2` (where `n ≥ 3` fails),
`π = Equiv.swap 0 1 : Equiv.Perm (Fin 2)` is a nonnesting full `2`-cycle, yet `π⁻¹ = π` and
`|(spiralPlus π : ℤ) - spiralPlus π⁻¹| = 0 ≠ 1`. -/
theorem exists_nonnesting_cycle_two_counterexample :
    ∃ π : Equiv.Perm (Fin 2),
      IsNonnestingCyclePerm π ∧ π⁻¹ = π ∧
        |((spiralPlus π : ℤ) - (spiralPlus π⁻¹ : ℤ))| = 0 :=
  ⟨Equiv.swap 0 1, ⟨Equiv.Perm.isCycle_swap (by decide), by decide, by decide⟩,
    Equiv.swap_inv 0 1, by rw [Equiv.swap_inv, sub_self, abs_zero]⟩

/-- **Corollary**: for `1 ≤ m` (`n = m + 2 ≥ 3`) and any nonnesting
full `(m + 2)`-cycle `π`,
`|(spiralPlus π : ℤ) - spiralPlus π⁻¹| = if Even (m + 2) then 1 else 0`. -/
theorem abs_spiralPlus_sub_inv_eq {m : ℕ} (hm : 1 ≤ m)
    {π : Equiv.Perm (Fin (m + 2))} (hπ : IsNonnestingCyclePerm π) :
    |((spiralPlus π : ℤ) - (spiralPlus π⁻¹ : ℤ))| = if Even (m + 2) then 1 else 0 := by
  obtain ⟨⟨A, σ⟩, ⟨hA, hperm⟩, _⟩ := existsUnique_cyclePetrie_of_isNonnestingCyclePerm hm hπ
  dsimp only at hperm; subst hperm
  have h1 := spiralPlus_cyclePermOfOrientation hm hA σ
  have h2 := spiralPlus_cyclePermOfOrientation hm hA
    (GoodOrientation.reverseCycle hA.isCycleEdgeSet σ)
  rw [cyclePermOfOrientation_reverseCycle] at h2; rw [h1, h2]
  have hsub := cycleCase_invCount_sub hA
  have hrev1 : GoodOrientation.reverseCycle hA.isCycleEdgeSet (cycleCaseFirst hA) =
      cycleCaseSecond hA :=
    ((cycleCase_goodOrientations hA).2.2 _).resolve_left
      (GoodOrientation.reverseCycle_ne hA.isCycleEdgeSet (cycleCaseFirst hA))
  have hrev2 : GoodOrientation.reverseCycle hA.isCycleEdgeSet (cycleCaseSecond hA) =
      cycleCaseFirst hA := by rw [← hrev1, GoodOrientation.reverseCycle_reverseCycle]
  rcases (cycleCase_goodOrientations hA).2.2 σ with hσ | hσ <;> rw [hσ]
  · rw [hrev1, ← neg_sub, abs_neg, hsub, abs_of_nonneg (by split_ifs <;> decide)]
  · rw [hrev2, hsub, abs_of_nonneg (by split_ifs <;> decide)]

end NonnestingCyclePerm

section PolygonalLine
/-! ### §8.1.2 Polygonal Line `L(τ_σ)` and Simplicity / Closedness / Monotonicity -/

/-- Excess of ascents over descents along the first `k` cyclic steps from `0` under `π`. -/
def polygonalAscentDiff {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
    polygonalAscentDiff π k + if (π ^ k) (0 : Fin n) < (π ^ (k + 1)) (0 : Fin n) then 1 else -1

/-- `k`-th vertex `((π^k 0 : ℤ), a_{k+1})` of the polygonal line `L(π)` (0-indexed). -/
def polygonalVertex {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) (k : ℕ) : ℤ × ℤ :=
  (((π ^ k) (0 : Fin n) : ℕ), polygonalAscentDiff π k)

/-- Real-valued `k`-th vertex of `L(π)` in `ℝ × ℝ`. -/
noncomputable def polygonalPointReal {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) (k : ℕ) :
    ℝ × ℝ :=
  (((polygonalVertex π k).1 : ℝ), ((polygonalVertex π k).2 : ℝ))

private theorem min_max_step_of_cyclePetrie {m : ℕ}
    {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ} (hA : IsCyclePetrieMatrix A)
    (σ : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A))) (k : Fin (m + 2)) :
    let π := cyclePermOfOrientation hA σ
    ∃ r : Fin (m + 2),
      min ((π ^ k.1) (0 : Fin (m + 2))) ((π ^ (k.1 + 1)) (0 : Fin (m + 2))) =
        (petrieMatrixEndpoints A r).1 ∧
      max ((π ^ k.1) (0 : Fin (m + 2))) ((π ^ (k.1 + 1)) (0 : Fin (m + 2))) =
        (petrieMatrixEndpoints A r).2 := by
  intro π; let ψ := (GoodOrientation.reverseCycle hA.isCycleEdgeSet σ).perm
  let r := ψ.symm ((π ^ k.1) (0 : Fin (m + 2))); refine ⟨r, ?_⟩
  have hhd : orientHead (petrieMatrixEndpoints A r) (σ.1 r) = (π ^ k.1) 0 := by
    rw [← reverseCycle_perm_apply_eq_orientHead hA σ r]; exact Equiv.apply_symm_apply ψ _
  have htl : orientTail (petrieMatrixEndpoints A r) (σ.1 r) = (π ^ (k.1 + 1)) 0 := by
    rw [← cyclePermOfOrientation_orientHead hA σ r, hhd, pow_succ', Equiv.Perm.mul_apply]
  rw [← hhd, ← htl]; exact min_max_orient_eq (hA.row_lt (Nat.succ_pos m) r).le (σ.1 r)

private theorem lineMap_polygonalPointReal {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n))
    (k : ℕ) (t : ℝ) :
    (AffineMap.lineMap (polygonalPointReal π k) (polygonalPointReal π (k + 1)) t).1 =
      (1 - t) * (((π ^ k) (0 : Fin n) : ℕ) : ℝ) +
        t * (((π ^ (k + 1)) (0 : Fin n) : ℕ) : ℝ) ∧
    (AffineMap.lineMap (polygonalPointReal π k) (polygonalPointReal π (k + 1)) t).2 =
      (polygonalAscentDiff π k : ℝ) +
        if (π ^ k) (0 : Fin n) < (π ^ (k + 1)) (0 : Fin n) then t else -t := by
  rw [AffineMap.lineMap_apply_module]
  dsimp [polygonalPointReal, polygonalVertex, polygonalAscentDiff]; push_cast
  exact ⟨by ring, by split_ifs <;> ring⟩

private theorem mem_segment_polygonal_bounds {n : ℕ} [NeZero n] {π : Equiv.Perm (Fin n)}
    (hsupp : π.support = Finset.univ) (k : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (polygonalPointReal π k) (polygonalPointReal π (k + 1))) :
    let u : ℕ := ((π ^ k) (0 : Fin n) : ℕ); let v : ℕ := ((π ^ (k + 1)) (0 : Fin n) : ℕ)
    ((min u v : ℕ) : ℝ) ≤ p.1 ∧ p.1 ≤ ((max u v : ℕ) : ℝ) ∧
    (p.1 = u ↔ p = polygonalPointReal π k) ∧ (p.1 = v ↔ p = polygonalPointReal π (k + 1)) ∧
    (u < v → p.2 = (polygonalAscentDiff π k : ℝ) + (p.1 - u) / ((v : ℝ) - u)) ∧
    (v < u → p.2 = (polygonalAscentDiff π k : ℝ) + (p.1 - u) / ((u : ℝ) - v)) := by
  rw [segment_eq_image_lineMap] at hp; rcases hp with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  let u : ℕ := ((π ^ k) (0 : Fin n) : ℕ); let v : ℕ := ((π ^ (k + 1)) (0 : Fin n) : ℕ)
  have huv_nat : u ≠ v := fun h ↦ by
    have hne := apply_ne_self_of_full_cycle hsupp ((π ^ k) (0 : Fin n))
    rw [← Equiv.Perm.mul_apply, ← pow_succ'] at hne; exact hne.symm (Fin.ext h)
  obtain ⟨h1, h2⟩ := lineMap_polygonalPointReal π k t
  have hdiff : ((v : ℝ) - (u : ℝ)) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne huv_nat.symm)
  have hpu : (1 - t) * (u : ℝ) + t * (v : ℝ) = u ↔ t = 0 :=
    ⟨fun h ↦ (mul_eq_zero.mp (by linarith : t * ((v : ℝ) - u) = 0)).resolve_right hdiff,
      fun ht ↦ by rw [ht]; ring⟩
  have hpv : (1 - t) * (u : ℝ) + t * (v : ℝ) = v ↔ t = 1 :=
    ⟨fun h ↦ by
      linarith [(mul_eq_zero.mp (by linarith : (1 - t) * ((v : ℝ) - u) = 0)).resolve_right hdiff],
      fun ht ↦ by rw [ht]; ring⟩
  have hpt0 : (AffineMap.lineMap (polygonalPointReal π k) (polygonalPointReal π (k + 1)) t =
      polygonalPointReal π k) ↔ t = 0 :=
    ⟨fun h ↦ (h1 ▸ hpu).mp (congrArg Prod.fst h), fun ht ↦ by rw [ht]; simp⟩
  have hpt1 : (AffineMap.lineMap (polygonalPointReal π k) (polygonalPointReal π (k + 1)) t =
      polygonalPointReal π (k + 1)) ↔ t = 1 :=
    ⟨fun h ↦ (h1 ▸ hpv).mp (congrArg Prod.fst h), fun ht ↦ by rw [ht]; simp⟩
  dsimp only; rw [h1, hpu, hpv, hpt0, hpt1]
  rcases lt_or_gt_of_ne huv_nat with huv | hvu
  · have hlt : (π ^ k) (0 : Fin n) < (π ^ (k + 1)) (0 : Fin n) := huv
    have hdp : (0 : ℝ) < (v : ℝ) - (u : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr huv)
    refine ⟨by rw [min_eq_left huv.le]; nlinarith, by rw [max_eq_right huv.le]; nlinarith,
      Iff.rfl, Iff.rfl, fun _ ↦ ?_, fun h ↦ absurd h (not_lt.mpr huv.le)⟩
    rw [h2, ite_eq_left hlt]; change _ = _ + ((1 - t) * u + t * v - u) / (v - u)
    field_simp [hdp.ne']; ring
  · have hnot : ¬ (π ^ k) (0 : Fin n) < (π ^ (k + 1)) (0 : Fin n) := not_lt.mpr hvu.le
    have hdp : (0 : ℝ) < (u : ℝ) - (v : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hvu)
    refine ⟨by rw [min_eq_right hvu.le]; nlinarith, by rw [max_eq_left hvu.le]; nlinarith,
      Iff.rfl, Iff.rfl, fun h ↦ absurd h (not_lt.mpr hvu.le), fun _ ↦ ?_⟩
    rw [h2, ite_eq_right hnot]; change _ = _ + ((1 - t) * u + t * v - u) / (u - v)
    field_simp [hdp.ne']; ring

private theorem eq_endpoint_of_mem_segment_int_snd {n : ℕ} [NeZero n] {π : Equiv.Perm (Fin n)}
    (k : ℕ) {q : ℝ × ℝ} (hz : ∃ z : ℤ, q.2 = (z : ℝ))
    (hq : q ∈ segment ℝ (polygonalPointReal π k) (polygonalPointReal π (k + 1))) :
    q = polygonalPointReal π k ∨ q = polygonalPointReal π (k + 1) := by
  rw [segment_eq_image_lineMap] at hq; rcases hq with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht0'; · left; simp
  rcases eq_or_lt_of_le ht1 with rfl | ht1'; · right; simp
  exfalso; obtain ⟨z, hz⟩ := hz; rw [(lineMap_polygonalPointReal π k t).2] at hz
  split_ifs at hz
  · have ht : t = ((z - polygonalAscentDiff π k : ℤ) : ℝ) := by push_cast; linarith
    have : (0 : ℤ) < z - polygonalAscentDiff π k := by exact_mod_cast (ht ▸ ht0')
    have : z - polygonalAscentDiff π k < (1 : ℤ) := by exact_mod_cast (ht ▸ ht1')
    omega
  · have ht : t = ((polygonalAscentDiff π k - z : ℤ) : ℝ) := by push_cast; linarith
    have : (0 : ℤ) < polygonalAscentDiff π k - z := by exact_mod_cast (ht ▸ ht0')
    have : polygonalAscentDiff π k - z < (1 : ℤ) := by exact_mod_cast (ht ▸ ht1')
    omega

private theorem not_common_open_point {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ} (hA : IsCyclePetrieMatrix A)
    (σ : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A)))
    (hsupp : (cyclePermOfOrientation hA σ).support = Finset.univ) {r₁ r₂ i j : Fin (m + 2)}
    {p : ℝ × ℝ}
    (hr₁a : min ((cyclePermOfOrientation hA σ ^ i.1) 0)
      ((cyclePermOfOrientation hA σ ^ (i.1 + 1)) 0) = (petrieMatrixEndpoints A r₁).1)
    (hr₁b : max ((cyclePermOfOrientation hA σ ^ i.1) 0)
      ((cyclePermOfOrientation hA σ ^ (i.1 + 1)) 0) = (petrieMatrixEndpoints A r₁).2)
    (hr₂a : min ((cyclePermOfOrientation hA σ ^ j.1) 0)
      ((cyclePermOfOrientation hA σ ^ (j.1 + 1)) 0) = (petrieMatrixEndpoints A r₂).1)
    (hr₂b : max ((cyclePermOfOrientation hA σ ^ j.1) 0)
      ((cyclePermOfOrientation hA σ ^ (j.1 + 1)) 0) = (petrieMatrixEndpoints A r₂).2)
    (hr_le : r₁ ≤ r₂) (hr₁₂ : r₁ ≠ r₂)
    (hxi : ((petrieMatrixEndpoints A r₁).1.1 : ℝ) < p.1 ∧
      p.1 < ((petrieMatrixEndpoints A r₁).2.1 : ℝ))
    (hxj : ((petrieMatrixEndpoints A r₂).1.1 : ℝ) < p.1 ∧
      p.1 < ((petrieMatrixEndpoints A r₂).2.1 : ℝ))
    (hpi : p ∈ segment ℝ (polygonalPointReal (cyclePermOfOrientation hA σ) i.1)
      (polygonalPointReal (cyclePermOfOrientation hA σ) (i.1 + 1)))
    (hpj : p ∈ segment ℝ (polygonalPointReal (cyclePermOfOrientation hA σ) j.1)
      (polygonalPointReal (cyclePermOfOrientation hA σ) (j.1 + 1))) : False := by
  let π := cyclePermOfOrientation hA σ
  let a₁ : ℕ := (petrieMatrixEndpoints A r₁).1.1; let b₁ : ℕ := (petrieMatrixEndpoints A r₁).2.1
  let a₂ : ℕ := (petrieMatrixEndpoints A r₂).1.1; let b₂ : ℕ := (petrieMatrixEndpoints A r₂).2.1
  have ha_le : a₁ ≤ a₂ := hA.rowStart_mono (Nat.succ_pos m) hr_le
  have hb_le : b₁ ≤ b₂ := hA.rowEnd_mono (Nat.succ_pos m) hr_le
  have hlt₁ := hA.row_lt (Nat.succ_pos m) r₁; have hlt₂ := hA.row_lt (Nat.succ_pos m) r₂
  have hne_ab : a₁ < a₂ ∨ b₁ < b₂ := by
    by_contra hnot; push Not at hnot
    exact hr₁₂ (petrieMatrixEndpoints_injective_of_one_le hm hA
      (Prod.ext (Fin.ext (le_antisymm ha_le hnot.1)) (Fin.ext (le_antisymm hb_le hnot.2))))
  have step_y : ∀ (k r : Fin (m + 2)),
      min ((π ^ k.1) 0) ((π ^ (k.1 + 1)) 0) = (petrieMatrixEndpoints A r).1 →
      max ((π ^ k.1) 0) ((π ^ (k.1 + 1)) 0) = (petrieMatrixEndpoints A r).2 →
      p ∈ segment ℝ (polygonalPointReal π k.1) (polygonalPointReal π (k.1 + 1)) →
      ∃ L : ℤ, p.2 = (L : ℝ) + (p.1 - (petrieMatrixEndpoints A r).1.1) /
        (((petrieMatrixEndpoints A r).2.1 : ℝ) - ((petrieMatrixEndpoints A r).1.1 : ℝ)) :=
    fun k r hmin hmax hp ↦ by
      have hqb := mem_segment_polygonal_bounds hsupp k.1 hp
      have huv_ne : (π ^ k.1) 0 ≠ (π ^ (k.1 + 1)) 0 := by
        have hne := apply_ne_self_of_full_cycle hsupp ((π ^ k.1) 0)
        rw [← Equiv.Perm.mul_apply, ← pow_succ'] at hne; exact hne.symm
      rcases lt_or_gt_of_ne huv_ne with huv | hvu
      · exact ⟨polygonalAscentDiff π k.1, by
          rw [hqb.2.2.2.2.1 huv,
            show ((π ^ k.1) 0 : ℕ) = (petrieMatrixEndpoints A r).1.1 by
              simpa [min_eq_left huv.le] using congrArg Fin.val hmin,
            show ((π ^ (k.1 + 1)) 0 : ℕ) = (petrieMatrixEndpoints A r).2.1 by
              simpa [max_eq_right huv.le] using congrArg Fin.val hmax]⟩
      · have hd : (0 : ℝ) < (petrieMatrixEndpoints A r).2.1 - (petrieMatrixEndpoints A r).1.1 :=
          sub_pos.mpr (Nat.cast_lt.mpr (hA.row_lt (Nat.succ_pos m) r))
        refine ⟨polygonalAscentDiff π k.1 - 1, ?_⟩
        rw [hqb.2.2.2.2.2 hvu,
          show ((π ^ k.1) 0 : ℕ) = (petrieMatrixEndpoints A r).2.1 by
            simpa [max_eq_left hvu.le] using congrArg Fin.val hmax,
          show ((π ^ (k.1 + 1)) 0 : ℕ) = (petrieMatrixEndpoints A r).1.1 by
            simpa [min_eq_right hvu.le] using congrArg Fin.val hmin,
          Int.cast_sub, Int.cast_one]; field_simp [hd.ne']; ring
  obtain ⟨L₁, hL₁⟩ := step_y i r₁ hr₁a hr₁b hpi; obtain ⟨L₂, hL₂⟩ := step_y j r₂ hr₂a hr₂b hpj
  have hd1 : (0 : ℝ) < (b₁ : ℝ) - a₁ := sub_pos.mpr (Nat.cast_lt.mpr hlt₁)
  have hd2 : (0 : ℝ) < (b₂ : ℝ) - a₂ := sub_pos.mpr (Nat.cast_lt.mpr hlt₂)
  have hL_range : ∀ L (a b : ℕ), (0 : ℝ) < b - a → (a : ℝ) < p.1 → p.1 < b →
      p.2 = L + (p.1 - a) / ((b : ℝ) - a) → (L : ℝ) < p.2 ∧ p.2 < L + 1 :=
    fun L a b hd ha hb heq ↦ heq ▸ ⟨lt_add_of_pos_right _ (div_pos (by linarith) hd),
      by rw [add_lt_add_iff_left, div_lt_one hd]; linarith⟩
  have hL₁_r := hL_range L₁ a₁ b₁ hd1 hxi.1 hxi.2 hL₁
  have hL₂_r := hL_range L₂ a₂ b₂ hd2 hxj.1 hxj.2 hL₂
  have hL_eq : L₁ = L₂ := by
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h
    · have : (L₁ : ℝ) + 1 ≤ L₂ := by exact_mod_cast show L₁ + 1 ≤ L₂ by omega
      linarith
    · have : (L₂ : ℝ) + 1 ≤ L₁ := by exact_mod_cast show L₂ + 1 ≤ L₁ by omega
      linarith
  have hcross : (p.1 - a₁) * ((b₂ : ℝ) - a₂) = (p.1 - a₂) * ((b₁ : ℝ) - a₁) :=
    (div_eq_div_iff hd1.ne' hd2.ne').mp <| add_left_cancel
      (show (L₁ : ℝ) + (p.1 - a₁) / ((b₁ : ℝ) - a₁) = (L₁ : ℝ) + (p.1 - a₂) / ((b₂ : ℝ) - a₂) by
        rw [← hL₁, hL_eq, ← hL₂])
  have hnum_gt : 0 < ((a₂ : ℝ) - a₁) * ((b₂ : ℝ) - a₂) * ((b₁ : ℝ) - p.1) +
      ((b₁ : ℝ) - a₁) * ((b₂ : ℝ) - b₁) * (p.1 - a₂) := by
    have haR : (a₁ : ℝ) ≤ a₂ := Nat.cast_le.mpr ha_le
    have hbR : (b₁ : ℝ) ≤ b₂ := Nat.cast_le.mpr hb_le
    rcases hne_ab with ha | hb
    · linarith [mul_pos (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr ha)) hd2) (sub_pos.mpr hxi.2),
        mul_nonneg (mul_nonneg hd1.le (sub_nonneg.mpr hbR)) (sub_pos.mpr hxj.1).le]
    · linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr haR) hd2.le) (sub_pos.mpr hxi.2).le,
        mul_pos (mul_pos hd1 (sub_pos.mpr (Nat.cast_lt.mpr hb))) (sub_pos.mpr hxj.1)]
  have hid : ((p.1 - a₁) * ((b₂ : ℝ) - a₂) - (p.1 - a₂) * ((b₁ : ℝ) - a₁)) * ((b₁ : ℝ) - a₂) =
      ((a₂ : ℝ) - a₁) * ((b₂ : ℝ) - a₂) * ((b₁ : ℝ) - p.1) +
      ((b₁ : ℝ) - a₁) * ((b₂ : ℝ) - b₁) * (p.1 - a₂) := by ring
  rw [hcross, sub_self, zero_mul] at hid; linarith

private theorem seg_endpoints_le_sum_of_polygonal_inter {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ} (hA : IsCyclePetrieMatrix A)
    (σ : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A)))
    {i j : Fin (m + 2)} (hij : i ≠ j) {p : ℝ × ℝ}
    (hpi : p ∈ segment ℝ (polygonalPointReal (cyclePermOfOrientation hA σ) i.1)
      (polygonalPointReal (cyclePermOfOrientation hA σ) (i.1 + 1)))
    (hpj : p ∈ segment ℝ (polygonalPointReal (cyclePermOfOrientation hA σ) j.1)
      (polygonalPointReal (cyclePermOfOrientation hA σ) (j.1 + 1))) :
    p = polygonalPointReal (cyclePermOfOrientation hA σ) i.1 ∨
    p = polygonalPointReal (cyclePermOfOrientation hA σ) (i.1 + 1) ∨
    p = polygonalPointReal (cyclePermOfOrientation hA σ) j.1 ∨
    p = polygonalPointReal (cyclePermOfOrientation hA σ) (j.1 + 1) := by
  let π := cyclePermOfOrientation hA σ
  have hcyc := isNonnestingCyclePerm_cyclePermOfOrientation hA σ
  have hpi_b := mem_segment_polygonal_bounds hcyc.2.1 i.1 hpi
  have hpj_b := mem_segment_polygonal_bounds hcyc.2.1 j.1 hpj
  obtain ⟨r₁, hr₁a, hr₁b⟩ := min_max_step_of_cyclePetrie hA σ i
  obtain ⟨r₂, hr₂a, hr₂b⟩ := min_max_step_of_cyclePetrie hA σ j
  have hr₁₂ : r₁ ≠ r₂ := fun hr ↦ hij <| (cycle_pow_bijective hcyc.1 hcyc.2.1).2.2.1 <| by
    have hmin := hr₁a.trans (hr ▸ hr₂a.symm); have hmax := hr₁b.trans (hr ▸ hr₂b.symm)
    simp only [pow_succ', Equiv.Perm.mul_apply] at hmin hmax
    exact eq_of_min_max_eq_of_one_le hm hcyc.1 hcyc.2.1 hmin hmax
  by_contra hnone; push Not at hnone; obtain ⟨hn1, hn2, hn3, hn4⟩ := hnone
  have hopen_x : ∀ (k r : Fin (m + 2)),
      (((min ((π ^ k.1) 0 : ℕ) ((π ^ (k.1 + 1)) 0 : ℕ) : ℕ) : ℝ) ≤ p.1 ∧
        p.1 ≤ ((max ((π ^ k.1) 0 : ℕ) ((π ^ (k.1 + 1)) 0 : ℕ) : ℕ) : ℝ)) →
      p.1 ≠ ((π ^ k.1) 0 : ℕ) → p.1 ≠ ((π ^ (k.1 + 1)) 0 : ℕ) →
      min ((π ^ k.1) 0) ((π ^ (k.1 + 1)) 0) = (petrieMatrixEndpoints A r).1 →
      max ((π ^ k.1) 0) ((π ^ (k.1 + 1)) 0) = (petrieMatrixEndpoints A r).2 →
      ((petrieMatrixEndpoints A r).1.1 : ℝ) < p.1 ∧
        p.1 < ((petrieMatrixEndpoints A r).2.1 : ℝ) := fun k r hk_b hne1 hne2 hmin hmax ↦ by
    have hmv : ((min ((π ^ k.1) 0 : ℕ) ((π ^ (k.1 + 1)) 0 : ℕ) : ℕ) : ℝ) =
        (petrieMatrixEndpoints A r).1.1 := by exact_mod_cast congrArg Fin.val hmin
    have hMv : ((max ((π ^ k.1) 0 : ℕ) ((π ^ (k.1 + 1)) 0 : ℕ) : ℕ) : ℝ) =
        (petrieMatrixEndpoints A r).2.1 := by exact_mod_cast congrArg Fin.val hmax
    refine ⟨hmv ▸ lt_of_le_of_ne hk_b.1 ?_, hMv ▸ lt_of_le_of_ne hk_b.2 ?_⟩ <;>
      rcases le_total ((π ^ k.1) 0 : ℕ) ((π ^ (k.1 + 1)) 0 : ℕ) with h | h <;>
        [rw [min_eq_left h]; rw [min_eq_right h]; rw [max_eq_right h]; rw [max_eq_left h]] <;>
        [exact hne1.symm; exact hne2.symm; exact hne2; exact hne1]
  have hxi := hopen_x i r₁ ⟨hpi_b.1, hpi_b.2.1⟩
    (fun h ↦ hn1 (hpi_b.2.2.1.mp h)) (fun h ↦ hn2 (hpi_b.2.2.2.1.mp h)) hr₁a hr₁b
  have hxj := hopen_x j r₂ ⟨hpj_b.1, hpj_b.2.1⟩
    (fun h ↦ hn3 (hpj_b.2.2.1.mp h)) (fun h ↦ hn4 (hpj_b.2.2.2.1.mp h)) hr₂a hr₂b
  rcases le_total r₁ r₂ with hr | hr
  · exact not_common_open_point hm hA σ hcyc.2.1 hr₁a hr₁b hr₂a hr₂b hr hr₁₂ hxi hxj hpi hpj
  · exact not_common_open_point hm hA σ hcyc.2.1 hr₂a hr₂b hr₁a hr₁b hr hr₁₂.symm hxj hxi hpj hpi

/-- **Lemma §8.1.2 (1), Open-Segment Disjointness**: for `1 ≤ m` (`n = m + 2 ≥ 3`) and any
nonnesting full `(m + 2)`-cycle `π`, distinct segments of `L(π)` have disjoint open interiors. -/
theorem disjoint_openSegment_polygonalPointReal {m : ℕ} (hm : 1 ≤ m)
    {π : Equiv.Perm (Fin (m + 2))} (hπ : IsNonnestingCyclePerm π)
    {i j : Fin (m + 2)} (hij : i ≠ j) :
    Disjoint (openSegment ℝ (polygonalPointReal π i.1) (polygonalPointReal π (i.1 + 1)))
      (openSegment ℝ (polygonalPointReal π j.1) (polygonalPointReal π (j.1 + 1))) := by
  obtain ⟨⟨A, σ⟩, ⟨hA, hperm⟩, _⟩ := existsUnique_cyclePetrie_of_isNonnestingCyclePerm hm hπ
  dsimp only at hperm; subst hperm; let π' := cyclePermOfOrientation hA σ
  rw [Set.disjoint_iff]; rintro p ⟨hpi, hpj⟩
  have hend := seg_endpoints_le_sum_of_polygonal_inter hm hA σ hij
    (openSegment_subset_segment ℝ _ _ hpi) (openSegment_subset_segment ℝ _ _ hpj)
  have hnot : ∀ k (q : ℝ × ℝ),
      q ∈ openSegment ℝ (polygonalPointReal π' k) (polygonalPointReal π' (k + 1)) →
      (∃ z : ℤ, q.2 = (z : ℝ)) → False := fun k q hq hz ↦ by
    have hne : polygonalPointReal π' k ≠ polygonalPointReal π' (k + 1) := fun heq ↦ by
      have hc := apply_ne_self_of_full_cycle hπ.2.1 ((π' ^ k) 0)
      rw [← Equiv.Perm.mul_apply, ← pow_succ'] at hc
      exact hc.symm (Fin.ext (Nat.cast_injective (congrArg Prod.fst heq)))
    rw [openSegment_eq_image_lineMap] at hq; rcases hq with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hlinj := AffineMap.lineMap_injective ℝ hne
    have hmem : AffineMap.lineMap (polygonalPointReal π' k) (polygonalPointReal π' (k + 1)) t ∈
        segment ℝ (polygonalPointReal π' k) (polygonalPointReal π' (k + 1)) :=
      (segment_eq_image_lineMap ℝ (polygonalPointReal π' k)
        (polygonalPointReal π' (k + 1))).symm ▸ ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩
    rcases eq_endpoint_of_mem_segment_int_snd k hz hmem with h0 | h1 <;>
      [have : t = 0 := hlinj (h0.trans (AffineMap.lineMap_apply_zero
        (polygonalPointReal π' k) (polygonalPointReal π' (k + 1))).symm);
       have : t = 1 := hlinj (h1.trans (AffineMap.lineMap_apply_one
        (polygonalPointReal π' k) (polygonalPointReal π' (k + 1))).symm)] <;> linarith
  rcases hend with rfl | rfl | rfl | rfl
  exacts [hnot i.1 _ hpi ⟨_, rfl⟩, hnot i.1 _ hpi ⟨_, rfl⟩,
    hnot j.1 _ hpj ⟨_, rfl⟩, hnot j.1 _ hpj ⟨_, rfl⟩]

/-- **Lemma §8.1.2 (1), Closed-Segment Intersection Characterization**: for `1 ≤ m` and `i < j`,
two closed segments `i` and `j` of `L(π)` intersect only at a shared endpoint: either `j = i + 1`
(meeting at `P_{i+1}`), or `i = 0`, `j = Fin.last (m + 1)`, and `polygonalAscentDiff π (m + 2) = 0`
(meeting at `P_0`). -/
theorem mem_segment_polygonalPointReal_inter_iff {m : ℕ} (hm : 1 ≤ m)
    {π : Equiv.Perm (Fin (m + 2))} (hπ : IsNonnestingCyclePerm π)
    {i j : Fin (m + 2)} (hij : i < j) (p : ℝ × ℝ) :
    (p ∈ segment ℝ (polygonalPointReal π i.1) (polygonalPointReal π (i.1 + 1)) ∧
     p ∈ segment ℝ (polygonalPointReal π j.1) (polygonalPointReal π (j.1 + 1))) ↔
    ((j.1 = i.1 + 1 ∧ p = polygonalPointReal π (i.1 + 1)) ∨
     (i.1 = 0 ∧ j.1 = m + 1 ∧ polygonalAscentDiff π (m + 2) = 0 ∧
       p = polygonalPointReal π 0)) := by
  have hpow_m2 : (π ^ (m + 2)) 0 = 0 := by
    change (π ^ (m + 2)) 0 = (1 : Equiv.Perm (Fin (m + 2))) 0
    rw [(cycle_pow_bijective hπ.1 hπ.2.1).2.1]
  constructor
  · rintro ⟨hpi, hpj⟩
    obtain ⟨⟨A, σ⟩, ⟨hA, hperm⟩, _⟩ := existsUnique_cyclePetrie_of_isNonnestingCyclePerm hm hπ
    dsimp only at hperm; subst hperm; let π' := cyclePermOfOrientation hA σ
    have hpow' : (π' ^ (m + 2)) 0 = 0 := hpow_m2
    have hend := seg_endpoints_le_sum_of_polygonal_inter hm hA σ hij.ne hpi hpj
    have hbij := (cycle_pow_bijective hπ.1 hπ.2.1).2.2
    have hpt_inj : ∀ a b : Fin (m + 2),
        polygonalPointReal π' a.1 = polygonalPointReal π' b.1 → a = b := fun a b h ↦
      hbij.1 (Fin.ext (Nat.cast_injective (congrArg Prod.fst h)))
    have hpt0 : ∀ a : Fin (m + 2),
        polygonalPointReal π' a.1 = polygonalPointReal π' (m + 2) → a.1 = 0 := fun a h ↦
      Fin.val_eq_of_eq <| (show a = 0 from hbij.1 <| Fin.ext <| Nat.cast_injective <|
        (congrArg Prod.fst h).trans (by simp [polygonalPointReal, polygonalVertex, hpow']))
    have hmem_i : p = polygonalPointReal π' i.1 ∨ p = polygonalPointReal π' (i.1 + 1) := by
      rcases hend with h | h | h | h
      exacts [Or.inl h, Or.inr h, eq_endpoint_of_mem_segment_int_snd i.1 (h ▸ ⟨_, rfl⟩) hpi,
        eq_endpoint_of_mem_segment_int_snd i.1 (h ▸ ⟨_, rfl⟩) hpi]
    have hmem_j : p = polygonalPointReal π' j.1 ∨ p = polygonalPointReal π' (j.1 + 1) := by
      rcases hend with h | h | h | h
      exacts [eq_endpoint_of_mem_segment_int_snd j.1 (h ▸ ⟨_, rfl⟩) hpj,
        eq_endpoint_of_mem_segment_int_snd j.1 (h ▸ ⟨_, rfl⟩) hpj, Or.inl h, Or.inr h]
    rcases hmem_i with rfl | rfl <;> rcases hmem_j with hq | hq
    · exact absurd (hpt_inj i j hq) hij.ne
    · by_cases hjm : j.1 = m + 1
      · have hi0 := hpt0 i (hq.trans (congrArg (polygonalPointReal π') (by omega)))
        have hy0 : polygonalAscentDiff π' (m + 2) = 0 := by
          have hfy := congrArg Prod.snd
            (hq.trans (congrArg (polygonalPointReal π') (by omega : j.1 + 1 = m + 2)))
          dsimp [polygonalPointReal, polygonalVertex] at hfy
          rw [hi0] at hfy; exact (show (0 : ℤ) = _ by exact_mod_cast hfy).symm
        exact Or.inr ⟨hi0, hjm, hy0, by rw [hi0]⟩
      · have : i.1 = j.1 + 1 := Fin.val_eq_of_eq (hpt_inj i ⟨j.1 + 1, by omega⟩ hq); omega
    · exact Or.inl ⟨(Fin.val_eq_of_eq (hpt_inj ⟨i.1 + 1, by omega⟩ j hq)).symm, rfl⟩
    · by_cases hjm : j.1 = m + 1
      · have := hpt0 ⟨i.1 + 1, by omega⟩ (hq.trans (congrArg (polygonalPointReal π') (by omega)))
        dsimp at this; omega
      · have : i.1 + 1 = j.1 + 1 :=
          Fin.val_eq_of_eq (hpt_inj ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ hq)
        omega
  · rintro (⟨hj1, rfl⟩ | ⟨hi0, hj1, hlast, rfl⟩)
    · exact ⟨right_mem_segment ℝ _ _, by rw [hj1]; exact left_mem_segment ℝ _ _⟩
    · refine ⟨by rw [hi0]; exact left_mem_segment ℝ _ _, ?_⟩
      have hlast_pt : polygonalPointReal π (j.1 + 1) = polygonalPointReal π 0 := by
        refine (congrArg (polygonalPointReal π) (by omega : j.1 + 1 = m + 2)).trans (Prod.ext ?_ ?_)
        · simp [polygonalPointReal, polygonalVertex, hpow_m2]
        · dsimp [polygonalPointReal, polygonalVertex]; rw [hlast]; rfl
      rw [← hlast_pt]; exact right_mem_segment ℝ _ _

/-- **`n = 2` Polygonal Self-Intersection Counterexample**: at `n = 2`, `π = Equiv.swap 0 1`
satisfies `IsNonnestingCyclePerm π`, yet its two segments `0` and `1` coincide, so their open
interiors overlap (fails simplicity when `n < 3`). -/
theorem exists_polygonal_two_self_inter_counterexample :
    ∃ π : Equiv.Perm (Fin 2), IsNonnestingCyclePerm π ∧
      ¬ Disjoint (openSegment ℝ (polygonalPointReal π 0) (polygonalPointReal π 1))
        (openSegment ℝ (polygonalPointReal π 1) (polygonalPointReal π 2)) := by
  refine ⟨Equiv.swap (0 : Fin 2) 1, ⟨Equiv.Perm.isCycle_swap (by decide), by decide, by decide⟩, ?_⟩
  have h0 : polygonalPointReal (Equiv.swap (0 : Fin 2) 1) 0 = (0, 0) := by
    simp [polygonalPointReal, polygonalVertex, polygonalAscentDiff]
  have h1 : polygonalPointReal (Equiv.swap (0 : Fin 2) 1) 1 = (1, 1) := by
    simp [polygonalPointReal, polygonalVertex, polygonalAscentDiff]
  have h2 : polygonalPointReal (Equiv.swap (0 : Fin 2) 1) 2 = (0, 0) := by
    simp [polygonalPointReal, polygonalVertex, polygonalAscentDiff, pow_two]
  rw [h0, h1, h2, openSegment_symm ℝ (1, 1) (0, 0), Set.not_disjoint_iff]
  refine ⟨((1 : ℝ) / 2, (1 : ℝ) / 2), ?_, ?_⟩ <;>
    exact (openSegment_eq_image_lineMap ℝ ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ))).symm ▸
      ⟨(1 : ℝ) / 2, ⟨by norm_num, by norm_num⟩, by
        rw [AffineMap.lineMap_apply_module, Prod.ext_iff]; constructor <;> norm_num⟩

private theorem sum_orientSign_eq_zero_of_isCyclePetrie_even {m : ℕ} (heven : Even (m + 2))
    {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ} (hA : IsCyclePetrieMatrix A)
    (σ : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A))) :
    #(univ.filter fun r : Fin (m + 2) ↦ σ.1 r = true) =
      #(univ.filter fun r : Fin (m + 2) ↦ σ.1 r = false) := by
  have hdiff := cycleCase_size_sub hA
  rw [GoodOrientation.size_def, GoodOrientation.size_def,
    ite_eq_right (Nat.not_odd_iff_even.mpr heven)] at hdiff
  have hsec : #(univ.filter fun r : Fin (m + 2) ↦ (cycleCaseSecond hA).1 r = true) =
      #(univ.filter fun r : Fin (m + 2) ↦ (cycleCaseSecond hA).1 r = false) := by
    obtain ⟨k, hk⟩ := heven
    refine card_bij (fun r _ ↦ ⟨(r.1 + 1) % (m + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩)
      (fun r hr ↦ ?_) (fun r₁ _ r₂ _ h ↦ ?_) (fun s hs ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and, cycleCaseSecond_apply, decide_eq_true_eq,
        decide_eq_false_iff_not] at hr ⊢
      rcases Nat.lt_or_eq_of_le (show r.1 + 1 ≤ m + 2 from r.2) with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt]; exact Nat.not_even_iff_odd.mpr (Even.add_one hr)
      · obtain ⟨q, hq⟩ := hr; omega
    · have hv := congrArg Fin.val h; dsimp only at hv; apply Fin.ext
      rcases Nat.lt_or_eq_of_le (show r₁.1 + 1 ≤ m + 2 from r₁.2) with h1 | h1 <;>
        rcases Nat.lt_or_eq_of_le (show r₂.1 + 1 ≤ m + 2 from r₂.2) with h2 | h2 <;>
        simp [Nat.mod_eq_of_lt, Nat.mod_self, h1, h2] at hv <;> omega
    · simp only [mem_filter, mem_univ, true_and, cycleCaseSecond_apply,
        decide_eq_false_iff_not] at hs
      have hs_pos : 0 < s.1 := Nat.pos_of_ne_zero fun h0 ↦ hs (h0 ▸ Even.zero)
      refine ⟨⟨s.1 - 1, by omega⟩, ?_, Fin.ext (by
        dsimp only; rw [Nat.sub_add_cancel hs_pos, Nat.mod_eq_of_lt s.2])⟩
      simp only [mem_filter, mem_univ, true_and, cycleCaseSecond_apply, decide_eq_true_eq]
      rw [Nat.even_iff] at hs ⊢; omega
  have hdisj : ∀ b : Fin (m + 2) → Bool,
      #(univ.filter fun r ↦ b r = true) + #(univ.filter fun r ↦ b r = false) = m + 2 := fun b ↦ by
    simpa [Bool.not_eq_true, card_univ, Fintype.card_fin] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin (m + 2)))) (p := fun r ↦ b r = true)
  have h1 := hdisj (cycleCaseFirst hA).1; have h2 := hdisj (cycleCaseSecond hA).1
  have hc21 : #(univ.filter fun r : Fin (m + 2) ↦ (cycleCaseSecond hA).1 r = true) =
      #(univ.filter fun r : Fin (m + 2) ↦ (cycleCaseFirst hA).1 r = true) :=
    Int.ofNat.inj (sub_eq_zero.mp hdiff)
  rcases (cycleCase_goodOrientations hA).2.2 σ with rfl | rfl <;> omega

/-- **Lemma §8.1.2 (2), Closed-Curve Parity**: if `n = m + 2` is even and `π` is a nonnesting
full `(m + 2)`-cycle, the polygonal line closes (`polygonalAscentDiff π (m + 2) = 0`). -/
theorem polygonalAscentDiff_last_eq_zero_of_even {m : ℕ} (heven : Even (m + 2))
    {π : Equiv.Perm (Fin (m + 2))} (hπ : IsNonnestingCyclePerm π) :
    polygonalAscentDiff π (m + 2) = 0 := by
  cases m with
  | zero =>
    have hsw : π = Equiv.swap (0 : Fin 2) 1 := by
      have h0 := Fin.val_ne_of_ne (apply_ne_self_of_full_cycle hπ.2.1 (0 : Fin 2))
      have h1 := Fin.val_ne_of_ne (apply_ne_self_of_full_cycle hπ.2.1 (1 : Fin 2))
      ext x; fin_cases x <;> [have := (π 0).2; have := (π 1).2] <;>
        [change (π 0).1 = 1; change (π 1).1 = 0] <;>
        [change (π 0).1 ≠ 0 at h0; change (π 1).1 ≠ 1 at h1] <;> omega
    subst hsw
    simp [polygonalAscentDiff, pow_two]
  | succ m' =>
    obtain ⟨⟨A, σ⟩, ⟨hA, hperm⟩, _⟩ :=
      existsUnique_cyclePetrie_of_isNonnestingCyclePerm (Nat.succ_le_succ (Nat.zero_le m')) hπ
    dsimp only at hperm; subst hperm; let π' := cyclePermOfOrientation hA σ
    have hsum_asc : ∀ k : ℕ, polygonalAscentDiff π' k =
        ∑ r ∈ Finset.range k, if (π' ^ r) 0 < (π' ^ (r + 1)) 0 then (1 : ℤ) else -1 :=
      fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih => rw [polygonalAscentDiff, ih, Finset.sum_range_succ]
    rw [hsum_asc (m' + 1 + 2)]
    let f : Fin (m' + 1 + 2) → Fin (m' + 1 + 2) := fun k ↦
      (GoodOrientation.reverseCycle hA.isCycleEdgeSet σ).perm.symm ((π' ^ k.1) 0)
    have hf_bij : Function.Bijective f :=
      (GoodOrientation.reverseCycle hA.isCycleEdgeSet σ).perm.symm.bijective.comp
        (cycle_pow_bijective hπ.1 hπ.2.1).2.2
    have hstep_sign : ∀ k : Fin (m' + 1 + 2),
        (if (π' ^ k.1) 0 < (π' ^ (k.1 + 1)) 0 then (1 : ℤ) else -1) =
          if σ.1 (f k) = true then 1 else -1 := fun k ↦ by
      let r := f k
      have hhd : orientHead (petrieMatrixEndpoints A r) (σ.1 r) = (π' ^ k.1) 0 := by
        rw [← reverseCycle_perm_apply_eq_orientHead hA σ r]; exact Equiv.apply_symm_apply _ _
      have htl : orientTail (petrieMatrixEndpoints A r) (σ.1 r) = (π' ^ (k.1 + 1)) 0 := by
        rw [← cyclePermOfOrientation_orientHead hA σ r, hhd, pow_succ', Equiv.Perm.mul_apply]
      have hlt := hA.row_lt (Nat.succ_pos (m' + 1)) r
      cases hb : σ.1 r
      · simp [show ¬ (π' ^ k.1) 0 < (π' ^ (k.1 + 1)) 0 by
          rw [← hhd, ← htl, hb, orientHead_false, orientTail_false]; exact hlt.not_gt]
      · simp [show (π' ^ k.1) 0 < (π' ^ (k.1 + 1)) 0 by
          rw [← hhd, ← htl, hb, orientHead_true, orientTail_true]; exact hlt]
    have hfin : ∑ r ∈ Finset.range (m' + 1 + 2),
          (if (π' ^ r) 0 < (π' ^ (r + 1)) 0 then (1 : ℤ) else -1) =
        ∑ k : Fin (m' + 1 + 2), if σ.1 (f k) = true then (1 : ℤ) else -1 :=
      (Fin.sum_univ_eq_sum_range _ _).symm.trans (sum_congr rfl fun k _ ↦ hstep_sign k)
    rw [hfin, Fintype.sum_bijective f hf_bij _ (fun r ↦ if σ.1 r = true then (1 : ℤ) else -1)
      (fun _ ↦ rfl)]
    have hsplit : (∑ r : Fin (m' + 1 + 2), if σ.1 r = true then (1 : ℤ) else -1) =
        (#(univ.filter fun r : Fin (m' + 1 + 2) ↦ σ.1 r = true) : ℤ) -
          (#(univ.filter fun r : Fin (m' + 1 + 2) ↦ σ.1 r = false) : ℤ) := by
      have hsum1 : ∑ r : Fin (m' + 1 + 2), (if σ.1 r = true then (1 : ℤ) else -1) =
          ∑ r : Fin (m' + 1 + 2), ((if σ.1 r = true then (1 : ℤ) else 0) -
            if σ.1 r = false then (1 : ℤ) else 0) :=
        sum_congr rfl fun r _ ↦ by cases σ.1 r <;> simp
      rw [hsum1, sum_sub_distrib, ← sum_filter, ← sum_filter]; simp [sum_const]
    rw [hsplit, sum_orientSign_eq_zero_of_isCyclePetrie_even heven hA σ, sub_self]

/-- **Lemma §8.1.2 (2), Endpoint Equality**: for even `n = m + 2` and any nonnesting full
`(m + 2)`-cycle `π`, the terminal vertex `polygonalVertex π (m + 2)` returns to `(0, 0)`. -/
theorem polygonalVertex_last_eq_zero_of_even {m : ℕ} (heven : Even (m + 2))
    {π : Equiv.Perm (Fin (m + 2))} (hπ : IsNonnestingCyclePerm π) :
    polygonalVertex π (m + 2) = (0, 0) := by
  have hp1 := (cycle_pow_bijective hπ.1 hπ.2.1).2.1
  have hx : (π ^ (m + 2)) (0 : Fin (m + 2)) = 0 := by
    change (π ^ (m + 2)) 0 = (1 : Equiv.Perm (Fin (m + 2))) 0; rw [hp1]
  rw [polygonalVertex, hx, Fin.val_zero, Nat.cast_zero,
    polygonalAscentDiff_last_eq_zero_of_even heven hπ]

/-- The **endpoint monotonicity property (§8.1.2)**: the `y`-coordinates of the polygonal line
vertices `polygonalVertex π k` (`k ≤ n`) are weakly increasing along with their `x`-coordinates. -/
def IsPolygonalEndpointMonotone {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ k₁ ≤ n, ∀ k₂ ≤ n,
    (polygonalVertex π k₁).1 ≤ (polygonalVertex π k₂).1 →
    (polygonalVertex π k₁).2 ≤ (polygonalVertex π k₂).2

/-- Endpoint monotonicity predicate at even dimension `n = 2 * k + 2`. -/
def PolygonalEndpointMonotoneForEven (k : ℕ) : Prop :=
  ∀ π : Equiv.Perm (Fin (2 * k + 2)), IsNonnestingCyclePerm π → IsPolygonalEndpointMonotone π

/-- Unconditional verification of `PolygonalEndpointMonotoneForEven` for `n = 2` (`k = 0`). -/
theorem polygonalEndpointMonotoneForEven_zero : PolygonalEndpointMonotoneForEven 0 := by
  intro π hπ k₁ hk₁ k₂ hk₂ hle
  have hsw : π = Equiv.swap (0 : Fin 2) 1 := by
    have h0 := Fin.val_ne_of_ne (apply_ne_self_of_full_cycle hπ.2.1 (0 : Fin 2))
    have h1 := Fin.val_ne_of_ne (apply_ne_self_of_full_cycle hπ.2.1 (1 : Fin 2))
    ext x; fin_cases x <;> [have := (π 0).2; have := (π 1).2] <;>
      [change (π 0).1 = 1; change (π 1).1 = 0] <;>
      [change (π 0).1 ≠ 0 at h0; change (π 1).1 ≠ 1 at h1] <;> omega
  subst hsw
  have hvals : ∀ k ≤ 2, polygonalVertex (Equiv.swap (0 : Fin 2) 1) k =
      if k = 1 then (1, 1) else (0, 0) := fun k hk ↦ by
    interval_cases k <;> simp [polygonalVertex, polygonalAscentDiff, pow_two]
  rw [hvals k₁ hk₁, hvals k₂ hk₂] at hle ⊢; split_ifs at hle ⊢ <;> omega

/-- Unconditional verification of `PolygonalEndpointMonotoneForEven` for `n = 4` (`k = 1`). -/
theorem polygonalEndpointMonotoneForEven_one : PolygonalEndpointMonotoneForEven 1 := by
  intro π hπ k₁ hk₁ k₂ hk₂ hle
  have hcyc : π = c[(0 : Fin 4), 1, 3, 2] ∨ π = c[(0 : Fin 4), 2, 3, 1] := by
    obtain ⟨hc, hs, hn⟩ := hπ
    have hok : ∀ σ : Equiv.Perm (Fin 4),
        (∀ u, σ u ≠ u) → (∀ u, σ (σ u) ≠ u) → σ ^ 2 ≠ 1 → IsNonnestingPerm σ →
        σ = c[(0 : Fin 4), 1, 3, 2] ∨ σ = c[(0 : Fin 4), 2, 3, 1] := by decide
    exact hok π (apply_ne_self_of_full_cycle hs)
      (apply_apply_ne_self_of_one_le (by omega : 1 ≤ 2) hc hs)
      (fun h ↦ by
        have hd := orderOf_dvd_iff_pow_eq_one.mpr h
        rw [(cycle_pow_bijective hc hs).1] at hd; norm_num at hd) hn
  have hv₁ : ∀ k ≤ 4, polygonalVertex (c[(0 : Fin 4), 1, 3, 2]) k =
      if k = 0 then (0, 0) else if k = 1 then (1, 1) else if k = 2 then (3, 2)
      else if k = 3 then (2, 1) else (0, 0) := fun k hk ↦ by interval_cases k <;> decide
  have hv₂ : ∀ k ≤ 4, polygonalVertex (c[(0 : Fin 4), 2, 3, 1]) k =
      if k = 0 then (0, 0) else if k = 1 then (2, 1) else if k = 2 then (3, 2)
      else if k = 3 then (1, 1) else (0, 0) := fun k hk ↦ by interval_cases k <;> decide
  rcases hcyc with rfl | rfl <;>
    [rw [hv₁ k₁ hk₁, hv₁ k₂ hk₂] at hle ⊢; rw [hv₂ k₁ hk₁, hv₂ k₂ hk₂] at hle ⊢] <;>
    split_ifs at hle ⊢ <;> omega

/-- **Odd Sharpness (`n = 3`)**: at odd dimension `n = 3`, `PolygonalEndpointMonotone` fails for a
nonnesting full `3`-cycle because the terminal return vertex at `k = 3` sits at `x = 0` with
nonzero height `y ≠ 0`. -/
theorem exists_odd_not_polygonalEndpointMonotone :
    ∃ π : Equiv.Perm (Fin 3), IsNonnestingCyclePerm π ∧ ¬ IsPolygonalEndpointMonotone π := by
  let π : Equiv.Perm (Fin 3) := [(0 : Fin 3), 1, 2].formPerm
  have hcyc : π.IsCycle := List.isCycle_formPerm (by decide) (by decide)
  have hsupp : π.support = Finset.univ := by
    rw [List.support_formPerm_of_nodup [(0 : Fin 3), 1, 2] (by decide) (by decide)]; decide
  refine ⟨π, ⟨hcyc, hsupp, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide⟩, fun hm ↦ ?_⟩
  have h0 : polygonalVertex π 0 = (0, 0) := by simp [polygonalVertex, polygonalAscentDiff]
  have h3 : polygonalVertex π 3 = (0, 1) := by decide
  have hle := hm 3 le_rfl 0 (by omega) (by rw [h3, h0]); rw [h3, h0] at hle; omega

end PolygonalLine

end Papers.arxiv_2509_16872
