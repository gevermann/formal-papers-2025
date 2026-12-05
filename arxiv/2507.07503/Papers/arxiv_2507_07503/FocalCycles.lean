module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Gorazd, "Cocompact unfolding trees",
   arXiv:2507.07503, https://arxiv.org/abs/2507.07503. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.GraphAlgebra.HereditaryIdeal
public import PaperLib.GroupTheory.GeometricGroupTheory.HalfTreeDensity
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Papers.arxiv_2507_07503.ActualLabelling

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Focal Unfolding Cycles, Half-Tree Strong Connectivity, and Actual Labellings

Section 3B (`main.tex` lines 1059–1290, `\label{ch2-lem6}`–`\label{ch2-lem10}`) of Roman Gorazd's
*Cocompact unfolding trees* (`arXiv:2507.07503`) under standard Lean axioms:
actual labellings & cyclic-shift re-rooting (`actualLabellingFocalCycleQuiver`,
`treeRerootFocalCycleEquiv`, `focalCycleTypoK1_no_actualLabelling`), complement strong connectivity
away from focal cycles (`isStronglyConnected_complRoot_of_not_focalCycle`), periodic /
full-of-ones sequences, folded quotients, and non-redundancy (`IsPeriodicSeq`, `IsFullOfOnes`,
`IsCyclicallyFullOfOnes`, `FoldedCycleQuiver`, `focalCycle_oneTwoOne_not_fullOfOnes_and_reducible`,
`isNonRedundant_focalCycleQuiver_of_not_cyclicallyFullOfOnes`,
`exists_circular_necQuotient_of_isFullOfOnes`), and minimal-period reduction / actual labellings
(`exists_nonPeriodic_focalCycle_necQuotient`, `hasActualLabelling_of_unfolding_equiv_focalCycle`).

## Formalization notes
1. `main.tex` line 1068 prints root-to-$v_1$ multiplicity $k_1$ instead of $k_0$ (cf. Fig. 1,
   line 1097); $(2, 3, 4)$ with $k_1$ fails (`focalCycleTypoK1_no_actualLabelling`).
-/

public section
namespace Papers.arxiv_2507_07503
universe u u' v v' w

/-! ### 1. Outgoing Stars and Actual Labellings of Focal Unfolding Cycles -/

section FocalCycleLabelling
private def iteTargetEquiv {P : Prop} [Decidable P] (hP : P) (α : Type) :
    (if P then α else Empty) ≃ α := Equiv.cast (by simp [hP])
private def elimIteEmpty {P : Prop} [Decidable P] {α : Type} {β : Sort*} (hP : ¬ P)
    (a : if P then α else Empty) : β := Empty.elim (Equiv.cast (by simp [hP]) a)
private lemma fin_zero_sub_one_eq {N : ℕ} (hN : 1 ≤ N) [NeZero N] :
    (0 : Fin N) - 1 = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by
  ext; rcases eq_or_lt_of_le hN with rfl | hN2; · simp
  change ((N - (1 % N)) + 0) % N = N - 1
  rw [Nat.mod_eq_of_lt hN2, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
private lemma outTargetMultiset_of_starEquiv_fin {V : Type*} [Quiver V] (u : V)
    [Finite (Quiver.Star u)] {m : ℕ} (e : Quiver.Star u ≃ Fin m) (a : V)
    (ha : ∀ x : Fin m, (e.symm x).1 = a) : outTargetMultiset u = Multiset.replicate m a := by
  let _ := Fintype.ofFinite (Quiver.Star u)
  rw [outTargetMultiset_eq_univ_map, (by ext; simp :
    (Finset.univ : Finset (Quiver.Star u)) = (Finset.univ : Finset (Fin m)).map e.symm.toEmbedding),
    Finset.map_val, Multiset.map_map, Multiset.eq_replicate]
  exact ⟨by simp, fun x hx ↦ by obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; exact ha y⟩
private lemma outTargetMultiset_of_starEquiv_sum_unit {V : Type*} [Quiver V] (u : V)
    [Finite (Quiver.Star u)] {m : ℕ} (e : Quiver.Star u ≃ Fin m ⊕ Unit) (a b : V)
    (ha : ∀ x : Fin m, (e.symm (Sum.inl x)).1 = a) (hb : (e.symm (Sum.inr ())).1 = b) :
    outTargetMultiset u = Multiset.replicate m a + {b} := by
  let _ := Fintype.ofFinite (Quiver.Star u)
  rw [outTargetMultiset_eq_univ_map, (by ext; simp : (Finset.univ : Finset (Quiver.Star u)) =
    (Finset.univ : Finset (Fin m ⊕ Unit)).map e.symm.toEmbedding), Finset.map_val, Multiset.map_map,
    ← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.map_disjSum]
  refine congrArg₂ (· + ·) (Multiset.eq_replicate.mpr ⟨by simp, fun x hx ↦ ?_⟩) (congrArg ({·}) hb)
  obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; exact ha y
private def focalStarRootEquiv {N : ℕ} (hN : 1 ≤ N) [NeZero N] (k : Fin N → ℕ) :
    Quiver.Star (Quiver.FocalCycleQuiver.root (hN := hN) (k := k)) ≃
      Fin (k (Fin.ofNat N 0)) ⊕ Unit where
  toFun := fun ⟨w, e⟩ ↦ Quiver.FocalCycleQuiver.casesOn' w
    (fun e₀ : Quiver.FocalCycleQuiver.root (hN := hN) (k := k) ⟶ .root ↦ Empty.elim e₀)
    (fun j ej ↦ if hj : j = Fin.ofNat N 1 then
      .inl (iteTargetEquiv hj _ ej) else elimIteEmpty hj ej)
    (fun j ej ↦ if hj : j = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ then
      .inr (iteTargetEquiv hj Unit ej) else elimIteEmpty hj ej) e
  invFun | .inl a => ⟨.inner (Fin.ofNat N 1), (iteTargetEquiv rfl _).symm a⟩
         | .inr () => ⟨.outer ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩,
             (iteTargetEquiv rfl Unit).symm ()⟩
  left_inv := by
    rintro ⟨w, e⟩; induction w using Quiver.FocalCycleQuiver.casesOn' with
    | root => exact Empty.elim e
    | inner j =>
      dsimp only [Quiver.FocalCycleQuiver.casesOn'_inner]; by_cases hj : j = Fin.ofNat N 1
      · subst hj; simp only [↓reduceDIte]; exact congrArg _ (Equiv.symm_apply_apply _ e)
      · exact elimIteEmpty hj e
    | outer j =>
      dsimp only [Quiver.FocalCycleQuiver.casesOn'_outer]
      by_cases hj : j = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
      · subst hj; simp only [↓reduceDIte]
        exact congrArg _ (Equiv.symm_apply_apply (iteTargetEquiv rfl Unit) e)
      · exact elimIteEmpty hj e
  right_inv := by rintro (_ | ⟨⟩) <;> simp [iteTargetEquiv]
private def focalStarInnerEquiv {N : ℕ} (hN : 1 ≤ N) [NeZero N] (k : Fin N → ℕ) (i : Fin N) :
    Quiver.Star (Quiver.FocalCycleQuiver.inner (hN := hN) (k := k) i) ≃ Fin (k i) where
  toFun := fun ⟨w, e⟩ ↦ Quiver.FocalCycleQuiver.casesOn' w
    (fun e₀ : Quiver.FocalCycleQuiver.inner (hN := hN) (k := k) i ⟶ .root ↦ Empty.elim e₀)
    (fun j ej ↦ if hj : j = i + 1 then iteTargetEquiv hj _ ej else elimIteEmpty hj ej)
    (fun _ (ej : Quiver.FocalCycleQuiver.inner (hN := hN) (k := k) i ⟶ .outer _) ↦
      Empty.elim ej) e
  invFun a := ⟨.inner (i + 1), (iteTargetEquiv rfl _).symm a⟩
  left_inv := by
    rintro ⟨w, e⟩; induction w using Quiver.FocalCycleQuiver.casesOn' with
    | root | outer _ => exact Empty.elim e
    | inner j =>
      dsimp only [Quiver.FocalCycleQuiver.casesOn'_inner]; by_cases hj : j = i + 1
      · subst hj; simp only [↓reduceDIte]; exact congrArg _ (Equiv.symm_apply_apply _ e)
      · exact elimIteEmpty hj e
  right_inv _ := by simp [iteTargetEquiv]
private def focalStarOuterEquiv {N : ℕ} (hN : 1 ≤ N) [NeZero N] (k : Fin N → ℕ) (i : Fin N) :
    Quiver.Star (Quiver.FocalCycleQuiver.outer (hN := hN) (k := k) i) ≃
      Fin (k i - 1) ⊕ Unit where
  toFun := fun ⟨w, e⟩ ↦ Quiver.FocalCycleQuiver.casesOn' w
    (fun e₀ : Quiver.FocalCycleQuiver.outer (hN := hN) (k := k) i ⟶ .root ↦ Empty.elim e₀)
    (fun j ej ↦ if hj : j = i + 1 then .inl (iteTargetEquiv hj _ ej) else elimIteEmpty hj ej)
    (fun j ej ↦ if hj : j = i - 1 then .inr (iteTargetEquiv hj Unit ej) else elimIteEmpty hj ej) e
  invFun | .inl a => ⟨.inner (i + 1), (iteTargetEquiv rfl _).symm a⟩
         | .inr () => ⟨.outer (i - 1), (iteTargetEquiv rfl Unit).symm ()⟩
  left_inv := by
    rintro ⟨w, e⟩; induction w using Quiver.FocalCycleQuiver.casesOn' with
    | root => exact Empty.elim e
    | inner j =>
      dsimp only [Quiver.FocalCycleQuiver.casesOn'_inner]; by_cases hj : j = i + 1
      · subst hj; simp only [↓reduceDIte]; exact congrArg _ (Equiv.symm_apply_apply _ e)
      · exact elimIteEmpty hj e
    | outer j =>
      dsimp only [Quiver.FocalCycleQuiver.casesOn'_outer]; by_cases hj : j = i - 1
      · subst hj; simp only [↓reduceDIte]
        exact congrArg _ (Equiv.symm_apply_apply (iteTargetEquiv rfl Unit) e)
      · exact elimIteEmpty hj e
  right_inv := by rintro (_ | ⟨⟩) <;> simp [iteTargetEquiv]
/-- The root vertex of `Quiver.FocalCycleQuiver hN k` has no incoming arrows. -/
theorem isEmpty_hom_focalCycleRoot {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (u : Quiver.FocalCycleQuiver hN k) : IsEmpty (u ⟶ Quiver.FocalCycleQuiver.root) := by
  induction u using Quiver.FocalCycleQuiver.casesOn' <;> exact inferInstanceAs (IsEmpty Empty)
/-- When `∀ i, 1 ≤ k i`, `Quiver.FocalCycleQuiver hN k` is a rooted graph at `.root`. -/
theorem isRootedGraph_focalCycleQuiver {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (hk : ∀ i : Fin N, 1 ≤ k i) :
    Quiver.IsRootedGraph (Quiver.FocalCycleQuiver hN k) Quiver.FocalCycleQuiver.root := by
  have : NeZero N := ⟨by omega⟩
  have hsucc (m : ℕ) : Fin.ofNat N (m + 1) = Fin.ofNat N m + 1 :=
    Fin.ext (by simp [Fin.add_def, Nat.add_mod])
  have h_in (m : ℕ) : Nonempty (Quiver.Path (Quiver.FocalCycleQuiver.root (hN := hN) (k := k))
      (.inner (Fin.ofNat N 1 + Fin.ofNat N m))) := by
    induction m with
    | zero => simpa using (⟨Quiver.Path.nil.cons ((focalStarRootEquiv hN k).symm
        (.inl ⟨0, hk _⟩)).2⟩ :
          Nonempty (Quiver.Path _ (Quiver.FocalCycleQuiver.inner (Fin.ofNat N 1))))
    | succ m ih => exact ⟨(by rw [hsucc m, ← add_assoc] :
        Fin.ofNat N 1 + Fin.ofNat N (m + 1) = (Fin.ofNat N 1 + Fin.ofNat N m) + 1) ▸
        ih.some.cons ((focalStarInnerEquiv hN k _).symm ⟨0, hk _⟩).2⟩
  have h_out (m : ℕ) : Nonempty (Quiver.Path (Quiver.FocalCycleQuiver.root (hN := hN) (k := k))
      (.outer ((0 : Fin N) - 1 - Fin.ofNat N m))) := by
    induction m with
    | zero => simpa [(fin_zero_sub_one_eq hN).symm] using (⟨Quiver.Path.nil.cons
        ((focalStarRootEquiv hN k).symm (.inr ())).2⟩ :
          Nonempty (Quiver.Path _ (Quiver.FocalCycleQuiver.outer ⟨N - 1, _⟩)))
    | succ m ih => exact ⟨(by rw [hsucc m, sub_add_eq_sub_sub] :
        (0 : Fin N) - 1 - Fin.ofNat N (m + 1) = ((0 : Fin N) - 1 - Fin.ofNat N m) - 1) ▸
        ih.some.cons ((focalStarOuterEquiv hN k _).symm (.inr ())).2⟩
  exact fun w ↦ Quiver.FocalCycleQuiver.casesOn' w ⟨.nil⟩
    (fun j ↦ (by simp : Fin.ofNat N 1 + Fin.ofNat N (j - Fin.ofNat N 1).val = j) ▸
      (h_in (j - Fin.ofNat N 1).val))
    (fun j ↦ (by simp : (0 : Fin N) - 1 - Fin.ofNat N ((0 : Fin N) - 1 - j).val = j) ▸
      (h_out ((0 : Fin N) - 1 - j).val))
/-- When `∀ i, 1 ≤ k i`, `Quiver.FocalCycleQuiver hN k` has no sinks. -/
theorem hasNoSinks_focalCycleQuiver {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (hk : ∀ i : Fin N, 1 ≤ k i) : Quiver.HasNoSinks (Quiver.FocalCycleQuiver hN k) :=
  (Quiver.hasNoSinks_iff_nonempty_star _).mpr fun v ↦ by
    have : NeZero N := ⟨by omega⟩; exact Quiver.FocalCycleQuiver.casesOn' v
      ⟨(focalStarRootEquiv hN k).symm (.inr ())⟩
      (fun i ↦ ⟨(focalStarInnerEquiv hN k i).symm ⟨0, hk i⟩⟩)
      (fun i ↦ ⟨(focalStarOuterEquiv hN k i).symm (.inr ())⟩)
private def focalLabel {N : ℕ} (hN : 1 ≤ N) [NeZero N] (k : Fin N → ℕ)
    (v : Quiver.FocalCycleQuiver hN k) : Fin N :=
  Quiver.FocalCycleQuiver.casesOn' v (Fin.ofNat N 0) (fun i ↦ i) (fun i ↦ i)
private def focalPrevLabel {N : ℕ} (hN : 1 ≤ N) [NeZero N] (k : Fin N → ℕ) :
    { v : Quiver.FocalCycleQuiver hN k // v ≠ Quiver.FocalCycleQuiver.root } → Fin N
  | ⟨v, hv⟩ => Quiver.FocalCycleQuiver.casesOn' (motive := fun x ↦ x ≠ .root → Fin N) v
      (fun h ↦ (h rfl).elim) (fun i _ ↦ i - 1) (fun i _ ↦ i + 1) hv
/-- Canonical actual labelling on `Quiver.FocalCycleQuiver hN k` over `Fin N` when
`∀ i, 1 ≤ k i`, with `label .root = 0`, `label (.inner i) = label (.outer i) = i`, and
`multiset i = Multiset.replicate (k i) (i + 1) + {i - 1}`. -/
noncomputable def actualLabellingFocalCycleQuiver {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (hk : ∀ i : Fin N, 1 ≤ k i) :
    ActualLabelling (Quiver.FocalCycleQuiver hN k) Quiver.FocalCycleQuiver.root (Fin N) :=
  have : NeZero N := ⟨by omega⟩
  { no_incoming_root := isEmpty_hom_focalCycleRoot hN k
    label := focalLabel hN k, prevLabel := focalPrevLabel hN k
    multiset := fun i ↦ Multiset.replicate (k i) (i + 1) + {i - 1}
    out_add_prev := fun ⟨v, hv⟩ ↦ by
      induction v using Quiver.FocalCycleQuiver.casesOn' with
      | root => exact (hv rfl).elim
      | inner i =>
        rw [outTargetMultiset_of_starEquiv_fin _ (focalStarInnerEquiv hN k i)
          (Quiver.FocalCycleQuiver.inner (hN := hN) (k := k) (i + 1)) fun _ ↦ rfl,
          Multiset.map_replicate]; rfl
      | outer i =>
        rw [outTargetMultiset_of_starEquiv_sum_unit _ (focalStarOuterEquiv hN k i)
          (Quiver.FocalCycleQuiver.inner (hN := hN) (k := k) (i + 1))
          (Quiver.FocalCycleQuiver.outer (i - 1)) (fun _ ↦ rfl) rfl,
          Multiset.map_add, Multiset.map_replicate, Multiset.map_singleton]
        change Multiset.replicate (k i - 1) (i + 1) + {i - 1} + {i + 1} =
          Multiset.replicate (k i) (i + 1) + {i - 1}
        rw [add_right_comm, (by conv_rhs => rw [← Nat.sub_add_cancel (hk i),
          Multiset.replicate_succ, ← Multiset.singleton_add, add_comm] :
          Multiset.replicate (k i - 1) (i + 1) + {i + 1} = Multiset.replicate (k i) (i + 1))]
    incoming_eq := fun {u} ⟨v, hv⟩ e ↦ by
      have step {P : Prop} [Decidable P] {α : Type}
          (hP : P → focalLabel hN k u = focalPrevLabel hN k ⟨v, hv⟩)
          (x : if P then α else Empty) := if h : P then hP h else elimIteEmpty h x
      induction u using Quiver.FocalCycleQuiver.casesOn' <;>
        induction v using Quiver.FocalCycleQuiver.casesOn' <;> try exact Empty.elim e
      · exact step (fun hj ↦ by subst hj; change (0 : Fin N) = (1 : Fin N) - 1; abel) e
      · exact step (fun hj ↦ by
          subst hj; change (0 : Fin N) = ⟨N - 1, _⟩ + 1; rw [← fin_zero_sub_one_eq hN]; abel) e
      · exact step (fun hj ↦ by subst hj; change _ = (_ + 1) - 1; abel) e
      · exact step (fun hj ↦ by subst hj; change _ = (_ + 1) - 1; abel) e
      · exact step (fun hj ↦ by subst hj; change _ = (_ - 1) + 1; abel) e
    root_multiset := by
      rw [outTargetMultiset_of_starEquiv_sum_unit _ (focalStarRootEquiv hN k)
        (Quiver.FocalCycleQuiver.inner (hN := hN) (k := k) (Fin.ofNat N 1))
        (Quiver.FocalCycleQuiver.outer ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩)
        (fun _ ↦ rfl) rfl, Multiset.map_add, Multiset.map_replicate, Multiset.map_singleton]
      change Multiset.replicate (k (Fin.ofNat N 0)) (Fin.ofNat N 1) + {⟨N - 1, _⟩} =
        Multiset.replicate (k (Fin.ofNat N 0)) (Fin.ofNat N 0 + 1) + {Fin.ofNat N 0 - 1}
      rw [show Fin.ofNat N 0 = (0 : Fin N) from rfl,
        show Fin.ofNat N 1 = (0 : Fin N) + 1 from (zero_add 1).symm, fin_zero_sub_one_eq hN] }
/-- Root label of `actualLabellingFocalCycleQuiver`. -/
@[simp] theorem actualLabellingFocalCycleQuiver_label_root {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (hk : ∀ i : Fin N, 1 ≤ k i) :
    (actualLabellingFocalCycleQuiver hN k hk).label Quiver.FocalCycleQuiver.root = ⟨0, hN⟩ :=
  Fin.ext (Nat.zero_mod N)
/-- Inner-vertex label of `actualLabellingFocalCycleQuiver`. -/
@[simp] theorem actualLabellingFocalCycleQuiver_label_inner {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (hk : ∀ i : Fin N, 1 ≤ k i) (i : Fin N) :
    (actualLabellingFocalCycleQuiver hN k hk).label (.inner i) = i := by rfl
/-- Outer-vertex label of `actualLabellingFocalCycleQuiver`. -/
@[simp] theorem actualLabellingFocalCycleQuiver_label_outer {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (hk : ∀ i : Fin N, 1 ≤ k i) (i : Fin N) :
    (actualLabellingFocalCycleQuiver hN k hk).label (.outer i) = i := by rfl
/-- Every focal unfolding cycle quiver with `∀ i, 1 ≤ k i` admits an actual labelling. -/
theorem hasActualLabelling_focalCycleQuiver {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (hk : ∀ i : Fin N, 1 ≤ k i) :
    HasActualLabelling (Quiver.FocalCycleQuiver hN k) Quiver.FocalCycleQuiver.root :=
  hasActualLabelling_of_nonempty (actualLabellingFocalCycleQuiver hN k hk)
/-- The unfolding tree of any focal unfolding cycle quiver (`∀ i, 1 ≤ k i`) is cocompact. -/
theorem isCocompactRootedTree_focalCycleQuiver {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (hk : ∀ i : Fin N, 1 ≤ k i) : IsCocompactRootedTree
      (Quiver.UnfoldingVertex (Quiver.FocalCycleQuiver.root (hN := hN) (k := k)))
      (isDirectedTree_unfoldingVertex _) :=
  isCocompactRootedTree_unfolding_of_hasActualLabelling
    (hasActualLabelling_focalCycleQuiver hN k hk)
/-- Variant of `Quiver.FocalCycleQuiver` using root-to-`v₁` multiplicity `k (Fin.ofNat N 1)`
in place of `k (Fin.ofNat N 0)`. -/
@[expose] def FocalCycleTypoQuiver {N : ℕ} (_hN : 1 ≤ N) (_k : Fin N → ℕ) : Type :=
  Quiver.FocalCycleVertex N
namespace FocalCycleTypoQuiver
/-- Root vertex of `FocalCycleTypoQuiver hN k`. -/
@[expose] def root {N : ℕ} {hN : 1 ≤ N} {k : Fin N → ℕ} :
    FocalCycleTypoQuiver hN k := Quiver.FocalCycleVertex.root
/-- Inner-cycle vertex `i` of `FocalCycleTypoQuiver hN k`. -/
@[expose] def inner {N : ℕ} {hN : 1 ≤ N} {k : Fin N → ℕ} (i : Fin N) :
    FocalCycleTypoQuiver hN k := Quiver.FocalCycleVertex.inner i
/-- Outer-cycle vertex `i` of `FocalCycleTypoQuiver hN k`. -/
@[expose] def outer {N : ℕ} {hN : 1 ≤ N} {k : Fin N → ℕ} (i : Fin N) :
    FocalCycleTypoQuiver hN k := Quiver.FocalCycleVertex.outer i
/-- `Fintype` instance on `FocalCycleTypoQuiver hN k`. -/
instance instFintype {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) : Fintype (FocalCycleTypoQuiver hN k) :=
  inferInstanceAs (Fintype (Quiver.FocalCycleVertex N))
/-- Arrow type family for `FocalCycleTypoQuiver hN k` using `k (Fin.ofNat N 1)` at `.root`. -/
@[expose] def Hom {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (a b : Quiver.FocalCycleVertex N) : Type :=
  have : NeZero N := ⟨by omega⟩
  match a, b with
  | .inner i, .inner j => if j = i + 1 then Fin (k i) else Empty
  | .outer i, .inner j => if j = i + 1 then Fin (k i - 1) else Empty
  | .outer i, .outer j => if j = i - 1 then Unit else Empty
  | .root, .inner j => if j = Fin.ofNat N 1 then Fin (k (Fin.ofNat N 1)) else Empty
  | .root, .outer j => if j = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ then Unit else Empty
  | _, _ => Empty
/-- Quiver instance on `FocalCycleTypoQuiver hN k`. -/
instance instQuiver {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) : Quiver (FocalCycleTypoQuiver hN k) where
  Hom := Hom hN k
/-- `Fintype` instance on hom-types of `FocalCycleTypoQuiver hN k`. -/
instance instFintypeHom {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (a b : FocalCycleTypoQuiver hN k) : Fintype (a ⟶ b) := by
  cases a <;> cases b <;> dsimp [Quiver.Hom, Hom] <;> (try split_ifs) <;> infer_instance
end FocalCycleTypoQuiver
/-- Counterexample for the `k_1` root-multiplicity typo on `(k_0, k_1, k_2) = (2, 3, 4)`:
giving `.root` `k_1 = 3` arrows to `.inner 1` and `1` arrow to `.outer 2` yields a finite,
sinkless, rooted quiver with `k_0 > 1` and no incoming root arrows admitting no actual labelling. -/
theorem focalCycleTypoK1_no_actualLabelling :
    let hN : 1 ≤ 3 := by omega
    let k : Fin 3 → ℕ := ![2, 3, 4]
    1 < k 0 ∧ Quiver.IsRootedGraph (FocalCycleTypoQuiver hN k) .root ∧
      Quiver.HasNoSinks (FocalCycleTypoQuiver hN k) ∧
      (∀ u : FocalCycleTypoQuiver hN k, IsEmpty (u ⟶ .root)) ∧
      ¬ HasActualLabelling (FocalCycleTypoQuiver hN k) .root := by
  intro hN k; let G := FocalCycleTypoQuiver hN k
  let er1 : (FocalCycleTypoQuiver.root : G) ⟶ .inner 1 := (0 : Fin 3)
  let er2 : (FocalCycleTypoQuiver.root : G) ⟶ .outer 2 := ()
  let ei0 : (FocalCycleTypoQuiver.inner 0 : G) ⟶ .inner 1 := (0 : Fin 2)
  let ei1 : (FocalCycleTypoQuiver.inner 1 : G) ⟶ .inner 2 := (0 : Fin 3)
  let ei2 : (FocalCycleTypoQuiver.inner 2 : G) ⟶ .inner 0 := (0 : Fin 4)
  let eo2 : (FocalCycleTypoQuiver.outer 2 : G) ⟶ .outer 1 := ()
  let eo1 : (FocalCycleTypoQuiver.outer 1 : G) ⟶ .outer 0 := ()
  let eo0 : (FocalCycleTypoQuiver.outer 0 : G) ⟶ .outer 2 := ()
  refine ⟨by decide, ?_, ?_, fun | .root | .inner _ | .outer _ => inferInstanceAs (IsEmpty Empty),
    fun ⟨_, _, ⟨L⟩⟩ ↦ ?_⟩
  · rintro (_ | i | i); · exact ⟨.nil⟩
    · fin_cases i; exacts [⟨((Quiver.Path.nil.cons er1).cons ei1).cons ei2⟩,
        ⟨Quiver.Path.nil.cons er1⟩, ⟨(Quiver.Path.nil.cons er1).cons ei1⟩]
    · fin_cases i; exacts [⟨((Quiver.Path.nil.cons er2).cons eo2).cons eo1⟩,
        ⟨(Quiver.Path.nil.cons er2).cons eo2⟩, ⟨Quiver.Path.nil.cons er2⟩]
  · refine (Quiver.hasNoSinks_iff_nonempty_star _).mpr ?_
    rintro (_ | i | i); · exact ⟨⟨.inner 1, er1⟩⟩
    · fin_cases i; exacts [⟨⟨.inner 1, ei0⟩⟩, ⟨⟨.inner 2, ei1⟩⟩, ⟨⟨.inner 0, ei2⟩⟩]
    · fin_cases i; exacts [⟨⟨.outer 2, eo0⟩⟩, ⟨⟨.outer 0, eo1⟩⟩, ⟨⟨.outer 1, eo2⟩⟩]
  · have hlbl : L.label .root = L.label (.inner 0) :=
      (L.incoming_eq ⟨.inner 1, nofun⟩ er1).trans (L.incoming_eq ⟨.inner 1, nofun⟩ ei0).symm
    have hcr : Nat.card (Quiver.Star (FocalCycleTypoQuiver.root : G)) = 4 :=
      Nat.card_eq_fintype_card.trans <| Fintype.card_congr
        ({ toFun := fun
             | ⟨.root, e⟩ | ⟨.inner 0, e⟩ | ⟨.inner 2, e⟩ | ⟨.outer 0, e⟩
             | ⟨.outer 1, e⟩ => Empty.elim e
             | ⟨.inner 1, a⟩ => .inl a | ⟨.outer 2, ()⟩ => .inr ()
           invFun := fun | .inl a => ⟨.inner 1, a⟩ | .inr () => ⟨.outer 2, ()⟩
           left_inv := fun ⟨v, e⟩ ↦ by
             rcases v with _ | i | i; · exact Empty.elim e
             · fin_cases i <;> first | exact Empty.elim e | rfl
             · fin_cases i <;> first | exact Empty.elim e | rfl
           right_inv := fun | .inl _ => rfl | .inr () => rfl } : _ ≃ Fin 3 ⊕ Unit)
    have hci : Nat.card (Quiver.Star (FocalCycleTypoQuiver.inner 0 : G)) = 2 :=
      Nat.card_eq_fintype_card.trans <| Fintype.card_congr
        ({ toFun := fun
             | ⟨.root, e⟩ | ⟨.inner 0, e⟩ | ⟨.inner 2, e⟩ | ⟨.outer _, e⟩ => Empty.elim e
             | ⟨.inner 1, a⟩ => a
           invFun := fun a ↦ ⟨.inner 1, a⟩
           left_inv := fun ⟨v, e⟩ ↦ by
             rcases v with _ | i | _; · exact Empty.elim e
             · fin_cases i <;> first | exact Empty.elim e | rfl
             · exact Empty.elim e
           right_inv _ := rfl } : _ ≃ Fin 2)
    have hm := (L.card_multiset_root.symm.trans (congrArg (fun x ↦ (L.multiset x).card) hlbl)).trans
      (L.card_multiset_nonroot ⟨.inner 0, nofun⟩)
    rw [hcr, hci] at hm; omega
private lemma target_ne_root_of_ne_unfoldingRoot' {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V} {X : Type w} [Finite X] (L : ActualLabelling V R X)
    {p : Quiver.UnfoldingVertex R} (hp : p ≠ Quiver.unfoldingRoot R) : p.target ≠ R := by
  rcases p with ⟨v, _ | @⟨b, _, _, e⟩⟩
  exacts [(hp rfl).elim, fun hR ↦ (L.no_incoming_root b).false (hR ▸ e)]
private noncomputable def unfoldingLabellingLocal {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V} {X : Type w} [Finite X] (L : ActualLabelling V R X) :
    ActualLabelling (Quiver.UnfoldingVertex R) (Quiver.unfoldingRoot R) X :=
  have hmap (p : Quiver.UnfoldingVertex R) :
      (outTargetMultiset p).map (fun q : Quiver.UnfoldingVertex R ↦ L.label q.target) =
        (outTargetMultiset p.target).map L.label :=
    outTargetMultiset_map_of_starEquiv (unfoldingStarEquiv p).symm
      (fun q : Quiver.UnfoldingVertex R ↦ L.label q.target) L.label fun _ ↦ rfl
  { no_incoming_root := (isDirectedTree_unfoldingVertex R).no_incoming_root
    label := fun p ↦ L.label p.target, multiset := L.multiset
    prevLabel := fun p ↦ L.prevLabel ⟨p.1.target, target_ne_root_of_ne_unfoldingRoot' L p.2⟩
    out_add_prev := fun p ↦ (congrArg (· + _) (hmap p.1)).trans
      (L.out_add_prev ⟨p.1.target, target_ne_root_of_ne_unfoldingRoot' L p.2⟩)
    incoming_eq := fun {_} p e ↦
      L.incoming_eq ⟨p.1.target, target_ne_root_of_ne_unfoldingRoot' L p.2⟩ e.down.arrow
    root_multiset := (hmap (Quiver.unfoldingRoot R)).trans L.root_multiset }
/-- Re-rooting the unfolding tree of `Quiver.FocalCycleQuiver hN k` at `q` yields a directed
tree isomorphic to the unfolding tree of the cyclically shifted focal cycle `j ↦ k (j + s)`. -/
noncomputable def treeRerootFocalCycleEquiv {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (hk : ∀ i : Fin N, 1 ≤ k i)
    (q : Quiver.UnfoldingVertex (Quiver.FocalCycleQuiver.root (hN := hN) (k := k))) :
    have : NeZero N := ⟨by omega⟩
    let s := (actualLabellingFocalCycleQuiver hN k hk).label q.target
    Quiver.RootedEquiv
      (TreeReroot (Quiver.UnfoldingVertex (Quiver.FocalCycleQuiver.root (hN := hN) (k := k)))
        (isDirectedTree_unfoldingVertex _) q)
      (treeRerootVertex (isDirectedTree_unfoldingVertex _) q q)
      (Quiver.UnfoldingVertex
        (Quiver.FocalCycleQuiver.root (hN := hN) (k := fun j ↦ k (j + s))))
      (Quiver.unfoldingRoot _) := by
  have : NeZero N := ⟨by omega⟩
  let L := actualLabellingFocalCycleQuiver hN k hk; let s : Fin N := L.label q.target
  let hTF := isDirectedTree_unfoldingVertex (Quiver.FocalCycleQuiver.root (hN := hN) (k := k))
  refine directedTreeEquivOfActualLabelling (isDirectedTree_treeReroot hTF q)
    (isDirectedTree_unfoldingVertex _)
    ((actualLabellingTreeReroot hTF (unfoldingLabellingLocal L) q).reindexEquiv (Equiv.subRight s))
    (unfoldingLabellingLocal
      (actualLabellingFocalCycleQuiver hN (fun j ↦ k (j + s)) (fun j ↦ hk (j + s))))
    (funext fun j ↦ ?_) (by
      change (Equiv.subRight s)
        ((actualLabellingTreeReroot hTF (unfoldingLabellingLocal L) q).label _) = _
      rw [actualLabellingTreeReroot_label]; exact sub_self s)
  change ((actualLabellingTreeReroot hTF (unfoldingLabellingLocal L) q).multiset
    ((Equiv.subRight s).symm j)).map (Equiv.subRight s) = _
  rw [actualLabellingTreeReroot_multiset]
  change (Multiset.replicate (k (j + s)) ((j + s) + 1) + {(j + s) - 1}).map (· - s) =
    Multiset.replicate (k (j + s)) (j + 1) + {j - 1}
  rw [Multiset.map_add, Multiset.map_replicate, Multiset.map_singleton,
    (by abel : (j + s) + 1 - s = j + 1), (by abel : (j + s) - 1 - s = j - 1)]
/-- `(Quiver.UnfoldingVertex R, Quiver.unfoldingRoot R)` is rooted-quiver isomorphic to a focal
cycle unfolding tree iff its underlying graph is isomorphic to some `SimpleGraph.focalCycleTree`. -/
theorem exists_unfolding_equiv_focalCycle_iff_exists_underlyingGraph_iso
    {V : Type u} [Quiver.{v} V] (R : V) :
    (∃ (N : ℕ) (hN : 1 ≤ N) (k : Fin N → ℕ), (∀ i, 1 ≤ k i) ∧
      Nonempty (Quiver.RootedEquiv (Quiver.UnfoldingVertex R) (Quiver.unfoldingRoot R)
        (Quiver.UnfoldingVertex (Quiver.FocalCycleQuiver.root (hN := hN) (k := k)))
        (Quiver.unfoldingRoot _))) ↔
      (∃ (N : ℕ) (hN : 1 ≤ N) (k : Fin N → ℕ), (∀ i, 1 ≤ k i) ∧
        Nonempty (Quiver.unfoldingUnderlyingGraph R ≃g SimpleGraph.focalCycleTree hN k)) := by
  refine ⟨fun ⟨N, hN, k, hk, ⟨e⟩⟩ ↦ ⟨N, hN, k, hk, ⟨(Quiver.unfoldingUnderlyingGraph_def R).symm ▸
      (SimpleGraph.focalCycleTree_def hN k).symm ▸ e.toEquiv.underlyingGraphIso⟩⟩,
    fun ⟨N, hN, k, hk, ⟨g⟩⟩ ↦ ?_⟩
  · have : NeZero N := ⟨by omega⟩
    let q := g (Quiver.unfoldingRoot R); let hTR := isDirectedTree_unfoldingVertex R
    let hTF :=
      isDirectedTree_unfoldingVertex (Quiver.FocalCycleQuiver.root (hN := hN) (k := k))
    let e₁ := directedTreeEquivOfUnderlyingGraphIso hTR (isDirectedTree_treeReroot hTF q)
      (((simpleGraphIsoOfEq (Quiver.unfoldingUnderlyingGraph_def R).symm).trans g).trans
        (simpleGraphIsoOfEq ((SimpleGraph.focalCycleTree_def hN k).trans
          (underlyingGraph_treeReroot _ hTF q).symm))) rfl
    let s := (actualLabellingFocalCycleQuiver hN k hk).label q.target
    exact ⟨N, hN, fun j ↦ k (j + s), fun j ↦ hk (j + s),
      ⟨e₁.trans (treeRerootFocalCycleEquiv hN k hk q)⟩⟩
end FocalCycleLabelling

/-! ### 2. Complement Strong Connectivity Away from Focal Unfolding Cycles -/

section ComplementStrongConnectivity
private def liftPathComplRoot {V : Type u} [Quiver.{v} V] {R : V}
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) :
    ∀ {a b : V} (ha : a ∉ ({R} : Set V)) (hb : b ∉ ({R} : Set V)),
      Quiver.Path a b → Quiver.Path (⟨a, ha⟩ : Quiver.ComplSubquiver ({R} : Set V)) ⟨b, hb⟩
  | _, _, _, _, .nil => .nil
  | _, _, ha, hb, .cons (b := c) p₀ e =>
    have hc : c ∉ ({R} : Set V) := match p₀ with
      | .nil => ha | .cons _ f => fun hR ↦ (hNoIn _).false (Set.mem_singleton_iff.mp hR ▸ f)
    (liftPathComplRoot hNoIn ha hc p₀).cons (Quiver.ComplSubquiver.ofHom hc hb e)
private lemma halfTree_unfolding_eq_prefix {V : Type u} [Quiver.{v} V] {R : V}
    (p₀ : Quiver.UnfoldingVertex R) {b : V} (e : p₀.target ⟶ b) :
    SimpleGraph.orientedHalfTree (Quiver.unfoldingUnderlyingGraph R) p₀ ⟨b, p₀.path.cons e⟩ =
      { z : Quiver.UnfoldingVertex R | UnfoldingPrefix ⟨b, p₀.path.cons e⟩ z } := by
  let T := Quiver.unfoldingUnderlyingGraph R
  let p : Quiver.UnfoldingVertex R := ⟨b, p₀.path.cons e⟩
  have hadj : T.Adj p₀ p := Quiver.unfoldingUnderlyingGraph_adj.mpr (Or.inl ⟨ULift.up ⟨e, rfl⟩⟩)
  have hstep {c w : V} (π₀ : Quiver.Path R c) (f : c ⟶ w) : T.Adj ⟨c, π₀⟩ ⟨w, π₀.cons f⟩ :=
    Quiver.unfoldingUnderlyingGraph_adj.mpr (Or.inl ⟨ULift.up ⟨f, rfl⟩⟩)
  have hlen {x y : Quiver.UnfoldingVertex R} (h : x = y) := congrArg (·.path.length) h
  have hroot_reach : ∀ q : Quiver.UnfoldingVertex R, q.path.length ≤ p₀.path.length →
      (T.deleteEdges {s(p₀, p)}).Reachable (Quiver.unfoldingRoot R) q := by
    rintro ⟨w, π⟩; induction π with
    | nil => exact fun _ ↦ .rfl
    | @cons c w π₀ f ih =>
      intro hlen₀; rw [Quiver.Path.length_cons] at hlen₀
      have hne : s((⟨c, π₀⟩ : Quiver.UnfoldingVertex R), ⟨w, π₀.cons f⟩) ≠ s(p₀, p) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
        · have hl := hlen ha; dsimp at hl; omega
        · have hl := hlen ha; dsimp [p] at hl; omega
      exact (ih (by change π₀.length ≤ _; omega)).trans
        (SimpleGraph.deleteEdges_adj.mpr ⟨hstep π₀ f, hne⟩).reachable
  have hnot_pre : ∀ z : Quiver.UnfoldingVertex R, ¬ UnfoldingPrefix p z →
      z ∈ SimpleGraph.orientedHalfTree T p p₀ := by
    rintro ⟨w, π⟩; induction π with
    | nil =>
      intro _; rw [SimpleGraph.mem_orientedHalfTree_iff, Sym2.eq_swap]
      exact (hroot_reach p₀ le_rfl).symm
    | @cons c w π₀ f ih =>
      intro hnp; have hnp' := mt (unfoldingPrefix_cons_iff p ⟨c, π₀⟩ f).mpr hnp; push Not at hnp'
      have hne : s((⟨c, π₀⟩ : Quiver.UnfoldingVertex R), ⟨w, π₀.cons f⟩) ≠ s(p, p₀) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨hp₁, hp₂⟩ | ⟨_, hp₂⟩
        · have hl₁ := hlen hp₁; have hl₂ := hlen hp₂; dsimp [p] at hl₁ hl₂; omega
        · exact hnp'.1 hp₂.symm
      exact (ih hnp'.2).trans (SimpleGraph.deleteEdges_adj.mpr ⟨hstep π₀ f, hne⟩).reachable
  have hpre : ∀ {w : V} (r : Quiver.Path p.target w),
      (⟨w, p.path.comp r⟩ : Quiver.UnfoldingVertex R) ∈ SimpleGraph.orientedHalfTree T p₀ p := by
    intro w r; induction r with
    | nil => simp [Quiver.Path.comp_nil]
    | @cons c w r₀ f ih =>
      rw [Quiver.Path.comp_cons]
      have hne : s((⟨c, p.path.comp r₀⟩ : Quiver.UnfoldingVertex R),
          ⟨w, (p.path.comp r₀).cons f⟩) ≠ s(p₀, p) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
        · have hl := hlen ha; dsimp [p] at hl
          rw [Quiver.Path.length_comp, Quiver.Path.length_cons] at hl; omega
        · have hl := hlen hb; dsimp [p] at hl
          rw [Quiver.Path.length_comp, Quiver.Path.length_cons] at hl; omega
      exact ih.trans (SimpleGraph.deleteEdges_adj.mpr ⟨hstep _ f, hne⟩).reachable
  ext z; refine ⟨fun hz ↦ ?_, fun ⟨r, hr⟩ ↦ (Quiver.UnfoldingVertex.ext rfl
      (heq_of_eq hr.symm) : (⟨z.target, p.path.comp r⟩ : Quiver.UnfoldingVertex R) = z) ▸ hpre r⟩
  by_contra hnp; exact Set.disjoint_left.mp
    (SimpleGraph.orientedHalfTree_disjoint_symm (Quiver.isTree_unfoldingUnderlyingGraph R) hadj)
    hz (hnot_pre z hnp)
private def coneObj {V : Type u} [Quiver.{v} V] {R : V} (p : Quiver.UnfoldingVertex R)
    (u : Quiver.UnfoldingVertex p.target) : { z // UnfoldingPrefix p z } :=
  ⟨⟨u.target, p.path.comp u.path⟩, ⟨u.path, rfl⟩⟩
private lemma coneObj_bijective {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) : Function.Bijective (coneObj p) :=
  ⟨fun ⟨t₁, _⟩ ⟨t₂, _⟩ h ↦ by
      have hv := congrArg Subtype.val h
      obtain rfl : t₁ = t₂ := congrArg Quiver.UnfoldingVertex.target hv
      exact congrArg (Quiver.UnfoldingVertex.mk t₁) (Quiver.Path.comp_injective_right p.path
        (eq_of_heq ((Quiver.UnfoldingVertex.mk.injEq _ _ _ _).mp hv).2)),
    fun ⟨z, ⟨r, hr⟩⟩ ↦
      ⟨⟨z.target, r⟩, Subtype.ext (Quiver.UnfoldingVertex.ext rfl (heq_of_eq hr.symm))⟩⟩
private lemma coneObj_adj_iff {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) (u₁ u₂ : Quiver.UnfoldingVertex p.target) :
    (Quiver.unfoldingUnderlyingGraph R).Adj (coneObj p u₁).1 (coneObj p u₂).1 ↔
      (Quiver.unfoldingUnderlyingGraph p.target).Adj u₁ u₂ := by
  have hhom (a b : Quiver.UnfoldingVertex p.target) :
      Nonempty ((coneObj p a).1 ⟶ (coneObj p b).1) ↔ Nonempty (a ⟶ b) :=
    ⟨fun ⟨f⟩ ↦ ⟨ULift.up ⟨f.down.arrow, Quiver.Path.comp_injective_right p.path
        (by simpa [coneObj, Quiver.Path.comp_cons] using f.down.eq_cons)⟩⟩,
      fun ⟨e⟩ ↦ ⟨ULift.up ⟨e.down.arrow, by simp [coneObj, e.down.eq_cons, Quiver.Path.comp_cons]⟩⟩⟩
  rw [Quiver.unfoldingUnderlyingGraph_adj, Quiver.unfoldingUnderlyingGraph_adj, hhom, hhom]
private noncomputable def coneEquivOfAut {V : Type u} [Quiver.{v} V] {R : V}
    (p y : Quiver.UnfoldingVertex R)
    (g : Quiver.unfoldingUnderlyingGraph R ≃g Quiver.unfoldingUnderlyingGraph R) (hgp : g p = y)
    (hpre : ∀ z : Quiver.UnfoldingVertex R, UnfoldingPrefix p z ↔ UnfoldingPrefix y (g z)) :
    Quiver.RootedEquiv (Quiver.UnfoldingVertex p.target) (Quiver.unfoldingRoot p.target)
      (Quiver.UnfoldingVertex y.target) (Quiver.unfoldingRoot y.target) := by
  classical
  let ep := Equiv.ofBijective (coneObj p) (coneObj_bijective p)
  let ey := Equiv.ofBijective (coneObj y) (coneObj_bijective y)
  let esub : { z // UnfoldingPrefix p z } ≃ { w // UnfoldingPrefix y w } :=
    ⟨fun z ↦ ⟨g z.1, (hpre z.1).mp z.2⟩,
      fun w ↦ ⟨g.symm w.1, (hpre (g.symm w.1)).mpr (by simpa using w.2)⟩,
      fun z ↦ Subtype.ext (g.symm_apply_apply z.1), fun w ↦ Subtype.ext (g.apply_symm_apply w.1)⟩
  let gIso : Quiver.unfoldingUnderlyingGraph p.target ≃g Quiver.unfoldingUnderlyingGraph y.target :=
    { toEquiv := ep.trans (esub.trans ey.symm)
      map_rel_iff' := fun {u₁ u₂} ↦ by
        change (Quiver.unfoldingUnderlyingGraph y.target).Adj
          (ey.symm (esub (ep u₁))) (ey.symm (esub (ep u₂))) ↔ _
        rw [← coneObj_adj_iff y, show (coneObj y (ey.symm _)).1 = (ey (ey.symm _)).1 from rfl,
          ey.apply_symm_apply, show (coneObj y (ey.symm _)).1 = (ey (ey.symm _)).1 from rfl,
          ey.apply_symm_apply]
        change (Quiver.unfoldingUnderlyingGraph R).Adj (g (ep u₁).1) (g (ep u₂).1) ↔ _
        rw [g.map_adj_iff]; exact coneObj_adj_iff p u₁ u₂ }
  have hroot : gIso (Quiver.unfoldingRoot p.target) = Quiver.unfoldingRoot y.target := by
    apply ey.injective; apply Subtype.ext
    change (ey (ey.symm (esub (ep (Quiver.unfoldingRoot p.target))))).1 =
      (ey (Quiver.unfoldingRoot y.target)).1
    rw [ey.apply_symm_apply]; change g (coneObj p _).1 = (coneObj y _).1
    rw [(Quiver.UnfoldingVertex.ext rfl (heq_of_eq (Quiver.Path.comp_nil p.path)) :
        (coneObj p (Quiver.unfoldingRoot p.target)).1 = p),
      (Quiver.UnfoldingVertex.ext rfl (heq_of_eq (Quiver.Path.comp_nil y.path)) :
        (coneObj y (Quiver.unfoldingRoot y.target)).1 = y), hgp]
  exact directedTreeEquivOfUnderlyingGraphIso
    (isDirectedTree_unfoldingVertex p.target) (isDirectedTree_unfoldingVertex y.target)
    ((simpleGraphIsoOfEq (Quiver.unfoldingUnderlyingGraph_def p.target).symm).trans
      (gIso.trans (simpleGraphIsoOfEq (Quiver.unfoldingUnderlyingGraph_def y.target)))) hroot
private def splitNonemptyPath {V : Type u} [Quiver.{v} V] {R : V} :
    ∀ {z : V}, z ≠ R → Quiver.Path R z → Σ' b : V, Quiver.Path R b × (b ⟶ z)
  | _, hz, .nil => (hz rfl).elim | _, _, .cons q e => ⟨_, q, e⟩
/-- If `(V, R)` is a finite sink-free rooted quiver with no incoming root arrows, non-redundant
complement `Quiver.ComplSubquiver ({R} : Set V)`, and cocompact unfolding tree whose underlying
graph is not isomorphic to any `SimpleGraph.focalCycleTree`, then the complement is strongly
connected. -/
theorem isStronglyConnected_complRoot_of_not_focalCycleTree
    {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hNR : Quiver.IsNonRedundant (Quiver.ComplSubquiver ({R} : Set V)))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R))
    (hNotFocal : ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N → ℕ), (∀ i, 1 ≤ k i) →
      IsEmpty (Quiver.unfoldingUnderlyingGraph R ≃g SimpleGraph.focalCycleTree hN k)) :
    Quiver.IsStronglyConnected (Quiver.ComplSubquiver ({R} : Set V)) := by
  rw [Quiver.isStronglyConnected_iff]; intro w v
  obtain ⟨bw, πw₀, ew⟩ := splitNonemptyPath (fun h ↦ w.2 h) (hRoot w.1).some
  obtain ⟨bv, πv₀, ev⟩ := splitNonemptyPath (fun h ↦ v.2 h) (hRoot v.1).some
  let T := Quiver.unfoldingUnderlyingGraph R
  let q₀ : Quiver.UnfoldingVertex R := ⟨bw, πw₀⟩
  let q : Quiver.UnfoldingVertex R := ⟨w.1, πw₀.cons ew⟩
  let p₀ : Quiver.UnfoldingVertex R := ⟨bv, πv₀⟩
  let p : Quiver.UnfoldingVertex R := ⟨v.1, πv₀.cons ev⟩
  have hadj_p : T.Adj p₀ p := Quiver.unfoldingUnderlyingGraph_adj.mpr (Or.inl ⟨ULift.up ⟨ev, rfl⟩⟩)
  have hadj_q : T.Adj q₀ q := Quiver.unfoldingUnderlyingGraph_adj.mpr (Or.inl ⟨ULift.up ⟨ew, rfl⟩⟩)
  have hcocT : T.IsCocompact := by
    dsimp [T]; rw [Quiver.unfoldingUnderlyingGraph_def]
    exact (isCocompactRootedTree_iff_isCocompact_underlyingGraph
      (isDirectedTree_unfoldingVertex R)).mp hcoc
  have hT := Quiver.isTree_unfoldingUnderlyingGraph R
  obtain ⟨g, hg⟩ := SimpleGraph.exists_aut_image_halfTree_ssubset_of_not_focalCycle T
    hT (isLeafless_unfoldingUnderlyingGraph hNS hcoc) hcocT hNotFocal hadj_p hadj_q
  rw [g.image_orientedHalfTree] at hg; let x := g p₀; let y := g p
  have hadj_xy : T.Adj x y := g.map_adj_iff.mpr hadj_p
  obtain ⟨hx_mem, _⟩ := SimpleGraph.orientedHalfTree_ssubset_parent_of_tree hT hadj_q hadj_xy hg
  have hx_pre : UnfoldingPrefix q x := by rwa [halfTree_unfolding_eq_prefix q₀ ew] at hx_mem
  obtain ⟨fxy⟩ : Nonempty (x ⟶ y) := by
    rcases Quiver.unfoldingUnderlyingGraph_adj.mp hadj_xy with hfwd | ⟨⟨f⟩⟩; · exact hfwd
    exfalso; have hxe : x = ⟨x.target, y.path.cons f.down.arrow⟩ :=
      Quiver.UnfoldingVertex.ext rfl (heq_of_eq f.down.eq_cons)
    have hq₀_not : q₀ ∉ SimpleGraph.orientedHalfTree T y x := fun hm ↦ by
      rw [hxe, halfTree_unfolding_eq_prefix y f.down.arrow, Set.mem_ofPred_eq, ← hxe] at hm
      have hl₁ := unfoldingPrefix_length_le hx_pre; have hl₂ := unfoldingPrefix_length_le hm
      dsimp [q, q₀] at hl₁ hl₂; omega
    have hq₀_u : q₀ ∈ SimpleGraph.orientedHalfTree T y x ∪ SimpleGraph.orientedHalfTree T x y := by
      rw [SimpleGraph.orientedHalfTree_union_symm hT hadj_xy.symm]; trivial
    exact SimpleGraph.fst_notMem_orientedHalfTree hT hadj_q (hg.subset (hq₀_u.resolve_left hq₀_not))
  have hye : y = ⟨y.target, x.path.cons fxy.down.arrow⟩ :=
    Quiver.UnfoldingVertex.ext rfl (heq_of_eq fxy.down.eq_cons)
  have hpre_iff (z : Quiver.UnfoldingVertex R) : UnfoldingPrefix p z ↔ UnfoldingPrefix y (g z) := by
    have hm : g z ∈ SimpleGraph.orientedHalfTree T x y ↔ z ∈ SimpleGraph.orientedHalfTree T p₀ p :=
      g.mem_orientedHalfTree_iff p₀ p z
    rw [hye, halfTree_unfolding_eq_prefix x fxy.down.arrow, halfTree_unfolding_eq_prefix p₀ ev,
      Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hye] at hm; exact hm.symm
  let yC : Quiver.ComplSubquiver ({R} : Set V) := ⟨y.target, fun hR ↦
    (hNoIn x.target).false (Quiver.homOfEq fxy.down.arrow rfl (Set.mem_singleton_iff.mp hR))⟩
  have hv_eq_yC : v = yC := (Quiver.isNonRedundant_iff_unfolding_injective _).mp hNR v yC
    ⟨((Quiver.unfoldingEquivOfStarBij _ (complRoot_incl_star_bijective hNoIn) v).trans
      (coneEquivOfAut p y g rfl hpre_iff)).trans
      (Quiver.unfoldingEquivOfStarBij _ (complRoot_incl_star_bijective hNoIn) yC).symm⟩
  exact let ⟨r₀, _⟩ := hx_pre; ⟨liftPathComplRoot hNoIn w.2 v.2
    (Quiver.Path.cast rfl (congrArg Subtype.val hv_eq_yC.symm) (r₀.cons fxy.down.arrow))⟩
/-- If `(V, R)` is a finite sink-free rooted quiver with no incoming arrows at `R`,
`Quiver.ComplSubquiver ({R} : Set V)` is non-redundant, and the unfolding tree of `(V, R)` is
cocompact and not rooted-quiver isomorphic to any focal cycle unfolding tree, then
`Quiver.ComplSubquiver ({R} : Set V)` is strongly connected. -/
theorem isStronglyConnected_complRoot_of_not_focalCycle
    {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hNR : Quiver.IsNonRedundant (Quiver.ComplSubquiver ({R} : Set V)))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R))
    (hNotFocal : ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N → ℕ), (∀ i, 1 ≤ k i) →
      IsEmpty (Quiver.RootedEquiv (Quiver.UnfoldingVertex R) (Quiver.unfoldingRoot R)
        (Quiver.UnfoldingVertex (Quiver.FocalCycleQuiver.root (hN := hN) (k := k)))
        (Quiver.unfoldingRoot _))) :
    Quiver.IsStronglyConnected (Quiver.ComplSubquiver ({R} : Set V)) :=
  isStronglyConnected_complRoot_of_not_focalCycleTree hRoot hNS hNoIn hNR hcoc fun N hN k hk ↦
    ⟨fun g ↦ let ⟨N', hN', k', hk', ⟨e⟩⟩ :=
      (exists_unfolding_equiv_focalCycle_iff_exists_underlyingGraph_iso R).mpr ⟨N, hN, k, hk, ⟨g⟩⟩
      (hNotFocal N' hN' k' hk').false e⟩
end ComplementStrongConnectivity

/-! ### 3. Periodic Sequences, Full-of-Ones Sequences, Folded Cycles, and Non-Redundancy -/

/-- A multiplicity sequence `k : Fin N → ℕ` is *periodic* if there exists `1 ≤ m < N` such that
`k i = k (i + ⟨m, hmN⟩)` for every `i : Fin N`. -/
@[expose] def IsPeriodicSeq {N : ℕ} (k : Fin N → ℕ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∃ hmN : m < N, ∀ i : Fin N, k i = k (i + ⟨m, hmN⟩)
/-- Definitional unfolding of `IsPeriodicSeq`. -/
lemma isPeriodicSeq_def {N : ℕ} (k : Fin N → ℕ) :
    IsPeriodicSeq k = ∃ m : ℕ, 1 ≤ m ∧ ∃ hmN : m < N, ∀ i : Fin N, k i = k (i + ⟨m, hmN⟩) := rfl
/-- Characterization of `IsPeriodicSeq`. -/
@[simp, grind =] theorem isPeriodicSeq_iff {N : ℕ} {k : Fin N → ℕ} :
    IsPeriodicSeq k ↔ ∃ m : ℕ, 1 ≤ m ∧ ∃ hmN : m < N, ∀ i : Fin N, k i = k (i + ⟨m, hmN⟩) := Iff.rfl
/-- A multiplicity sequence `k : Fin N → ℕ` is *full of ones* if `k i = 1` whenever `i.val ≠ 0`
and `2 * i.val ≠ N`. -/
@[expose] def IsFullOfOnes {N : ℕ} (k : Fin N → ℕ) : Prop :=
  ∀ i : Fin N, i.val ≠ 0 → 2 * i.val ≠ N → k i = 1
/-- Definitional unfolding of `IsFullOfOnes`. -/
lemma isFullOfOnes_def {N : ℕ} (k : Fin N → ℕ) :
    IsFullOfOnes k = ∀ i : Fin N, i.val ≠ 0 → 2 * i.val ≠ N → k i = 1 := rfl
/-- Characterization of `IsFullOfOnes`. -/
@[simp, grind =] theorem isFullOfOnes_iff {N : ℕ} {k : Fin N → ℕ} :
    IsFullOfOnes k ↔ ∀ i : Fin N, i.val ≠ 0 → 2 * i.val ≠ N → k i = 1 := Iff.rfl
/-- A multiplicity sequence `k : Fin N → ℕ` is *cyclically full of ones* if some cyclic shift
`j ↦ k (j + s)` (`s : Fin N`) is full of ones. -/
@[expose] def IsCyclicallyFullOfOnes {N : ℕ} (k : Fin N → ℕ) : Prop :=
  ∃ s : Fin N, IsFullOfOnes (fun j ↦ k (j + s))
/-- Definitional unfolding of `IsCyclicallyFullOfOnes`. -/
lemma isCyclicallyFullOfOnes_def {N : ℕ} (k : Fin N → ℕ) :
    IsCyclicallyFullOfOnes k = ∃ s : Fin N, IsFullOfOnes (fun j ↦ k (j + s)) := rfl
/-- Characterization of `IsCyclicallyFullOfOnes`. -/
@[simp, grind =] theorem isCyclicallyFullOfOnes_iff {N : ℕ} {k : Fin N → ℕ} :
    IsCyclicallyFullOfOnes k ↔
      ∃ s : Fin N, ∀ j : Fin N, j.val ≠ 0 → 2 * j.val ≠ N → k (j + s) = 1 := Iff.rfl
/-- Every sequence `k : Fin N → ℕ` (`N ≥ 1`) that is full of ones is cyclically full of ones. -/
theorem IsFullOfOnes.isCyclicallyFullOfOnes {N : ℕ} (hN : 1 ≤ N) {k : Fin N → ℕ}
    (h : IsFullOfOnes k) : IsCyclicallyFullOfOnes k :=
  ⟨⟨0, hN⟩, fun j hj1 hj2 ↦ by
    simpa [(Fin.ext (by simp [Fin.add_def, Nat.mod_eq_of_lt j.isLt]) : j + ⟨0, hN⟩ = j)] using
      h j hj1 hj2⟩
section FoldedCycleAndNonRedundancy
private lemma fin_ofNat_succ {N : ℕ} [NeZero N] (r : ℕ) :
    Fin.ofNat N (r + 1) = Fin.ofNat N r + 1 := Fin.ext (by simp [Fin.add_def, Nat.add_mod])
private lemma isPeriodicSeq_iff_fin_shift {N : ℕ} [NeZero N] {k : Fin N → ℕ} :
    IsPeriodicSeq k ↔ ∃ d : Fin N, d ≠ 0 ∧ ∀ i : Fin N, k i = k (i + d) :=
  ⟨fun ⟨m, hm1, hmN, h⟩ ↦ ⟨⟨m, hmN⟩, fun hd ↦ by
      have hv := (congrArg Fin.val hd).trans (Nat.zero_mod N); dsimp at hv; omega, h⟩,
    fun ⟨d, hd, h⟩ ↦ ⟨d.val, Nat.pos_of_ne_zero fun hv ↦
      hd (Fin.ext (hv.trans (Nat.zero_mod N).symm)), d.isLt, h⟩⟩
private lemma eq_of_step_rel {N : ℕ} [NeZero N] {k : Fin N → ℕ} (hNP : ¬ IsPeriodicSeq k)
    {R : Fin N → Fin N → Prop} (hstep : ∀ a b : Fin N, R a b → R (a + 1) (b + 1))
    (hdeg : ∀ a b : Fin N, R a b → k a = k b) {i j : Fin N} (hij : R i j) : i = j := by
  have hiter (r : ℕ) : R (i + Fin.ofNat N r) (j + Fin.ofNat N r) := by
    induction r with
    | zero => change R (i + 0) (j + 0); simpa using hij
    | succ r ih => rw [fin_ofNat_succ, ← add_assoc, ← add_assoc]; exact hstep _ _ ih
  by_contra hne; refine hNP (isPeriodicSeq_iff_fin_shift.mpr ⟨j - i, sub_ne_zero.mpr (Ne.symm hne),
    fun x ↦ hdeg _ _ ?_⟩)
  have hx := hiter (x - i).val
  rwa [show i + Fin.ofNat N (x - i).val = x by simp,
    show j + Fin.ofNat N (x - i).val = x + (j - i) by simp; abel] at hx
private lemma fin_add_self_eq_zero_iff {N : ℕ} [NeZero N] (j : Fin N) :
    j + j = 0 ↔ j.val = 0 ∨ 2 * j.val = N := by
  refine ⟨fun h ↦ ?_, fun
    | .inl h0 => Fin.ext (by simp [Fin.add_def, h0])
    | .inr hN2 => Fin.ext (by simp [Fin.add_def, (by omega : j.val + j.val = N)])⟩
  have hv : (j.val + j.val) % N = 0 := (congrArg Fin.val h).trans (Nat.zero_mod N)
  clear h; have hlt := j.isLt; by_cases h2 : j.val + j.val < N
  · rw [Nat.mod_eq_of_lt h2] at hv; exact .inl (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact .inr (by omega)
private lemma isFullOfOnes_iff_add_self {N : ℕ} [NeZero N] {k : Fin N → ℕ} :
    IsFullOfOnes k ↔ ∀ j : Fin N, j + j ≠ 0 → k j = 1 :=
  ⟨fun h j hj ↦ h j (fun h0 ↦ hj ((fin_add_self_eq_zero_iff j).mpr (Or.inl h0)))
      (fun h2 ↦ hj ((fin_add_self_eq_zero_iff j).mpr (Or.inr h2))),
    fun h j h0 h2 ↦ h j fun hj ↦ ((fin_add_self_eq_zero_iff j).mp hj).elim h0 h2⟩
private lemma isFullOfOnes_shift_iff {N : ℕ} [NeZero N] {k : Fin N → ℕ} (s : Fin N) :
    IsFullOfOnes (fun j ↦ k (j + s)) ↔ ∀ i : Fin N, (s + s) - i ≠ i → k i = 1 := by
  rw [isFullOfOnes_iff_add_self]; refine ⟨fun h i hi ↦ ?_, fun h j hj ↦ h (j + s) fun hs ↦ hj ?_⟩
  · simpa using h (i - s) fun h0 ↦ hi
      ((by abel : (s + s) - i = i - ((i - s) + (i - s))).trans (by rw [h0, sub_zero]))
  · exact ((by abel : j + j = (j + s) - ((s + s) - (j + s))).trans (by rw [hs, sub_self]))
/-- When `1 < k (Fin.ofNat N 0)`, `IsCyclicallyFullOfOnes k` is equivalent to `IsFullOfOnes k`. -/
theorem isCyclicallyFullOfOnes_iff_isFullOfOnes_of_one_lt_zero {N : ℕ} (hN : 1 ≤ N)
    {k : Fin N → ℕ} (hk0 : have : NeZero N := ⟨by omega⟩; 1 < k (Fin.ofNat N 0)) :
    IsCyclicallyFullOfOnes k ↔ IsFullOfOnes k := by
  have : NeZero N := ⟨by omega⟩; refine ⟨fun ⟨s, hs⟩ ↦ ?_, IsFullOfOnes.isCyclicallyFullOfOnes hN⟩
  have hs' := (isFullOfOnes_shift_iff s).mp hs
  have hs0 : s + s = 0 := by_contra fun hne ↦ by
    have h1 := hs' 0 (by simpa using hne); change k (Fin.ofNat N 0) = 1 at h1; omega
  simpa using (isFullOfOnes_shift_iff (0 : Fin N)).mpr fun i hi ↦ hs' i (by simpa [hs0] using hi)
private def prefunctorOfStarEquiv {V : Type u} {W : Type u'} [Quiver.{v} V] [Quiver.{v'} W]
    (obj : V → W) (eStar : ∀ u : V, Quiver.Star u ≃ Quiver.Star (obj u))
    (hTar : ∀ (u : V) (s : Quiver.Star u), (eStar u s).1 = obj s.1) : V ⥤q W where
  obj := obj; map {u w} e := Quiver.homOfEq (eStar u ⟨w, e⟩).2 rfl (hTar u ⟨w, e⟩)
private lemma prefunctorOfStarEquiv_star_bijective {V : Type u} {W : Type u'}
    [Quiver.{v} V] [Quiver.{v'} W] (obj : V → W)
    (eStar : ∀ u : V, Quiver.Star u ≃ Quiver.Star (obj u))
    (hTar : ∀ (u : V) (s : Quiver.Star u), (eStar u s).1 = obj s.1) (u : V) :
    Function.Bijective ((prefunctorOfStarEquiv obj eStar hTar).star u) := by
  rw [(funext fun ⟨w, e⟩ ↦ Sigma.ext (hTar u ⟨w, e⟩).symm
    (Quiver.homOfEq_heq rfl (hTar u ⟨w, e⟩) _) :
    (prefunctorOfStarEquiv obj eStar hTar).star u = eStar u)]; exact (eStar u).bijective
private noncomputable def rootedEquivOfBijectiveStarBij {V : Type u} {W : Type u'}
    [Quiver.{v} V] [Quiver.{v'} W] (φ : V ⥤q W) (hObj : Function.Bijective φ.obj)
    (hStar : ∀ u : V, Function.Bijective (φ.star u)) (R : V) :
    Quiver.RootedEquiv V R W (φ.obj R) :=
  { objEquiv := Equiv.ofBijective φ.obj hObj
    homEquiv := fun {a b} ↦ Equiv.ofBijective _
      ⟨fun e₁ e₂ h ↦ eq_of_heq (Sigma.ext_iff.mp ((hStar a).1
          (Sigma.ext rfl (heq_of_eq h) : φ.star a ⟨b, e₁⟩ = φ.star a ⟨b, e₂⟩))).2,
        fun g ↦ by
          obtain ⟨⟨b', e⟩, hs⟩ := (hStar a).2 ⟨φ.obj b, g⟩
          obtain rfl : b' = b := hObj.1 (congrArg Sigma.fst hs)
          exact ⟨e, eq_of_heq (Sigma.ext_iff.mp hs).2⟩⟩
    map_root := rfl }
private lemma hasActualLabelling_of_rootedEquiv {V : Type u} {W : Type u'}
    [Quiver.{v} V] [Quiver.{v'} W] [∀ u : V, Finite (Quiver.Star u)]
    [∀ w : W, Finite (Quiver.Star w)] {R : V} {S : W}
    (e : Quiver.RootedEquiv V R W S) (hL : HasActualLabelling W S) : HasActualLabelling V R := by
  obtain ⟨X, _, ⟨L⟩⟩ := hL
  have hne {v : V} (hv : v ≠ R) : e.objEquiv v ≠ S :=
    fun hS ↦ hv (e.objEquiv.injective (hS.trans e.map_root.symm))
  have hmap (u : V) : (outTargetMultiset u).map (fun v ↦ L.label (e.objEquiv v)) =
      (outTargetMultiset (e.objEquiv u)).map L.label := (outTargetMultiset_map_of_starEquiv
    (Equiv.ofBijective _ (e.toEquiv.star_bijective u))
    L.label (fun v ↦ L.label (e.objEquiv v)) fun _ ↦ rfl).symm
  exact hasActualLabelling_of_nonempty {
    no_incoming_root := fun u ↦ ⟨fun f ↦
      (L.no_incoming_root (e.objEquiv u)).false (Quiver.homOfEq (e.homEquiv f) rfl e.map_root)⟩
    label := fun v ↦ L.label (e.objEquiv v), multiset := L.multiset
    prevLabel := fun v ↦ L.prevLabel ⟨e.objEquiv v.1, hne v.2⟩
    out_add_prev := fun v ↦ (congrArg (· + _) (hmap v.1)).trans
      (L.out_add_prev ⟨e.objEquiv v.1, hne v.2⟩)
    incoming_eq := fun v f ↦ L.incoming_eq ⟨e.objEquiv v.1, hne v.2⟩ (e.homEquiv f)
    root_multiset := (hmap R).trans (e.map_root.symm ▸ L.root_multiset) }
private def finSubOneSumUnitEquiv {m : ℕ} (hm : 1 ≤ m) : Fin (m - 1) ⊕ Unit ≃ Fin m where
  toFun | .inl a => ⟨a.val, by omega⟩ | .inr () => ⟨m - 1, by omega⟩
  invFun x := if hx : x.val < m - 1 then .inl ⟨x.val, hx⟩ else .inr ()
  left_inv := by rintro (a | ⟨⟩); exacts [by simp [a.isLt], by simp]
  right_inv x := by dsimp only; split_ifs with hx; exacts [rfl, Fin.ext (by dsimp; omega)]
end FoldedCycleAndNonRedundancy
/-- Folded circular quiver associated with `k : Fin N → ℕ` (`N ≥ 1`) and reflection center
`s : Fin N`, with root `none` and `N`-cycle vertices `some i` (`i : Fin N`). -/
@[expose] def FoldedCycleQuiver {N : ℕ} (_hN : 1 ≤ N) (_k : Fin N → ℕ) (_s : Fin N) : Type :=
  Option (Fin N)
namespace FoldedCycleQuiver
/-- Root vertex (`none`) of `FoldedCycleQuiver hN k s`. -/
@[expose] def root {N : ℕ} {hN : 1 ≤ N} {k : Fin N → ℕ} {s : Fin N} : FoldedCycleQuiver hN k s :=
  none
/-- Cycle vertex `i` (`some i`) of `FoldedCycleQuiver hN k s`. -/
@[expose] def cyc {N : ℕ} {hN : 1 ≤ N} {k : Fin N → ℕ} {s : Fin N} (i : Fin N) :
    FoldedCycleQuiver hN k s := some i
/-- `Fintype` instance on `FoldedCycleQuiver hN k s`. -/
instance instFintype {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (s : Fin N) :
    Fintype (FoldedCycleQuiver hN k s) := inferInstanceAs (Fintype (Option (Fin N)))
/-- Arrow type family for `FoldedCycleQuiver hN k s`. -/
@[expose] def Hom {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (s : Fin N) (a b : Option (Fin N)) : Type :=
  have : NeZero N := ⟨by omega⟩
  match a, b with
  | some i, some j => if j = i + 1 then Fin (k i) else Empty
  | none, some j => (if j = Fin.ofNat N 1 then Fin (k (Fin.ofNat N 0)) else Empty) ⊕
      (if j = (s + s) + 1 then Unit else Empty)
  | _, none => Empty
/-- Quiver instance on `FoldedCycleQuiver hN k s`. -/
instance instQuiver {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (s : Fin N) :
    Quiver (FoldedCycleQuiver hN k s) where Hom := Hom hN k s
/-- `Fintype` instance on hom-types of `FoldedCycleQuiver hN k s`. -/
instance instFintypeHom {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (s : Fin N)
    (a b : FoldedCycleQuiver hN k s) : Fintype (a ⟶ b) := by
  cases a <;> cases b <;> dsimp [Quiver.Hom, Hom] <;> (try split_ifs) <;> infer_instance
end FoldedCycleQuiver
section FoldedCycleProofs
private def foldedStarRootEquiv {N : ℕ} (hN : 1 ≤ N) [NeZero N] (k : Fin N → ℕ) (s : Fin N) :
    Quiver.Star (FoldedCycleQuiver.root (hN := hN) (k := k) (s := s)) ≃
      Fin (k (Fin.ofNat N 0)) ⊕ Unit where
  toFun
    | ⟨none, e⟩ => Empty.elim e
    | ⟨some j, .inl e₁⟩ =>
      if hj : j = Fin.ofNat N 1 then .inl (iteTargetEquiv hj _ e₁) else elimIteEmpty hj e₁
    | ⟨some j, .inr e₂⟩ =>
      if hj : j = (s + s) + 1 then .inr (iteTargetEquiv hj Unit e₂) else elimIteEmpty hj e₂
  invFun | .inl a => ⟨.cyc (Fin.ofNat N 1), .inl ((iteTargetEquiv rfl _).symm a)⟩
         | .inr () => ⟨.cyc ((s + s) + 1), .inr ((iteTargetEquiv rfl Unit).symm ())⟩
  left_inv := by
    rintro ⟨_ | j, e⟩; · exact Empty.elim e
    rcases e with e₁ | e₂
    · by_cases hj : j = Fin.ofNat N 1
      · subst hj; simp only [↓reduceDIte]
        exact congrArg _ (congrArg Sum.inl (Equiv.symm_apply_apply _ e₁))
      · exact elimIteEmpty hj e₁
    · by_cases hj : j = (s + s) + 1
      · subst hj; simp only [↓reduceDIte]
        exact congrArg _ (congrArg Sum.inr (Equiv.symm_apply_apply (iteTargetEquiv rfl Unit) e₂))
      · exact elimIteEmpty hj e₂
  right_inv := by rintro (_ | ⟨⟩) <;> simp [iteTargetEquiv, FoldedCycleQuiver.cyc]
private def foldedStarCycEquiv {N : ℕ} (hN : 1 ≤ N) [NeZero N] (k : Fin N → ℕ) (s : Fin N)
    (i : Fin N) : Quiver.Star (FoldedCycleQuiver.cyc (hN := hN) (k := k) (s := s) i) ≃ Fin (k i) :=
  { toFun := fun
      | ⟨none, e⟩ => Empty.elim e
      | ⟨some j, ej⟩ => if hj : j = i + 1 then iteTargetEquiv hj _ ej else elimIteEmpty hj ej
    invFun a := ⟨.cyc (i + 1), (iteTargetEquiv rfl _).symm a⟩
    left_inv := by
      rintro ⟨_ | j, ej⟩; · exact Empty.elim ej
      by_cases hj : j = i + 1
      · subst hj; simp only [↓reduceDIte]; exact congrArg _ (Equiv.symm_apply_apply _ ej)
      · exact elimIteEmpty hj ej
    right_inv _ := by simp [iteTargetEquiv, FoldedCycleQuiver.cyc] }
private lemma k_refl_eq {N : ℕ} [NeZero N] {k : Fin N → ℕ} {s : Fin N}
    (hOnes : ∀ i : Fin N, (s + s) - i ≠ i → k i = 1) (i : Fin N) : k ((s + s) - i) = k i := by
  by_cases hi : (s + s) - i = i; · rw [hi]
  rw [hOnes _ (fun h ↦ hi ((by abel : (s + s) - ((s + s) - i) = i) ▸ h).symm), hOnes i hi]
private def foldedObj {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (s : Fin N)
    (v : Quiver.FocalCycleQuiver hN k) : FoldedCycleQuiver hN k s :=
  Quiver.FocalCycleQuiver.casesOn' v .root (fun i ↦ .cyc i) (fun i ↦ .cyc ((s + s) - i))
private def foldedStarEquiv {N : ℕ} (hN : 1 ≤ N) [NeZero N] (k : Fin N → ℕ) (hk : ∀ i, 1 ≤ k i)
    (s : Fin N) (hOnes : ∀ i : Fin N, (s + s) - i ≠ i → k i = 1)
    (v : Quiver.FocalCycleQuiver hN k) : Quiver.Star v ≃ Quiver.Star (foldedObj hN k s v) :=
  Quiver.FocalCycleQuiver.casesOn'
    (motive := fun u ↦ Quiver.Star u ≃ Quiver.Star (foldedObj hN k s u)) v
    ((focalStarRootEquiv hN k).trans (foldedStarRootEquiv hN k s).symm)
    (fun i ↦ (focalStarInnerEquiv hN k i).trans (foldedStarCycEquiv hN k s i).symm)
    (fun i ↦ (focalStarOuterEquiv hN k i).trans ((finSubOneSumUnitEquiv (hk i)).trans
      ((finCongr (k_refl_eq hOnes i).symm).trans (foldedStarCycEquiv hN k s ((s + s) - i)).symm)))
private lemma foldedStarEquiv_tar {N : ℕ} (hN : 1 ≤ N) [NeZero N] (k : Fin N → ℕ)
    (hk : ∀ i, 1 ≤ k i) (s : Fin N) (hOnes : ∀ i : Fin N, (s + s) - i ≠ i → k i = 1)
    (v : Quiver.FocalCycleQuiver hN k) (t : Quiver.Star v) :
    (foldedStarEquiv hN k hk s hOnes v t).1 = foldedObj hN k s t.1 := by
  induction v using Quiver.FocalCycleQuiver.casesOn' with
  | root =>
    obtain ⟨_ | ⟨⟩, rfl⟩ := (focalStarRootEquiv hN k).symm.surjective t
    · change ((foldedStarRootEquiv hN k s).symm
        ((focalStarRootEquiv hN k) ((focalStarRootEquiv hN k).symm (.inl _)))).1 = _
      rw [(focalStarRootEquiv hN k).apply_symm_apply]; rfl
    · change ((foldedStarRootEquiv hN k s).symm
        ((focalStarRootEquiv hN k) ((focalStarRootEquiv hN k).symm (.inr ())))).1 = _
      rw [(focalStarRootEquiv hN k).apply_symm_apply]
      change FoldedCycleQuiver.cyc ((s + s) + 1) =
        .cyc ((s + s) - ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩)
      rw [← fin_zero_sub_one_eq hN]; exact congrArg FoldedCycleQuiver.cyc (by abel)
  | inner i =>
    obtain ⟨_, rfl⟩ := (focalStarInnerEquiv hN k i).symm.surjective t
    change ((foldedStarCycEquiv hN k s i).symm
      ((focalStarInnerEquiv hN k i) ((focalStarInnerEquiv hN k i).symm _))).1 = _
    rw [(focalStarInnerEquiv hN k i).apply_symm_apply]; rfl
  | outer i =>
    obtain ⟨x | ⟨⟩, rfl⟩ := (focalStarOuterEquiv hN k i).symm.surjective t
    · simp only [foldedStarEquiv, Quiver.FocalCycleQuiver.casesOn'_outer, Equiv.coe_trans,
        Function.comp_apply, Equiv.apply_symm_apply]
      have hi : (s + s) - i = i := by by_contra hne; have := hOnes i hne; have := x.isLt; omega
      change FoldedCycleQuiver.cyc (((s + s) - i) + 1) = .cyc (i + 1); rw [hi]
    · simp only [foldedStarEquiv, Quiver.FocalCycleQuiver.casesOn'_outer, Equiv.coe_trans,
        Function.comp_apply, Equiv.apply_symm_apply]; exact congrArg FoldedCycleQuiver.cyc (by abel)
private def foldedProj {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (hk : ∀ i, 1 ≤ k i) (s : Fin N)
    (hOnes : have : NeZero N := ⟨by omega⟩; ∀ i : Fin N, (s + s) - i ≠ i → k i = 1) :
    Quiver.FocalCycleQuiver hN k ⥤q FoldedCycleQuiver hN k s :=
  let _ : NeZero N := ⟨by omega⟩
  prefunctorOfStarEquiv (foldedObj hN k s) (foldedStarEquiv hN k hk s hOnes)
    (foldedStarEquiv_tar hN k hk s hOnes)
private lemma foldedProj_surjective {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (hk : ∀ i, 1 ≤ k i)
    (s : Fin N) (hOnes : have : NeZero N := ⟨by omega⟩; ∀ i : Fin N, (s + s) - i ≠ i → k i = 1) :
    Function.Surjective (foldedProj hN k hk s hOnes).obj
  | none => ⟨.root, rfl⟩ | some i => ⟨.inner i, rfl⟩
private lemma foldedProj_star_bijective {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (hk : ∀ i, 1 ≤ k i)
    (s : Fin N) (hOnes : have : NeZero N := ⟨by omega⟩; ∀ i : Fin N, (s + s) - i ≠ i → k i = 1)
    (v : Quiver.FocalCycleQuiver hN k) :
    Function.Bijective ((foldedProj hN k hk s hOnes).star v) :=
  let _ : NeZero N := ⟨by omega⟩
  prefunctorOfStarEquiv_star_bijective (foldedObj hN k s) (foldedStarEquiv hN k hk s hOnes)
    (foldedStarEquiv_tar hN k hk s hOnes) v
private def foldOrbSetoid {N : ℕ} [NeZero N] (s : Fin N) : Setoid (Fin N) where
  r i j := j = i ∨ j = (s + s) - i
  iseqv := { refl _ := .inl rfl
             symm := fun | .inl h => .inl h.symm | .inr h => .inr (by rw [h]; abel)
             trans := fun | .inl h₁, .inl h₂ => .inl (h₂.trans h₁)
                          | .inl h₁, .inr h₂ => .inr (by rw [h₂, h₁])
                          | .inr h₁, .inl h₂ => .inr (h₂.trans h₁)
                          | .inr h₁, .inr h₂ => .inl (by rw [h₂, h₁]; abel) }
private noncomputable def actualLabellingFoldedCycleQuiver {N : ℕ} (hN : 1 ≤ N) [NeZero N]
    (k : Fin N → ℕ) (s : Fin N) (hOnes : ∀ i : Fin N, (s + s) - i ≠ i → k i = 1) :
    ActualLabelling (FoldedCycleQuiver hN k s) FoldedCycleQuiver.root
      (Quotient (foldOrbSetoid s)) :=
  let orb (i : Fin N) : Quotient (foldOrbSetoid s) := Quotient.mk (foldOrbSetoid s) i
  have horb (i : Fin N) : orb ((s + s) - i) = orb i := Quotient.sound (Or.inr (by abel))
  { no_incoming_root := fun | none | some _ => inferInstanceAs (IsEmpty Empty)
    label := fun | none => orb (Fin.ofNat N 0) | some i => orb i
    prevLabel := fun | ⟨none, hv⟩ => (hv rfl).elim | ⟨some i, _⟩ => orb (i - 1)
    multiset := Quotient.lift
      (fun i : Fin N ↦ Multiset.replicate (k i) (orb (i + 1)) + {orb (i - 1)}) (by
        rintro i j (rfl | rfl); · rfl
        by_cases hi : (s + s) - i = i; · rw [hi]
        have hki : k i = 1 := hOnes i hi
        have h1 := (congrArg orb (by abel : ((s + s) - i) + 1 = (s + s) - (i - 1))).trans (horb _)
        have h2 := (congrArg orb (by abel : ((s + s) - i) - 1 = (s + s) - (i + 1))).trans (horb _)
        simp only [hki, (k_refl_eq hOnes i).trans hki, h1, h2, Multiset.replicate_one, add_comm])
    out_add_prev := by
      rintro ⟨_ | i, hv⟩; · exact (hv rfl).elim
      change (outTargetMultiset (FoldedCycleQuiver.cyc (hN := hN) (k := k) (s := s) i)).map _ +
        {orb (i - 1)} = Multiset.replicate (k i) (orb (i + 1)) + {orb (i - 1)}
      rw [outTargetMultiset_of_starEquiv_fin _ (foldedStarCycEquiv hN k s i)
        (FoldedCycleQuiver.cyc (hN := hN) (k := k) (s := s) (i + 1)) fun _ ↦ rfl,
        Multiset.map_replicate]; rfl
    incoming_eq := fun {u} ⟨v, hv⟩ e ↦ by
      rcases u with _ | i <;> rcases v with _ | j; · exact (hv rfl).elim
      · rcases e with e₁ | e₂
        · by_cases hj : j = Fin.ofNat N 1
          · subst hj; exact congrArg orb (by change (0 : Fin N) = (1 : Fin N) - 1; abel)
          · exact elimIteEmpty hj e₁
        · by_cases hj : j = (s + s) + 1
          · subst hj; exact ((congrArg orb
              (by abel : ((s + s) + 1) - 1 = (s + s) - (0 : Fin N))).trans (horb 0)).symm
          · exact elimIteEmpty hj e₂
      · exact (hv rfl).elim
      · by_cases hj : j = i + 1; · subst hj; exact congrArg orb (by abel)
        · exact elimIteEmpty hj e
    root_multiset := by
      rw [outTargetMultiset_of_starEquiv_sum_unit _ (foldedStarRootEquiv hN k s)
        (FoldedCycleQuiver.cyc (hN := hN) (k := k) (s := s) (Fin.ofNat N 1))
        (FoldedCycleQuiver.cyc ((s + s) + 1)) (fun _ ↦ rfl) rfl,
        Multiset.map_add, Multiset.map_replicate, Multiset.map_singleton]
      change Multiset.replicate (k (Fin.ofNat N 0)) (orb (Fin.ofNat N 1)) + {orb ((s + s) + 1)} =
        Multiset.replicate (k (Fin.ofNat N 0)) (orb (Fin.ofNat N 0 + 1)) + {orb (Fin.ofNat N 0 - 1)}
      rw [show Fin.ofNat N 0 = (0 : Fin N) from rfl,
        show Fin.ofNat N 1 = (0 : Fin N) + 1 from (zero_add 1).symm,
        show (s + s) + 1 = (s + s) - ((0 : Fin N) - 1) by abel, horb] }
private lemma isNonRedundant_foldedCycleQuiver {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ)
    (hk : ∀ i, 1 ≤ k i) (hNP : ¬ IsPeriodicSeq k) (s : Fin N) :
    Quiver.IsNonRedundant (FoldedCycleQuiver hN k s) := by
  have : NeZero N := ⟨by omega⟩; intro rel
  have hcard_cyc (i : Fin N) : Nat.card (Quiver.Star (FoldedCycleQuiver.cyc
      (hN := hN) (k := k) (s := s) i)) = k i :=
    (Nat.card_congr (foldedStarCycEquiv hN k s i)).trans (Nat.card_fin _)
  have hcard_root : Nat.card (Quiver.Star (FoldedCycleQuiver.root
      (hN := hN) (k := k) (s := s))) = k (Fin.ofNat N 0) + 1 := by
    rw [Nat.card_congr (foldedStarRootEquiv hN k s), Nat.card_eq_fintype_card]; simp
  have htar_cyc (i : Fin N) (t : Quiver.Star (FoldedCycleQuiver.cyc
      (hN := hN) (k := k) (s := s) i)) : t.1 = .cyc (i + 1) := by
    obtain ⟨_, rfl⟩ := (foldedStarCycEquiv hN k s i).symm.surjective t; rfl
  have hCyc {i j : Fin N} (hij : rel.vertSetoid.r (.cyc i) (.cyc j)) : i = j :=
    eq_of_step_rel (R := fun a b ↦ rel.vertSetoid.r (.cyc a) (.cyc b)) hNP (fun a b h ↦
      htar_cyc b (rel.starEquiv h ((foldedStarCycEquiv hN k s a).symm ⟨0, hk a⟩)) ▸
        rel.target_rel h ((foldedStarCycEquiv hN k s a).symm ⟨0, hk a⟩))
      (fun a b h ↦ by rw [← hcard_cyc a, ← hcard_cyc b]; exact Nat.card_congr (rel.starEquiv h)) hij
  have hRootCyc (i : Fin N) (h : rel.vertSetoid.r .root (.cyc i)) : False := by
    have hdeg : k (Fin.ofNat N 0) + 1 = k i := by
      rw [← hcard_root, ← hcard_cyc i]; exact Nat.card_congr (rel.starEquiv h)
    let e₀ := (foldedStarRootEquiv hN k s).symm (.inl ⟨0, hk _⟩); have hr := rel.target_rel h e₀
    rw [show e₀.1 = .cyc (Fin.ofNat N 1) from rfl, htar_cyc i (rel.starEquiv h e₀)] at hr
    have hi0 : i = Fin.ofNat N 0 := (by abel : i = (i + 1) - 1).trans
      ((congrArg (· - 1) (hCyc hr).symm).trans (by change (1 : Fin N) - 1 = 0; exact sub_self 1))
    rw [hi0] at hdeg; omega
  rintro (_ | i) (_ | j) h; exacts [rfl, (hRootCyc j h).elim,
    (hRootCyc i (rel.vertSetoid.iseqv.symm h)).elim, congrArg some (hCyc h)]
private noncomputable def restrictNecRelComplRoot {V : Type u} [Quiver.{v} V] {R : V}
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) (rel : Quiver.NonEdgeCollapsingRel V) :
    Quiver.NonEdgeCollapsingRel (Quiver.ComplSubquiver ({R} : Set V)) :=
  let eS (u : Quiver.ComplSubquiver ({R} : Set V)) : Quiver.Star u ≃ Quiver.Star u.1 :=
    Equiv.ofBijective ((Quiver.ComplSubquiver.incl ({R} : Set V)).star u)
      (complRoot_incl_star_bijective hNoIn u)
  { vertSetoid := Setoid.comap Subtype.val rel.vertSetoid
    starEquiv := fun {u w} h ↦ (eS u).trans ((rel.starEquiv h).trans (eS w).symm)
    starEquiv_refl := fun _ ↦ Equiv.ext fun _ ↦ by simp [eS, rel.starEquiv_refl]
    starEquiv_trans := fun huw hwz _ ↦ (eS _).injective (by simp [eS, rel.starEquiv_trans huw hwz])
    target_rel := fun {u w} h s ↦ by
      change rel.vertSetoid.r (eS u s).1 ((eS w) ((eS w).symm (rel.starEquiv h (eS u s)))).1
      rw [(eS w).apply_symm_apply]; exact rel.target_rel h (eS u s) }
private lemma inner_notMem_root {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (i : Fin N) :
    Quiver.FocalCycleQuiver.inner i ∉ ({.root} : Set (Quiver.FocalCycleQuiver hN k)) :=
  fun h ↦ by cases Set.mem_singleton_iff.mp h
private lemma outer_notMem_root {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (i : Fin N) :
    Quiver.FocalCycleQuiver.outer i ∉ ({.root} : Set (Quiver.FocalCycleQuiver hN k)) :=
  fun h ↦ by cases Set.mem_singleton_iff.mp h
/-- Counterexample for `k = ![1, 2, 1]` (`N = 3`): `k` has positive entries, is non-periodic, and
is not `IsFullOfOnes`, yet `k` is `IsCyclicallyFullOfOnes` (`s = 1`) and both
`Quiver.FocalCycleQuiver hN k` and its non-root complement subquiver are reducible. -/
theorem focalCycle_oneTwoOne_not_fullOfOnes_and_reducible :
    let hN : 1 ≤ 3 := by omega
    let k : Fin 3 → ℕ := ![1, 2, 1]
    (∀ i : Fin 3, 1 ≤ k i) ∧ ¬ IsPeriodicSeq k ∧ ¬ IsFullOfOnes k ∧ IsCyclicallyFullOfOnes k ∧
      ¬ Quiver.IsNonRedundant (Quiver.FocalCycleQuiver hN k) ∧
      ¬ Quiver.IsNonRedundant (Quiver.ComplSubquiver
        ({Quiver.FocalCycleQuiver.root (hN := hN) (k := k)} : Set _)) := by
  intro hN k; have hk : ∀ i : Fin 3, 1 ≤ k i := fun i ↦ by fin_cases i <;> decide
  have hOnes1 : ∀ i : Fin 3, ((1 : Fin 3) + 1) - i ≠ i → k i = 1 := fun i hi ↦ by
    fin_cases i; exacts [rfl, (hi rfl).elim, rfl]
  let rel := Quiver.necRelOfStarBij _ (foldedProj_star_bijective hN k hk 1 hOnes1)
  refine ⟨hk, ?_, fun hfull ↦ by have h1 := hfull 1 (by decide) (by decide); simp [k] at h1,
    ⟨1, (isFullOfOnes_shift_iff 1).mpr hOnes1⟩,
    fun hNR ↦ (nomatch hNR rel (.outer 0) (.inner 2) rfl),
    fun hNRC ↦ (nomatch congrArg Subtype.val
      (hNRC (restrictNecRelComplRoot (isEmpty_hom_focalCycleRoot hN k) rel)
        ⟨.outer 0, outer_notMem_root hN k 0⟩ ⟨.inner 2, inner_notMem_root hN k 2⟩ rfl))⟩
  rintro ⟨m, hm1, hm3, hper⟩; interval_cases m
  exacts [by have h0 := hper 0; simp [k] at h0, by have h1 := hper 1; simp [k] at h1]
/-- If `k : Fin N → ℕ` (`N ≥ 1`, `∀ i, 1 ≤ k i`) is neither periodic nor cyclically full of ones,
then `Quiver.ComplSubquiver ({.root} : Set _)` in `Quiver.FocalCycleQuiver hN k` is
non-redundant. -/
theorem isNonRedundant_complRoot_focalCycleQuiver_of_not_cyclicallyFullOfOnes
    {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (hk : ∀ i, 1 ≤ k i)
    (hNP : ¬ IsPeriodicSeq k) (hNC : ¬ IsCyclicallyFullOfOnes k) :
    Quiver.IsNonRedundant (Quiver.ComplSubquiver
      ({Quiver.FocalCycleQuiver.root (hN := hN) (k := k)} : Set _)) := by
  have : NeZero N := ⟨by omega⟩
  let S0 : Set (Quiver.FocalCycleQuiver hN k) := {Quiver.FocalCycleQuiver.root}
  let eIncl (u : Quiver.ComplSubquiver S0) : Quiver.Star u ≃ Quiver.Star u.1 :=
    Equiv.ofBijective _ (complRoot_incl_star_bijective (isEmpty_hom_focalCycleRoot hN k) u)
  let vC (i : Fin N) : Quiver.ComplSubquiver S0 := ⟨.inner i, inner_notMem_root hN k i⟩
  let wC (i : Fin N) : Quiver.ComplSubquiver S0 := ⟨.outer i, outer_notMem_root hN k i⟩
  have hcard_v (i : Fin N) : Nat.card (Quiver.Star (vC i)) = k i :=
    (Nat.card_congr ((eIncl (vC i)).trans (focalStarInnerEquiv hN k i))).trans (Nat.card_fin _)
  have hcard_w (i : Fin N) : Nat.card (Quiver.Star (wC i)) = k i :=
    (Nat.card_congr ((eIncl (wC i)).trans
      ((focalStarOuterEquiv hN k i).trans (finSubOneSumUnitEquiv (hk i))))).trans (Nat.card_fin _)
  have htar_v (i : Fin N) (t : Quiver.Star (vC i)) : t.1 = vC (i + 1) := Subtype.ext <| by
    obtain ⟨_, ha⟩ := (focalStarInnerEquiv hN k i).symm.surjective (eIncl _ t)
    exact (show t.1.1 = (eIncl (vC i) t).1 from rfl).trans (ha ▸ rfl)
  have htar_w (i : Fin N) (t : Quiver.Star (wC i)) : t.1 = vC (i + 1) ∨ t.1 = wC (i - 1) := by
    obtain ⟨_ | ⟨⟩, ha⟩ := (focalStarOuterEquiv hN k i).symm.surjective (eIncl (wC i) t)
    exacts [.inl (Subtype.ext ((show t.1.1 = (eIncl _ t).1 from rfl).trans (ha ▸ rfl))),
      .inr (Subtype.ext ((show t.1.1 = (eIncl _ t).1 from rfl).trans (ha ▸ rfl)))]
  let sV (a : Fin N) : Quiver.Star (vC a) := ⟨vC (a + 1), Quiver.ComplSubquiver.ofHom
    (inner_notMem_root hN k a) (inner_notMem_root hN k _)
    ((focalStarInnerEquiv hN k a).symm ⟨0, hk a⟩).2⟩
  let sW (a : Fin N) : Quiver.Star (wC a) := ⟨wC (a - 1), Quiver.ComplSubquiver.ofHom
    (outer_notMem_root hN k _) (outer_notMem_root hN k _)
    ((focalStarOuterEquiv hN k a).symm (.inr ())).2⟩
  intro rel
  have hv_inj {i j : Fin N} (hij : rel.vertSetoid.r (vC i) (vC j)) : i = j :=
    eq_of_step_rel (R := fun a b ↦ rel.vertSetoid.r (vC a) (vC b)) hNP
      (fun a b h ↦ (htar_v b (rel.starEquiv h (sV a))) ▸ rel.target_rel h (sV a))
      (fun a b h ↦ by rw [← hcard_v a, ← hcard_v b]; exact Nat.card_congr (rel.starEquiv h)) hij
  have h_not_wv {j m : Fin N} (hjm : rel.vertSetoid.r (wC j) (vC m)) : False := by
    have hiter (r : ℕ) : rel.vertSetoid.r (wC (j - Fin.ofNat N r)) (vC (m + Fin.ofNat N r)) := by
      induction r with
      | zero => change rel.vertSetoid.r (wC (j - 0)) (vC (m + 0)); simpa using hjm
      | succ r ih =>
        rw [fin_ofNat_succ, sub_add_eq_sub_sub, ← add_assoc]
        exact (htar_v _ (rel.starEquiv ih (sW _))) ▸ rel.target_rel ih (sW _)
    let c := j + m
    have hall (i : Fin N) : rel.vertSetoid.r (wC i) (vC (c - i)) := by
      have hi := hiter (j - i).val
      rwa [show j - Fin.ofNat N (j - i).val = i by simp,
        show m + Fin.ofNat N (j - i).val = c - i by simp [c]; abel] at hi
    have hfix (i : Fin N) (hi2 : 2 ≤ k i) : c - i = i := by
      let s₁ : Quiver.Star (wC i) := ⟨vC (i + 1), Quiver.ComplSubquiver.ofHom
        (outer_notMem_root hN k i) (inner_notMem_root hN k _)
        ((focalStarOuterEquiv hN k i).symm (.inl ⟨0, by omega⟩)).2⟩
      have hr := rel.target_rel (hall i) s₁; rw [htar_v (c - i) (rel.starEquiv (hall i) s₁)] at hr
      exact (by abel : c - i = ((c - i) + 1) - 1).trans
        ((congrArg (· - 1) (hv_inj hr).symm).trans (by abel))
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin N, 2 ≤ k s₀ := by_contra fun h1 ↦ hNC
      (IsFullOfOnes.isCyclicallyFullOfOnes hN fun i _ _ ↦ by
        have := not_exists.mp h1 i; have := hk i; omega)
    have hc : c = s₀ + s₀ := (by abel : c = (c - s₀) + s₀).trans (congrArg (· + s₀) (hfix s₀ hs₀))
    exact hNC ⟨s₀, (isFullOfOnes_shift_iff s₀).mpr fun i hi ↦ by_contra fun hne1 ↦
      hi (hc ▸ hfix i (by have := hk i; omega))⟩
  have hw_inj {i j : Fin N} (hij : rel.vertSetoid.r (wC i) (wC j)) : i = j := by
    have hw_iter {a b : Fin N} (hab : rel.vertSetoid.r (wC a) (wC b)) (r : ℕ) :
        rel.vertSetoid.r (wC (a - Fin.ofNat N r)) (wC (b - Fin.ofNat N r)) := by
      induction r with
      | zero => change rel.vertSetoid.r (wC (a - 0)) (wC (b - 0)); simpa using hab
      | succ r ih =>
        rw [fin_ofNat_succ, sub_add_eq_sub_sub, sub_add_eq_sub_sub]
        have hrel := rel.target_rel ih (sW _)
        exact (htar_w _ (rel.starEquiv ih (sW _))).elim
          (fun htv ↦ (h_not_wv (htv ▸ hrel)).elim) (· ▸ hrel)
    have hN1 : Fin.ofNat N (N - 1) = (0 : Fin N) - 1 :=
      (Fin.ext (Nat.mod_eq_of_lt (Nat.sub_lt hN Nat.zero_lt_one))).trans
        (fin_zero_sub_one_eq hN).symm
    refine eq_of_step_rel (R := fun a b ↦ rel.vertSetoid.r (wC a) (wC b)) hNP (fun a b hab ↦ ?_)
      (fun a b hab ↦ by rw [← hcard_w a, ← hcard_w b]; exact Nat.card_congr (rel.starEquiv hab)) hij
    have hr := hw_iter hab (N - 1)
    rwa [show a - Fin.ofNat N (N - 1) = a + 1 by rw [hN1]; abel,
      show b - Fin.ofNat N (N - 1) = b + 1 by rw [hN1]; abel] at hr
  rintro ⟨u, hu⟩ ⟨w, hw⟩ h
  induction u using Quiver.FocalCycleQuiver.casesOn' <;>
    induction w using Quiver.FocalCycleQuiver.casesOn' <;>
    try exact (hu (Set.mem_singleton _)).elim
  exacts [(hw (Set.mem_singleton _)).elim,
    Subtype.ext (congrArg Quiver.FocalCycleQuiver.inner (hv_inj h)),
    (h_not_wv (rel.vertSetoid.iseqv.symm h)).elim, (hw (Set.mem_singleton _)).elim,
    (h_not_wv h).elim, Subtype.ext (congrArg Quiver.FocalCycleQuiver.outer (hw_inj h))]
/-- If `k : Fin N → ℕ` (`N ≥ 1`, `∀ i, 1 ≤ k i`) is neither periodic nor cyclically full of ones,
then `Quiver.FocalCycleQuiver hN k` is non-redundant. -/
theorem isNonRedundant_focalCycleQuiver_of_not_cyclicallyFullOfOnes
    {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (hk : ∀ i, 1 ≤ k i)
    (hNP : ¬ IsPeriodicSeq k) (hNC : ¬ IsCyclicallyFullOfOnes k) :
    Quiver.IsNonRedundant (Quiver.FocalCycleQuiver hN k) := by
  have : NeZero N := ⟨by omega⟩
  have hNRC := isNonRedundant_complRoot_focalCycleQuiver_of_not_cyclicallyFullOfOnes hN k hk hNP hNC
  intro rel; let relC := restrictNecRelComplRoot (isEmpty_hom_focalCycleRoot hN k) rel
  have hne {u w : Quiver.FocalCycleQuiver hN k} (hu : u ≠ .root) (hw : w ≠ .root)
      (h : rel.vertSetoid.r u w) : u = w := congrArg Subtype.val
    (hNRC relC ⟨u, Set.mem_singleton_iff.not.mpr hu⟩ ⟨w, Set.mem_singleton_iff.not.mpr hw⟩ h)
  have hroot {u : Quiver.FocalCycleQuiver hN k} (hu : u ≠ .root)
      (h : rel.vertSetoid.r .root u) : False := by
    have hcard_r : Nat.card (Quiver.Star (Quiver.FocalCycleQuiver.root (hN := hN) (k := k))) =
        k (Fin.ofNat N 0) + 1 := by
      rw [Nat.card_congr (focalStarRootEquiv hN k), Nat.card_eq_fintype_card]; simp
    let j₂ : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
    let sOut := (focalStarRootEquiv hN k).symm (.inr ()); let t := rel.starEquiv h sOut
    have ht_eq : t.1 = .outer j₂ := (hne (outer_notMem_root hN k j₂)
      (fun hR ↦ (isEmpty_hom_focalCycleRoot hN k u).false (hR ▸ t.2)) (rel.target_rel h sOut)).symm
    have hhom : Nonempty (u ⟶ .outer j₂) := ⟨ht_eq ▸ t.2⟩
    induction u using Quiver.FocalCycleQuiver.casesOn' with
    | root => exact hu rfl | inner _ => exact Empty.elim hhom.some
    | outer i =>
      have hcard_u : Nat.card (Quiver.Star (Quiver.FocalCycleQuiver.outer
          (hN := hN) (k := k) i)) = k i :=
        (Nat.card_congr ((focalStarOuterEquiv hN k i).trans (finSubOneSumUnitEquiv (hk i)))).trans
          (Nat.card_fin _)
      have hdeg : k (Fin.ofNat N 0) + 1 = k i := by
        rw [← hcard_r, ← hcard_u]; exact Nat.card_congr (rel.starEquiv h)
      obtain ⟨e⟩ := hhom; by_cases hij : j₂ = i - 1
      · have hij' : (0 : Fin N) - 1 = i - 1 := (fin_zero_sub_one_eq hN).trans hij
        have hi0 : i = Fin.ofNat N 0 := (by abel : i = (i - 1) + 1).trans
          ((congrArg (· + 1) hij'.symm).trans (by rw [sub_add_cancel]; rfl))
        rw [hi0] at hdeg; omega
      · exact elimIteEmpty hij e
  intro u w h; by_cases hu : u = .root <;> by_cases hw : w = .root
  exacts [hu.trans hw.symm, (hroot hw (hu ▸ h)).elim,
    (hroot hu (hw ▸ rel.vertSetoid.iseqv.symm h)).elim, hne hu hw h]
/-- If `k : Fin N → ℕ` (`N ≥ 1`, `∀ i, 1 ≤ k i`) has `1 < k (Fin.ofNat N 0)` and is neither
periodic nor `IsFullOfOnes`, then `Quiver.FocalCycleQuiver hN k` is non-redundant. -/
theorem isNonRedundant_focalCycleQuiver_of_not_fullOfOnes
    {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (hk : ∀ i, 1 ≤ k i)
    (hk0 : have : NeZero N := ⟨by omega⟩; 1 < k (Fin.ofNat N 0))
    (hNP : ¬ IsPeriodicSeq k) (hNF : ¬ IsFullOfOnes k) :
    Quiver.IsNonRedundant (Quiver.FocalCycleQuiver hN k) :=
  isNonRedundant_focalCycleQuiver_of_not_cyclicallyFullOfOnes hN k hk hNP fun hC ↦
    hNF ((isCyclicallyFullOfOnes_iff_isFullOfOnes_of_one_lt_zero hN hk0).mp hC)

private lemma exists_circular_necQuotient_of_center {N : ℕ} (hN : 1 ≤ N) [NeZero N] (k : Fin N → ℕ)
    (hk : ∀ i, 1 ≤ k i) (s : Fin N) (hOnes : ∀ i : Fin N, (s + s) - i ≠ i → k i = 1) :
    ∃ (rel : Quiver.NonEdgeCollapsingRel (Quiver.FocalCycleQuiver hN k))
      (cyc : Fin N ≃ Quiver.ComplSubquiver
        ({Quiver.NecQuotient.mk rel Quiver.FocalCycleQuiver.root} : Set (Quiver.NecQuotient rel))),
      (∀ x : Quiver.NecQuotient rel, IsEmpty (x ⟶ Quiver.NecQuotient.mk rel .root)) ∧
      (∀ i : Fin N, Nonempty ((cyc i).1 ⟶ (cyc (i + 1)).1)) ∧
      (∀ i j : Fin N, Nonempty ((cyc i).1 ⟶ (cyc j).1) → j = i + 1) ∧
      (∀ x : Quiver.NecQuotient rel, Nonempty (Quiver.NecQuotient.mk rel .root ⟶ x) →
        x = (cyc (Fin.ofNat N 1)).1 ∨ x = (cyc ((s + s) + 1)).1) ∧
      HasActualLabelling (Quiver.NecQuotient rel) (Quiver.NecQuotient.mk rel .root) ∧
      (¬ IsPeriodicSeq k → Quiver.IsNonRedundant (Quiver.NecQuotient rel)) := by
  obtain ⟨rel, ψ, hobj, _⟩ := Quiver.necQuotientEquivOfSurjectiveStarBij _
    (foldedProj_surjective hN k hk s hOnes) (foldedProj_star_bijective hN k hk s hOnes)
  let rQ := Quiver.NecQuotient.mk rel (Quiver.FocalCycleQuiver.root (hN := hN) (k := k))
  have hrQ : ψ.objEquiv rQ = FoldedCycleQuiver.root := hobj .root
  let toCyc (i : Fin N) : Quiver.ComplSubquiver ({rQ} : Set (Quiver.NecQuotient rel)) :=
    ⟨ψ.objEquiv.symm (some i), fun hm ↦ by
      have h1 := congrArg ψ.objEquiv (Set.mem_singleton_iff.mp hm)
      rw [ψ.objEquiv.apply_symm_apply (some i), hrQ] at h1; cases h1⟩
  let cyc := Equiv.ofBijective toCyc
    ⟨fun i j h ↦ Option.some.inj (by
        have h1 := congrArg (fun z : Quiver.ComplSubquiver _ ↦ ψ.objEquiv z.1) h
        dsimp only [toCyc] at h1
        rwa [ψ.objEquiv.apply_symm_apply (some i), ψ.objEquiv.apply_symm_apply (some j)] at h1),
      fun ⟨x, hx⟩ ↦ match hψ : ψ.objEquiv x with
        | none => (hx (Set.mem_singleton_iff.mpr (ψ.objEquiv.injective (hψ.trans hrQ.symm)))).elim
        | some i => ⟨i, Subtype.ext (by dsimp [toCyc]; rw [← hψ, ψ.objEquiv.symm_apply_apply x])⟩⟩
  have hL := hasActualLabelling_of_rootedEquiv ⟨ψ, hrQ⟩
    (hasActualLabelling_of_nonempty (actualLabellingFoldedCycleQuiver hN k s hOnes))
  refine ⟨rel, cyc, hL.no_incoming_root, fun i ↦ ⟨ψ.symm.homEquiv ((iteTargetEquiv rfl _).symm
      ⟨0, hk i⟩ : FoldedCycleQuiver.cyc (hN := hN) (k := k) (s := s) i ⟶ .cyc (i + 1))⟩,
    fun i j ⟨f⟩ ↦ ?_, fun x ⟨f⟩ ↦ ?_, hL,
    fun hNP ↦ Quiver.IsNonRedundant.ofEquiv ψ (isNonRedundant_foldedCycleQuiver hN k hk hNP s)⟩
  · have f' : FoldedCycleQuiver.cyc (hN := hN) (k := k) (s := s) i ⟶ .cyc j := Quiver.homOfEq
      (ψ.homEquiv f) (ψ.objEquiv.apply_symm_apply (some i)) (ψ.objEquiv.apply_symm_apply (some j))
    exact if hj : j = i + 1 then hj else elimIteEmpty hj f'
  · have f' : FoldedCycleQuiver.root (hN := hN) (k := k) (s := s) ⟶ ψ.objEquiv x :=
      Quiver.homOfEq (ψ.homEquiv f) hrQ rfl
    rcases hψ : ψ.objEquiv x with _ | j; · rw [hψ] at f'; exact Empty.elim f'
    rw [hψ] at f'; rcases f' with e₁ | e₂
    · exact if hj : j = Fin.ofNat N 1 then hj ▸ .inl
        (ψ.objEquiv.injective (hψ.trans (ψ.objEquiv.apply_symm_apply _).symm))
        else elimIteEmpty hj e₁
    · exact if hj : j = (s + s) + 1 then hj ▸ .inr
        (ψ.objEquiv.injective (hψ.trans (ψ.objEquiv.apply_symm_apply _).symm))
        else elimIteEmpty hj e₂
/-- If `k : Fin N → ℕ` (`N ≥ 1`, `∀ i, 1 ≤ k i`) is cyclically full of ones, then
`Quiver.FocalCycleQuiver hN k` admits a circular non-edge-collapsing quotient whose non-root
subquiver is a directed `N`-cycle (`i ↦ i + 1`), carrying an actual labelling and non-redundant
whenever `k` is non-periodic. -/
theorem exists_circular_necQuotient_of_isCyclicallyFullOfOnes
    {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (hk : ∀ i, 1 ≤ k i) (hCF : IsCyclicallyFullOfOnes k) :
    have : NeZero N := ⟨by omega⟩
    ∃ (rel : Quiver.NonEdgeCollapsingRel (Quiver.FocalCycleQuiver hN k))
      (cyc : Fin N ≃ Quiver.ComplSubquiver
        ({Quiver.NecQuotient.mk rel Quiver.FocalCycleQuiver.root} : Set (Quiver.NecQuotient rel))),
      (∀ x : Quiver.NecQuotient rel, IsEmpty (x ⟶ Quiver.NecQuotient.mk rel .root)) ∧
      (∀ i : Fin N, Nonempty ((cyc i).1 ⟶ (cyc (i + 1)).1)) ∧
      (∀ i j : Fin N, Nonempty ((cyc i).1 ⟶ (cyc j).1) → j = i + 1) ∧
      HasActualLabelling (Quiver.NecQuotient rel) (Quiver.NecQuotient.mk rel .root) ∧
      (¬ IsPeriodicSeq k → Quiver.IsNonRedundant (Quiver.NecQuotient rel)) := by
  have : NeZero N := ⟨by omega⟩; obtain ⟨s, hs⟩ := hCF
  have ⟨rel, cyc, h0, h1, h2, _, hL, hNR⟩ :=
    exists_circular_necQuotient_of_center hN k hk s ((isFullOfOnes_shift_iff s).mp hs)
  exact ⟨rel, cyc, h0, h1, h2, hL, hNR⟩
/-- If `k : Fin N → ℕ` (`N ≥ 1`, `∀ i, 1 ≤ k i`) is `IsFullOfOnes`, then
`Quiver.FocalCycleQuiver hN k` reduces via a non-edge-collapsing relation to a circular graph
whose root has outgoing arrows exclusively into cycle vertex `1`, carrying an actual labelling and
non-redundant whenever `k` is non-periodic. -/
theorem exists_circular_necQuotient_of_isFullOfOnes
    {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) (hk : ∀ i, 1 ≤ k i) (hF : IsFullOfOnes k) :
    have : NeZero N := ⟨by omega⟩
    ∃ (rel : Quiver.NonEdgeCollapsingRel (Quiver.FocalCycleQuiver hN k))
      (cyc : Fin N ≃ Quiver.ComplSubquiver
        ({Quiver.NecQuotient.mk rel Quiver.FocalCycleQuiver.root} : Set (Quiver.NecQuotient rel))),
      (∀ x : Quiver.NecQuotient rel, IsEmpty (x ⟶ Quiver.NecQuotient.mk rel .root)) ∧
      (∀ i : Fin N, Nonempty ((cyc i).1 ⟶ (cyc (i + 1)).1)) ∧
      (∀ i j : Fin N, Nonempty ((cyc i).1 ⟶ (cyc j).1) → j = i + 1) ∧
      (∀ x : Quiver.NecQuotient rel,
        Nonempty (Quiver.NecQuotient.mk rel .root ⟶ x) → x = (cyc (Fin.ofNat N 1)).1) ∧
      HasActualLabelling (Quiver.NecQuotient rel) (Quiver.NecQuotient.mk rel .root) ∧
      (¬ IsPeriodicSeq k → Quiver.IsNonRedundant (Quiver.NecQuotient rel)) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨rel, cyc, h0, h1, h2, h3, hL, hNR⟩ := exists_circular_necQuotient_of_center hN k hk 0
    ((isFullOfOnes_shift_iff 0).mp (by simpa using hF))
  exact ⟨rel, cyc, h0, h1, h2, fun x hx ↦ (h3 x hx).elim id (fun h ↦
    ((by change ((0 : Fin N) + 0) + 1 = (1 : Fin N); abel :
      ((0 : Fin N) + 0) + 1 = Fin.ofNat N 1)) ▸ h), hL, hNR⟩
end FoldedCycleProofs

/-! ### 4. Minimal-Period Quotient Reduction and Actual Labellings of Focal-Tree Graphs -/

section MinimalPeriodAndActualLabelling
private def modPeriod {N M : ℕ} [NeZero M] (i : Fin N) : Fin M := Fin.ofNat M i.val
private lemma modPeriod_add_one {N M : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N) (i : Fin N) :
    modPeriod (M := M) (i + 1) = modPeriod i + 1 := Fin.ext (by
  change ((i.val + 1 % N) % N) % M = (i.val % M + 1 % M) % M
  rw [Nat.mod_mod_of_dvd _ hMN, Nat.add_mod, Nat.mod_mod_of_dvd _ hMN, ← Nat.add_mod])
private lemma modPeriod_sub_one {N M : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N) (i : Fin N) :
    modPeriod (M := M) (i - 1) = modPeriod i - 1 := by
  have h1 := modPeriod_add_one hMN (i - 1); rw [show (i - 1) + 1 = i by abel] at h1
  exact (by abel : modPeriod (M := M) (i - 1) = (modPeriod (i - 1) + 1) - 1).trans
    (congrArg (· - 1) h1.symm)
private def periodObj {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (k : Fin N → ℕ) (k' : Fin M → ℕ) :
    Quiver.FocalCycleQuiver hN k → Quiver.FocalCycleQuiver hM k' :=
  have : NeZero M := ⟨by omega⟩; fun v ↦ Quiver.FocalCycleQuiver.casesOn' v .root
    (fun i ↦ .inner (modPeriod i)) (fun i ↦ .outer (modPeriod i))
private def periodStarEquiv {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) [NeZero N] [NeZero M]
    (k : Fin N → ℕ) (k' : Fin M → ℕ)
    (hk0 : k (Fin.ofNat N 0) = k' (Fin.ofNat M 0)) (hki : ∀ i : Fin N, k i = k' (modPeriod i))
    (v : Quiver.FocalCycleQuiver hN k) :
    Quiver.Star v ≃ Quiver.Star (periodObj hN hM k k' v) :=
  Quiver.FocalCycleQuiver.casesOn'
    (motive := fun u ↦ Quiver.Star u ≃ Quiver.Star (periodObj hN hM k k' u)) v
    ((focalStarRootEquiv hN k).trans
      ((Equiv.sumCongr (finCongr hk0) (Equiv.refl Unit)).trans (focalStarRootEquiv hM k').symm))
    (fun i ↦ (focalStarInnerEquiv hN k i).trans
      ((finCongr (hki i)).trans (focalStarInnerEquiv hM k' (modPeriod i)).symm))
    (fun i ↦ (focalStarOuterEquiv hN k i).trans
      ((Equiv.sumCongr (finCongr (congrArg (· - 1) (hki i))) (Equiv.refl Unit)).trans
        (focalStarOuterEquiv hM k' (modPeriod i)).symm))
private lemma periodStarEquiv_tar {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) [NeZero N] [NeZero M]
    (hMN : M ∣ N) (k : Fin N → ℕ) (k' : Fin M → ℕ)
    (hk0 : k (Fin.ofNat N 0) = k' (Fin.ofNat M 0)) (hki : ∀ i : Fin N, k i = k' (modPeriod i))
    (v : Quiver.FocalCycleQuiver hN k) (t : Quiver.Star v) :
    (periodStarEquiv hN hM k k' hk0 hki v t).1 = periodObj hN hM k k' t.1 := by
  induction v using Quiver.FocalCycleQuiver.casesOn' with
  | root =>
    obtain ⟨_ | ⟨⟩, rfl⟩ := (focalStarRootEquiv hN k).symm.surjective t <;> simp only
      [periodStarEquiv, Quiver.FocalCycleQuiver.casesOn'_root, Equiv.coe_trans,
        Function.comp_apply, Equiv.apply_symm_apply]
    · exact congrArg Quiver.FocalCycleQuiver.inner (Fin.ext (Nat.mod_mod_of_dvd 1 hMN).symm)
    · change Quiver.FocalCycleQuiver.outer ⟨M - 1, Nat.sub_lt hM Nat.zero_lt_one⟩ =
        .outer (modPeriod ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩)
      rw [← fin_zero_sub_one_eq hM, ← fin_zero_sub_one_eq hN, modPeriod_sub_one hMN 0]; rfl
  | inner i =>
    obtain ⟨_, rfl⟩ := (focalStarInnerEquiv hN k i).symm.surjective t
    simp only [periodStarEquiv, Quiver.FocalCycleQuiver.casesOn'_inner, Equiv.coe_trans,
      Function.comp_apply, Equiv.apply_symm_apply]
    exact congrArg Quiver.FocalCycleQuiver.inner (modPeriod_add_one hMN i).symm
  | outer i =>
    obtain ⟨_ | ⟨⟩, rfl⟩ := (focalStarOuterEquiv hN k i).symm.surjective t <;> simp only
      [periodStarEquiv, Quiver.FocalCycleQuiver.casesOn'_outer, Equiv.coe_trans,
        Function.comp_apply, Equiv.apply_symm_apply]
    · exact congrArg Quiver.FocalCycleQuiver.inner (modPeriod_add_one hMN i).symm
    · exact congrArg Quiver.FocalCycleQuiver.outer (modPeriod_sub_one hMN i).symm
/-- For every `N ≥ 1` and sequence `k : Fin N → ℕ`, there exist a divisor `M` of `N` (`1 ≤ M ≤ N`)
and a non-edge-collapsing relation `rel` on `Quiver.FocalCycleQuiver hN k` such that
the prefix `k' (j : Fin M) := k ⟨j.val, ...⟩` is non-periodic and `Quiver.NecQuotient rel` is
isomorphic as a rooted quiver to `Quiver.FocalCycleQuiver hM k'`. -/
theorem exists_nonPeriodic_focalCycle_necQuotient {N : ℕ} (hN : 1 ≤ N) (k : Fin N → ℕ) :
    ∃ (M : ℕ) (hM : 1 ≤ M) (hMN_le : M ≤ N),
      M ∣ N ∧ ¬ IsPeriodicSeq (fun j : Fin M ↦ k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hMN_le⟩) ∧
      ∃ rel : Quiver.NonEdgeCollapsingRel (Quiver.FocalCycleQuiver hN k),
        Nonempty (Quiver.RootedEquiv (Quiver.NecQuotient rel)
          (Quiver.NecQuotient.mk rel Quiver.FocalCycleQuiver.root)
          (Quiver.FocalCycleQuiver hM
            (fun j : Fin M ↦ k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hMN_le⟩))
          Quiver.FocalCycleQuiver.root) := by
  classical
  have : NeZero N := ⟨by omega⟩
  let P (m : ℕ) : Prop := 1 ≤ m ∧ ∀ i : Fin N, k i = k (i + Fin.ofNat N m)
  have hPN : P N := ⟨hN, fun i ↦ by rw [show Fin.ofNat N N = 0 from Fin.ext (by simp), add_zero]⟩
  let M := Nat.find (⟨N, hPN⟩ : ∃ m, P m)
  obtain ⟨hM, hM_per⟩ : P M := Nat.find_spec _; have hMN_le : M ≤ N := Nat.find_min' _ hPN
  have hM_min : ∀ m < M, ¬ P m := fun _ hm ↦ Nat.find_min _ hm; have : NeZero M := ⟨by omega⟩
  have hM_mul (q : ℕ) (i : Fin N) : k i = k (i + Fin.ofNat N (q * M)) := by
    induction q with
    | zero => simp
    | succ q ih => rw [ih, (Fin.ext (by
        change ((q + 1) * M) % N = ((q * M) % N + M % N) % N; rw [← Nat.add_mod, Nat.succ_mul]) :
        Fin.ofNat N ((q + 1) * M) = Fin.ofNat N (q * M) + Fin.ofNat N M), ← add_assoc, ← hM_per]
  have hMN : M ∣ N := Nat.dvd_of_mod_eq_zero (by_contra fun hr0 ↦
    hM_min (N % M) (Nat.mod_lt N (by omega)) ⟨by omega, fun i ↦ by
      have h1 : Fin.ofNat N (N % M) + Fin.ofNat N ((N / M) * M) = 0 := Fin.ext (by
        simp only [Fin.val_add, Fin.val_ofNat, ← Nat.add_mod,
          show N % M + N / M * M = N by have := Nat.div_add_mod' N M; omega]; simp)
      have hi : (i + Fin.ofNat N (N % M)) + Fin.ofNat N ((N / M) * M) = i := by
        rw [add_assoc, h1, add_zero]
      exact (hi ▸ hM_mul (N / M) (i + Fin.ofNat N (N % M))).symm⟩)
  let k' : Fin M → ℕ := fun j ↦ k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hMN_le⟩
  have hki (i : Fin N) : k i = k' (modPeriod i) := by
    let i₀ : Fin N := ⟨i.val % M, Nat.lt_of_lt_of_le (Nat.mod_lt i.val (by omega)) hMN_le⟩
    have hi_eq : i = i₀ + Fin.ofNat N ((i.val / M) * M) := Fin.ext (by
      dsimp [i₀, Fin.add_def]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i.val % M + (i.val / M) * M = i.val by have := Nat.div_add_mod' i.val M; omega,
        Nat.mod_eq_of_lt i.isLt])
    exact (congrArg k hi_eq).trans (hM_mul (i.val / M) i₀).symm
  have hk0 : k (Fin.ofNat N 0) = k' (Fin.ofNat M 0) :=
    by simpa [modPeriod] using hki (Fin.ofNat N 0)
  have hNP' : ¬ IsPeriodicSeq k' := fun ⟨m, hm1, hmM, hper'⟩ ↦ hM_min m hmM ⟨hm1, fun i ↦ by
    have hmod : modPeriod (M := M) (i + Fin.ofNat N m) = modPeriod i + ⟨m, hmM⟩ := Fin.ext (by
      change ((i.val + m % N) % N) % M = (i.val % M + m) % M
      rw [Nat.mod_mod_of_dvd _ hMN, Nat.add_mod, Nat.mod_mod_of_dvd _ hMN]; simp [Nat.add_mod])
    rw [hki i, hper' (modPeriod i), ← hmod, ← hki (i + Fin.ofNat N m)]⟩
  obtain ⟨rel, ψ, hobj, _⟩ := Quiver.necQuotientEquivOfSurjectiveStarBij
    (prefunctorOfStarEquiv (periodObj hN hM k k')
      (periodStarEquiv hN hM k k' hk0 hki) (periodStarEquiv_tar hN hM hMN k k' hk0 hki))
    (fun w ↦ by induction w using Quiver.FocalCycleQuiver.casesOn' with
      | root => exact ⟨.root, rfl⟩
      | inner j => exact ⟨.inner ⟨j.val, Nat.lt_of_lt_of_le j.isLt hMN_le⟩,
          congrArg Quiver.FocalCycleQuiver.inner (Fin.ext (Nat.mod_eq_of_lt j.isLt))⟩
      | outer j => exact ⟨.outer ⟨j.val, Nat.lt_of_lt_of_le j.isLt hMN_le⟩,
          congrArg Quiver.FocalCycleQuiver.outer (Fin.ext (Nat.mod_eq_of_lt j.isLt))⟩)
    (prefunctorOfStarEquiv_star_bijective _ _ _)
  exact ⟨M, hM, hMN_le, hMN, hNP', rel, ⟨⟨ψ, hobj .root⟩⟩⟩
/-- Every non-redundant rooted quiver `(H, S)` with finite outgoing stars whose unfolding tree is
isomorphic to the unfolding tree of a focal unfolding cycle (`N ≥ 1`, `∀ i, 1 ≤ k i`) admits an
actual labelling. -/
theorem hasActualLabelling_of_unfolding_equiv_focalCycle
    {H : Type u} [Quiver.{v} H] [∀ u : H, Finite (Quiver.Star u)] {S : H}
    (hRoot : Quiver.IsRootedGraph H S) (hNR : Quiver.IsNonRedundant H)
    (hFocal : ∃ (N : ℕ) (hN : 1 ≤ N) (k : Fin N → ℕ), (∀ i, 1 ≤ k i) ∧
      Nonempty (Quiver.RootedEquiv (Quiver.UnfoldingVertex S) (Quiver.unfoldingRoot S)
        (Quiver.UnfoldingVertex (Quiver.FocalCycleQuiver.root (hN := hN) (k := k)))
        (Quiver.unfoldingRoot _))) : HasActualLabelling H S := by
  obtain ⟨N, hN, k, hk, ⟨e₀⟩⟩ := hFocal
  obtain ⟨M, hM, hMN_le, _, hNP', relP, ⟨eP⟩⟩ := exists_nonPeriodic_focalCycle_necQuotient hN k
  let k' : Fin M → ℕ := fun j ↦ k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hMN_le⟩
  have hk' : ∀ j : Fin M, 1 ≤ k' j := fun j ↦ hk ⟨j.val, _⟩
  have e₁ := e₀.trans ((Quiver.unfoldingEquivOfNecQuotient relP _).trans
    (Quiver.unfoldingEquivOfRootedEquiv eP))
  have pull {W : Type} [Quiver.{0} W] [∀ w : W, Finite (Quiver.Star w)] {R_W : W}
      (hRW : Quiver.IsRootedGraph W R_W) (hNRW : Quiver.IsNonRedundant W)
      (hLW : HasActualLabelling W R_W)
      (eW : Quiver.RootedEquiv (Quiver.UnfoldingVertex S) (Quiver.unfoldingRoot S)
        (Quiver.UnfoldingVertex R_W) (Quiver.unfoldingRoot R_W)) : HasActualLabelling H S := by
    obtain ⟨relH, relW, ⟨q⟩⟩ := (Quiver.unfolding_iso_iff_exists_necQuotient_iso hRoot hRW).mp ⟨eW⟩
    let eqH := rootedEquivOfBijectiveStarBij (Quiver.NecQuotient.proj relH)
      ⟨fun u w h ↦ hNR relH u w ((Quiver.NecQuotient.mk_eq_iff relH).mp h),
        Quiver.NecQuotient.mk_surjective relH⟩ (Quiver.NecQuotient.proj_star_bijective relH) S
    let eqW := rootedEquivOfBijectiveStarBij (Quiver.NecQuotient.proj relW)
      ⟨fun u w h ↦ hNRW relW u w ((Quiver.NecQuotient.mk_eq_iff relW).mp h),
        Quiver.NecQuotient.mk_surjective relW⟩ (Quiver.NecQuotient.proj_star_bijective relW) R_W
    exact hasActualLabelling_of_rootedEquiv ((eqH.trans q).trans eqW.symm) hLW
  by_cases hCF : IsCyclicallyFullOfOnes k'
  · have : NeZero M := ⟨by omega⟩; obtain ⟨s, hs⟩ := hCF
    have hOnes := (isFullOfOnes_shift_iff s).mp hs; let φ := foldedProj hM k' hk' s hOnes
    exact pull (fun w ↦ by obtain ⟨u, rfl⟩ := foldedProj_surjective hM k' hk' s hOnes w; exact
        ⟨φ.mapPath (isRootedGraph_focalCycleQuiver hM k' hk' u).some⟩)
      (isNonRedundant_foldedCycleQuiver hM k' hk' hNP' s)
      (hasActualLabelling_of_nonempty (actualLabellingFoldedCycleQuiver hM k' s hOnes))
      (e₁.trans (Quiver.unfoldingEquivOfStarBij φ
        (foldedProj_star_bijective hM k' hk' s hOnes) .root))
  · exact pull (isRootedGraph_focalCycleQuiver hM k' hk')
      (isNonRedundant_focalCycleQuiver_of_not_cyclicallyFullOfOnes hM k' hk' hNP' hCF)
      (hasActualLabelling_focalCycleQuiver hM k' hk') e₁
/-- Any rooted quiver `(H, S)` with finite outgoing stars whose unfolding tree is isomorphic to the
unfolding tree of a focal unfolding cycle (`N ≥ 1`, `∀ i, 1 ≤ k i`) admits an actual labelling. -/
theorem hasActualLabelling_of_unfolding_equiv_focalCycle_of_isRootedGraph
    {H : Type u} [Quiver.{v} H] [∀ u : H, Finite (Quiver.Star u)] {S : H}
    (hRoot : Quiver.IsRootedGraph H S)
    (hFocal : ∃ (N : ℕ) (hN : 1 ≤ N) (k : Fin N → ℕ), (∀ i, 1 ≤ k i) ∧
      Nonempty (Quiver.RootedEquiv (Quiver.UnfoldingVertex S) (Quiver.unfoldingRoot S)
        (Quiver.UnfoldingVertex (Quiver.FocalCycleQuiver.root (hN := hN) (k := k)))
        (Quiver.unfoldingRoot _))) : HasActualLabelling H S := by
  let rel := Quiver.coarsestNecRel H
  have hNRQ : Quiver.IsNonRedundant (Quiver.NecQuotient rel) :=
    (Quiver.isNonRedundant_iff_unfolding_injective _).mpr fun x y ⟨exy⟩ ↦ by
      obtain ⟨u, rfl⟩ := Quiver.NecQuotient.mk_surjective rel x
      obtain ⟨w, rfl⟩ := Quiver.NecQuotient.mk_surjective rel y
      exact (Quiver.NecQuotient.mk_eq_iff rel).mpr
        ⟨((Quiver.unfoldingEquivOfNecQuotient rel u).trans exy).trans
          (Quiver.unfoldingEquivOfNecQuotient rel w).symm⟩
  obtain ⟨N, hN, k, hk, ⟨e₀⟩⟩ := hFocal
  exact hasActualLabelling_of_necQuotient hRoot rel
    (hasActualLabelling_of_unfolding_equiv_focalCycle (Quiver.NecQuotient.isRootedGraph rel hRoot)
      hNRQ ⟨N, hN, k, hk, ⟨(Quiver.unfoldingEquivOfNecQuotient rel S).symm.trans e₀⟩⟩)
end MinimalPeriodAndActualLabelling
end Papers.arxiv_2507_07503
