module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshi Chen, Manuel Kauers, "Flip Graphs
   for Polynomial Multiplication", arXiv:2502.06264, https://arxiv.org/abs/2502.06264. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06264.Defs

import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flip-Graph Building Blocks, Lemma B, and Lemma C

Multiset flip-path primitives, the slice-dimension lower bound invariant, Lemma B
(`\label{B}`, `main.tex:486-529`, sharp repair + lower bound + counterexample to the literal
bound), and Lemma C (`\label{C}`, `main.tex:531-571`) for Shaoshi Chen and Manuel Kauers,
*Flip Graphs for Polynomial Multiplication* (`arXiv:2502.06264`).

## Main definitions

- `Papers.arxiv_2502_06264.FlipPathMultiset`: multiset-level flip/reduction paths lifting
  directly to `FlipPath`.
- `Papers.arxiv_2502_06264.sliceSpan`, `Papers.arxiv_2502_06264.lastSliceMap`: slice-span
  subspace and extraction of the `c^{(n+m)}`-slice.
- `Papers.arxiv_2502_06264.lemmaBTargetRep`: target tensor representation of Lemma B.
- `Papers.arxiv_2502_06264.lemmaCSourceRep`, `Papers.arxiv_2502_06264.lemmaCTargetRep`:
  source and target tensor representations of Lemma C.

## Main results

- `Papers.arxiv_2502_06264.lemma_B_repaired`: sharp repaired Lemma B (`n * m + n + m` flips).
- `Papers.arxiv_2502_06264.lemma_B_lower_bound`: matching lower bound (`≥ n * m + n + m` flips)
  whenever `x_{n+m} ≠ 0`.
- `Papers.arxiv_2502_06264.lemma_B_literal_counterexample`: counterexample to the literal
  bound `nm + (n-1)(m-1) + n` at `n = 1, m = 1`, `K = ℚ`.
- `Papers.arxiv_2502_06264.lemma_B_literal_of_large`: recovery of the literal bound for
  `3 ≤ n`, `2 ≤ m`.
- `Papers.arxiv_2502_06264.lemma_C`: faithful Lemma C (`2 * n + 1` flips), derived from the
  subset-indexed `lemma_C_finset_multiset`.
-/

public section

namespace Papers.arxiv_2502_06264

open scoped TensorProduct
open Polynomial

/-! ### 1. Multiset-Level Flip Paths and Reusable Multi-Step Primitives -/

section MultisetPaths

variable (K : Type*) {U V W : Type*}
variable [CommRing K] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
variable [Module K U] [Module K V] [Module K W]

/-- A flip-graph path at the multiset level, tracking flip and reduction counts without needing
intermediate `TensorRep` proofs. -/
inductive FlipPathMultiset :
    Multiset (U ⊗[K] V ⊗[K] W) → Multiset (U ⊗[K] V ⊗[K] W) → ℕ → ℕ → Prop
  | refl (s : Multiset (U ⊗[K] V ⊗[K] W)) : FlipPathMultiset s s 0 0
  | flip {s₁ s₂ s₃ : Multiset (U ⊗[K] V ⊗[K] W)} {f r : ℕ} :
      IsFlipMultiset K s₁ s₂ → FlipPathMultiset s₂ s₃ f r → FlipPathMultiset s₁ s₃ (f + 1) r
  | red {s₁ s₂ s₃ : Multiset (U ⊗[K] V ⊗[K] W)} {f r : ℕ} :
      IsReductionMultiset K s₁ s₂ → FlipPathMultiset s₂ s₃ f r → FlipPathMultiset s₁ s₃ f (r + 1)

/-- Single multiset flip step. -/
theorem FlipPathMultiset.single_flip {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)}
    (h : IsFlipMultiset K s₁ s₂) : FlipPathMultiset K s₁ s₂ 1 0 :=
  FlipPathMultiset.flip h (FlipPathMultiset.refl s₂)

/-- Single multiset reduction step. -/
theorem FlipPathMultiset.single_red {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)}
    (h : IsReductionMultiset K s₁ s₂) : FlipPathMultiset K s₁ s₂ 0 1 :=
  FlipPathMultiset.red h (FlipPathMultiset.refl s₂)

/-- Transitivity of multiset flip paths. -/
theorem FlipPathMultiset.trans {s₁ s₂ s₃ : Multiset (U ⊗[K] V ⊗[K] W)} {f₁ r₁ f₂ r₂ : ℕ}
    (p : FlipPathMultiset K s₁ s₂ f₁ r₁) (q : FlipPathMultiset K s₂ s₃ f₂ r₂) :
    FlipPathMultiset K s₁ s₃ (f₁ + f₂) (r₁ + r₂) := by
  induction p with
  | refl _ => simpa using q
  | flip h _ ih =>
    have h' := FlipPathMultiset.flip h (ih q)
    rwa [Nat.add_right_comm]
  | red h _ ih =>
    have h' := FlipPathMultiset.red h (ih q)
    rwa [Nat.add_right_comm]

/-- Adding a fixed context multiset on the right preserves multiset flip paths. -/
theorem FlipPathMultiset.add_right {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)} {f r : ℕ}
    (p : FlipPathMultiset K s₁ s₂ f r) (ctx : Multiset (U ⊗[K] V ⊗[K] W)) :
    FlipPathMultiset K (s₁ + ctx) (s₂ + ctx) f r := by
  induction p with
  | refl s => exact FlipPathMultiset.refl (s + ctx)
  | flip h _ ih => exact FlipPathMultiset.flip (IsFlipMultiset.add_right K h ctx) ih
  | red h _ ih => exact FlipPathMultiset.red (IsReductionMultiset.add_right K h ctx) ih

/-- Adding a fixed context multiset on the left preserves multiset flip paths. -/
theorem FlipPathMultiset.add_left (ctx : Multiset (U ⊗[K] V ⊗[K] W))
    {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)} {f r : ℕ}
    (p : FlipPathMultiset K s₁ s₂ f r) :
    FlipPathMultiset K (ctx + s₁) (ctx + s₂) f r := by
  simpa [add_comm] using p.add_right K ctx

/-- Consing a fixed tensor on the left preserves multiset flip paths. -/
theorem FlipPathMultiset.cons (t : U ⊗[K] V ⊗[K] W)
    {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)} {f r : ℕ}
    (p : FlipPathMultiset K s₁ s₂ f r) :
    FlipPathMultiset K (t ::ₘ s₁) (t ::ₘ s₂) f r := by
  simpa using p.add_left K {t}

/-- A multiset flip preserves purity of all elements. -/
theorem IsFlipMultiset.all_pure {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)}
    (h : IsFlipMultiset K s₁ s₂) (hp : ∀ t ∈ s₁, IsPureTensor K t) :
    ∀ t ∈ s₂, IsPureTensor K t := by
  cases h with
  | mode1 rest u v₁ v₂ w₁ w₂ lam =>
    intro t ht
    simp only [Multiset.mem_cons] at ht
    rcases ht with rfl | rfl | hr
    · exact isPureTensor_tmul K _ _ _
    · exact isPureTensor_tmul K _ _ _
    · exact hp t (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))
  | mode2 rest u₁ u₂ v w₁ w₂ lam =>
    intro t ht
    simp only [Multiset.mem_cons] at ht
    rcases ht with rfl | rfl | hr
    · exact isPureTensor_tmul K _ _ _
    · exact isPureTensor_tmul K _ _ _
    · exact hp t (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))
  | mode3 rest u₁ u₂ v₁ v₂ w lam =>
    intro t ht
    simp only [Multiset.mem_cons] at ht
    rcases ht with rfl | rfl | hr
    · exact isPureTensor_tmul K _ _ _
    · exact isPureTensor_tmul K _ _ _
    · exact hp t (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))

/-- A multiset reduction preserves purity of all elements. -/
theorem IsReductionMultiset.all_pure {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)}
    (h : IsReductionMultiset K s₁ s₂) (hp : ∀ t ∈ s₁, IsPureTensor K t) :
    ∀ t ∈ s₂, IsPureTensor K t := by
  cases h with
  | mode1 rest u₁ u₂ v w =>
    intro t ht
    simp only [Multiset.mem_cons] at ht
    rcases ht with rfl | hr
    · exact isPureTensor_tmul K _ _ _
    · exact hp t (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))
  | mode2 rest u v₁ v₂ w =>
    intro t ht
    simp only [Multiset.mem_cons] at ht
    rcases ht with rfl | hr
    · exact isPureTensor_tmul K _ _ _
    · exact hp t (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))
  | mode3 rest u v w₁ w₂ =>
    intro t ht
    simp only [Multiset.mem_cons] at ht
    rcases ht with rfl | hr
    · exact isPureTensor_tmul K _ _ _
    · exact hp t (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))

/-- A multiset flip path preserves the sum of summands. -/
theorem FlipPathMultiset.sum_eq {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)} {f r : ℕ}
    (p : FlipPathMultiset K s₁ s₂ f r) : s₁.sum = s₂.sum := by
  induction p with
  | refl _ => rfl
  | flip h _ ih => exact (IsFlipMultiset.sum_eq K h).trans ih
  | red h _ ih => exact (IsReductionMultiset.sum_eq K h).trans ih

/-- A multiset flip path preserves purity of all summands. -/
theorem FlipPathMultiset.all_pure {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)} {f r : ℕ}
    (p : FlipPathMultiset K s₁ s₂ f r) (hp : ∀ t ∈ s₁, IsPureTensor K t) :
    ∀ t ∈ s₂, IsPureTensor K t := by
  induction p with
  | refl _ => exact hp
  | flip h _ ih => exact ih (IsFlipMultiset.all_pure K h hp)
  | red h _ ih => exact ih (IsReductionMultiset.all_pure K h hp)

/-- Lifting a `FlipPathMultiset` between the term multisets of `R₁` and `R₂` to `FlipPath`. -/
theorem FlipPathMultiset.toFlipPath {T : U ⊗[K] V ⊗[K] W} {R₁ R₂ : TensorRep K T} {f r : ℕ}
    (p : FlipPathMultiset K R₁.terms R₂.terms f r) : FlipPath K R₁ R₂ f r := by
  suffices ∀ {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)} {f r : ℕ},
      FlipPathMultiset K s₁ s₂ f r →
      ∀ (A B : TensorRep K T), A.terms = s₁ → B.terms = s₂ → FlipPath K A B f r from
    this p R₁ R₂ rfl rfl
  intro s₁ s₂ f r hp
  induction hp with
  | refl s =>
    intro A B hA hB
    have hEq : A = B := TensorRep.ext (hA.trans hB.symm)
    subst hEq
    exact FlipPath.refl A
  | @flip s₁ s₂ s₃ f r h _ ih =>
    intro A B hA hB
    let Amid : TensorRep K T :=
      ⟨s₂, IsFlipMultiset.all_pure K h (hA ▸ A.all_pure),
        (IsFlipMultiset.sum_eq K h).symm.trans (hA ▸ A.sum_eq)⟩
    have hf : IsFlip K A Amid := (isFlip_iff K).mpr (by simpa [hA, Amid] using h)
    exact FlipPath.flip hf (ih Amid B rfl hB)
  | @red s₁ s₂ s₃ f r h _ ih =>
    intro A B hA hB
    let Amid : TensorRep K T :=
      ⟨s₂, IsReductionMultiset.all_pure K h (hA ▸ A.all_pure),
        (IsReductionMultiset.sum_eq K h).symm.trans (hA ▸ A.sum_eq)⟩
    have hr : IsReduction K A Amid := (isReduction_iff K).mpr (by simpa [hA, Amid] using h)
    exact FlipPath.red hr (ih Amid B rfl hB)

/-- Converting a `FlipPath` to a `FlipPathMultiset`. -/
theorem FlipPath.toMultiset {T : U ⊗[K] V ⊗[K] W} {R₁ R₂ : TensorRep K T} {f r : ℕ}
    (p : FlipPath K R₁ R₂ f r) : FlipPathMultiset K R₁.terms R₂.terms f r := by
  induction p with
  | refl R => exact FlipPathMultiset.refl R.terms
  | flip h _ ih => exact FlipPathMultiset.flip ((isFlip_iff K).mp h) ih
  | red h _ ih => exact FlipPathMultiset.red ((isReduction_iff K).mp h) ih

/-- Applying multiset flip paths in parallel across a finite index set `s`. -/
theorem FlipPathMultiset.sum_finset {ι : Type*} (s : Finset ι)
    (F₁ F₂ : ι → Multiset (U ⊗[K] V ⊗[K] W)) (fl red : ι → ℕ)
    (h : ∀ i ∈ s, FlipPathMultiset K (F₁ i) (F₂ i) (fl i) (red i)) :
    FlipPathMultiset K (s.sum F₁) (s.sum F₂) (s.sum fl) (s.sum red) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using FlipPathMultiset.refl (K := K) 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    exact (ha'.add_right K (s.sum F₁)).trans K (hs'.add_left K (F₂ a))

/-- Applying a mode-1 chain of `m` flips to `m + 1` terms sharing first factor `u`
(eliminating `z • w_{j-1}` from `w_j` for `j = m, …, 1` and accumulating
`∑_{k ≥ j} z^{k-j} b_k`). -/
theorem flipPathMultiset_mode1_chain (u : U) (z : K) :
    ∀ (m : ℕ) (b : Fin (m + 1) → V) (w : Fin (m + 1) → W),
      FlipPathMultiset K
        ((Finset.univ : Finset (Fin (m + 1))).val.map fun j ↦ u ⊗ₜ[K] b j ⊗ₜ[K] w j)
        ((u ⊗ₜ[K] (∑ k : Fin (m + 1), z ^ (k : ℕ) • b k) ⊗ₜ[K] w 0) ::ₘ
          (Finset.univ : Finset (Fin m)).val.map fun j ↦
            u ⊗ₜ[K] (∑ r : Fin (m - j.val), z ^ (r : ℕ) • b ⟨j.val + 1 + r.val, by omega⟩) ⊗ₜ[K]
              (w j.succ - z • w j.castSucc))
        m 0
  | 0, b, w => by
    have h1 : ((Finset.univ : Finset (Fin 1)).val.map fun j ↦ u ⊗ₜ[K] b j ⊗ₜ[K] w j) =
        {u ⊗ₜ[K] b 0 ⊗ₜ[K] w 0} := by
      simp
    have h2 : ((u ⊗ₜ[K] (∑ k : Fin 1, z ^ (k : ℕ) • b k) ⊗ₜ[K] w 0) ::ₘ
        (Finset.univ : Finset (Fin 0)).val.map fun j ↦
          u ⊗ₜ[K] (∑ r : Fin (0 - j.val), z ^ (r : ℕ) • b ⟨j.val + 1 + r.val, by omega⟩) ⊗ₜ[K]
            (w j.succ - z • w j.castSucc)) = {u ⊗ₜ[K] b 0 ⊗ₜ[K] w 0} := by
      simp
    rw [h1, h2]
    exact FlipPathMultiset.refl _
  | m + 1, b, w => by
    let bTail : Fin (m + 1) → V := fun j ↦ b j.succ
    let wTail : Fin (m + 1) → W := fun j ↦ w j.succ
    have hstart :
        ((Finset.univ : Finset (Fin (m + 2))).val.map fun j ↦ u ⊗ₜ[K] b j ⊗ₜ[K] w j) =
        (u ⊗ₜ[K] b 0 ⊗ₜ[K] w 0) ::ₘ
          ((Finset.univ : Finset (Fin (m + 1))).val.map fun j ↦
            u ⊗ₜ[K] bTail j ⊗ₜ[K] wTail j) := by
      rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
      rfl
    have hIH := flipPathMultiset_mode1_chain u z m bTail wTail
    have hstep1 := hIH.cons K (u ⊗ₜ[K] b 0 ⊗ₜ[K] w 0)
    let rest : Multiset (U ⊗[K] V ⊗[K] W) :=
      (Finset.univ : Finset (Fin m)).val.map fun j ↦
        u ⊗ₜ[K] (∑ r : Fin (m - j.val), z ^ (r : ℕ) • bTail ⟨j.val + 1 + r.val, by omega⟩) ⊗ₜ[K]
          (wTail j.succ - z • wTail j.castSucc)
    have hflip : IsFlipMultiset K
        ((u ⊗ₜ[K] b 0 ⊗ₜ[K] w 0) ::ₘ
          (u ⊗ₜ[K] (∑ k : Fin (m + 1), z ^ (k : ℕ) • bTail k) ⊗ₜ[K] wTail 0) ::ₘ rest)
        ((u ⊗ₜ[K] (b 0 - (-z) • (∑ k : Fin (m + 1), z ^ (k : ℕ) • bTail k)) ⊗ₜ[K] w 0) ::ₘ
          (u ⊗ₜ[K] (∑ k : Fin (m + 1), z ^ (k : ℕ) • bTail k) ⊗ₜ[K]
            (wTail 0 + (-z) • w 0)) ::ₘ rest) :=
      IsFlipMultiset.mode1 rest u (b 0) (∑ k : Fin (m + 1), z ^ (k : ℕ) • bTail k)
        (w 0) (wTail 0) (-z)
    have hcomb := hstep1.trans K (FlipPathMultiset.single_flip K hflip)
    rw [← hstart] at hcomb
    have h0v : b 0 - (-z) • (∑ k : Fin (m + 1), z ^ (k : ℕ) • bTail k) =
        ∑ k : Fin (m + 2), z ^ (k : ℕ) • b k := by
      rw [neg_smul, sub_neg_eq_add, Finset.smul_sum]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, bTail]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, pow_succ']
    have h0w : wTail 0 + (-z) • w 0 =
        w (0 : Fin (m + 1)).succ - z • w (0 : Fin (m + 1)).castSucc := by
      simp [wTail, sub_eq_add_neg]
    have h1v : (∑ k : Fin (m + 1), z ^ (k : ℕ) • bTail k) =
        ∑ r : Fin (m + 1 - (0 : Fin (m + 1)).val),
          z ^ (r : ℕ) • b ⟨(0 : Fin (m + 1)).val + 1 + r.val, by omega⟩ := by
      simp only [Fin.val_zero, Nat.sub_zero, zero_add, bTail]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 2
      ext
      simp [Nat.add_comm]
    have htail :
        ((u ⊗ₜ[K] (∑ k : Fin (m + 1), z ^ (k : ℕ) • bTail k) ⊗ₜ[K]
          (wTail 0 + (-z) • w 0)) ::ₘ rest) =
        (Finset.univ : Finset (Fin (m + 1))).val.map fun j ↦
          u ⊗ₜ[K] (∑ r : Fin (m + 1 - j.val),
            z ^ (r : ℕ) • b ⟨j.val + 1 + r.val, by omega⟩) ⊗ₜ[K]
            (w j.succ - z • w j.castSucc) := by
      conv_rhs =>
        rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
      congr 1
      · rw [h1v, h0w]
      · refine Multiset.map_congr rfl fun j _ ↦ ?_
        dsimp [Function.comp_def, bTail, wTail]
        congr 2
        refine Finset.sum_bij
          (fun (r : Fin (m - j.val)) _ ↦
            (⟨r.val, by rw [Fin.val_succ]; omega⟩ : Fin (m + 1 - j.succ.val)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ c _ h ↦ by ext; simpa using congrArg Fin.val h)
          (fun r _ ↦ ⟨⟨r.val, by have hr := r.isLt; omega⟩,
            Finset.mem_univ _, by ext; rfl⟩)
          (fun r _ ↦ by
            congr 2
            ext
            simp; omega)
    rw [h0v, htail] at hcomb
    simpa [Nat.add_zero] using hcomb

/-- Star of `s.card` flips in mode 2 around a hub `u₀ ⊗ v ⊗ w₀` with spokes `{u_i ⊗ v ⊗ w_i}`. -/
theorem flipPathMultiset_mode2_star {ι : Type*} (s : Finset ι)
    (v : V) (u₀ : U) (w₀ : W) (u : ι → U) (w : ι → W) (lam : ι → K) :
    FlipPathMultiset K
      ((u₀ ⊗ₜ[K] v ⊗ₜ[K] w₀) ::ₘ s.val.map fun i ↦ u i ⊗ₜ[K] v ⊗ₜ[K] w i)
      (((u₀ + ∑ i ∈ s, lam i • u i) ⊗ₜ[K] v ⊗ₜ[K] w₀) ::ₘ
        s.val.map fun i ↦ u i ⊗ₜ[K] v ⊗ₜ[K] (w i - lam i • w₀))
      s.card 0 := by
  classical
  induction s using Finset.induction_on generalizing u₀ with
  | empty =>
    simpa using FlipPathMultiset.refl (K := K) {u₀ ⊗ₜ[K] v ⊗ₜ[K] w₀}
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.map_cons,
      Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    have hflip : IsFlipMultiset K
        ((u₀ ⊗ₜ[K] v ⊗ₜ[K] w₀) ::ₘ (u a ⊗ₜ[K] v ⊗ₜ[K] w a) ::ₘ
          (s.val.map fun i ↦ u i ⊗ₜ[K] v ⊗ₜ[K] w i))
        (((u₀ - (-lam a) • u a) ⊗ₜ[K] v ⊗ₜ[K] w₀) ::ₘ
          (u a ⊗ₜ[K] v ⊗ₜ[K] (w a + (-lam a) • w₀)) ::ₘ
          (s.val.map fun i ↦ u i ⊗ₜ[K] v ⊗ₜ[K] w i)) :=
      IsFlipMultiset.mode2 _ u₀ (u a) v w₀ (w a) (-lam a)
    have hstep1 := FlipPathMultiset.single_flip K hflip
    have hrest := (ih (u₀ + lam a • u a)).cons K (u a ⊗ₜ[K] v ⊗ₜ[K] (w a - lam a • w₀))
    have hmid :
        (((u₀ - (-lam a) • u a) ⊗ₜ[K] v ⊗ₜ[K] w₀) ::ₘ
          (u a ⊗ₜ[K] v ⊗ₜ[K] (w a + (-lam a) • w₀)) ::ₘ
          (s.val.map fun i ↦ u i ⊗ₜ[K] v ⊗ₜ[K] w i)) =
        ((u a ⊗ₜ[K] v ⊗ₜ[K] (w a - lam a • w₀)) ::ₘ
          ((u₀ + lam a • u a) ⊗ₜ[K] v ⊗ₜ[K] w₀) ::ₘ
          (s.val.map fun i ↦ u i ⊗ₜ[K] v ⊗ₜ[K] w i)) := by
      simp only [sub_neg_eq_add, neg_smul, ← sub_eq_add_neg]
      rw [Multiset.cons_swap]
    rw [hmid] at hstep1
    have hcomb := hstep1.trans K hrest
    have hsum : u₀ + lam a • u a + ∑ i ∈ s, lam i • u i =
        u₀ + (lam a • u a + ∑ i ∈ s, lam i • u i) := by abel
    rw [hsum, Nat.add_comm 1 s.card,
      Multiset.cons_swap (u a ⊗ₜ[K] v ⊗ₜ[K] (w a - lam a • w₀))] at hcomb
    simpa using hcomb

/-- Merging a nonempty finite family `{u_i ⊗ v ⊗ w : i ∈ s}` sharing `v` and `w` into a single
term `(∑_{i ∈ s} u_i) ⊗ v ⊗ w` in `0` flips and `s.card - 1` reductions. -/
theorem flipPathMultiset_mode1_reduce_finset {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (u : ι → U) (v : V) (w : W) :
    FlipPathMultiset K
      (s.val.map fun i ↦ u i ⊗ₜ[K] v ⊗ₜ[K] w)
      {(∑ i ∈ s, u i) ⊗ₜ[K] v ⊗ₜ[K] w}
      0 (s.card - 1) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using FlipPathMultiset.refl (K := K) {u a ⊗ₜ[K] v ⊗ₜ[K] w}
  | @cons a s ha hs' ih =>
    rw [Finset.cons_val, Multiset.map_cons, Finset.card_cons, Finset.sum_cons]
    have h1 := ih.cons K (u a ⊗ₜ[K] v ⊗ₜ[K] w)
    have hr : IsReductionMultiset K
        ((u a ⊗ₜ[K] v ⊗ₜ[K] w) ::ₘ {((∑ i ∈ s, u i) ⊗ₜ[K] v ⊗ₜ[K] w)})
        {((u a + ∑ i ∈ s, u i) ⊗ₜ[K] v ⊗ₜ[K] w)} :=
      IsReductionMultiset.mode1 0 (u a) (∑ i ∈ s, u i) v w
    have hcomb := h1.trans K (FlipPathMultiset.single_red K hr)
    have hcard : s.card - 1 + 1 = s.card := Nat.sub_add_cancel hs'.card_pos
    simpa [hcard] using hcomb

end MultisetPaths

/-! ### 2. Slice-Dimension Lower Bound Invariant for Flips -/

section SliceDim

variable {K U V W E : Type*}
variable [Field K] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup E]
variable [Module K U] [Module K V] [Module K W] [Module K E]

/-- Span of the images under `π` of all summands in `s`. -/
noncomputable def sliceSpan (π : (U ⊗[K] V ⊗[K] W) →ₗ[K] E)
    (s : Multiset (U ⊗[K] V ⊗[K] W)) : Submodule K E :=
  Submodule.span K (π '' {t | t ∈ s})

/-- Characterization of `sliceSpan` as a submodule span. -/
theorem sliceSpan_eq_span (π : (U ⊗[K] V ⊗[K] W) →ₗ[K] E)
    (s : Multiset (U ⊗[K] V ⊗[K] W)) :
    sliceSpan π s = Submodule.span K (π '' {t | t ∈ s}) := by
  rfl

/-- Any singleton span has `finrank ≤ 1`. -/
theorem finrank_span_singleton_le_one (v : E) :
    Module.finrank K (Submodule.span K ({v} : Set E)) ≤ 1 := by
  by_cases hv : v = 0
  · subst hv
    rw [Submodule.span_zero_singleton]
    simp
  · rw [finrank_span_singleton hv]

/-- Under a single flip, the dimension of `sliceSpan π` can drop by at most `1`. -/
theorem finrank_sliceSpan_le_of_flip (π : (U ⊗[K] V ⊗[K] W) →ₗ[K] E)
    [FiniteDimensional K E] {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)}
    (h : IsFlipMultiset K s₁ s₂) :
    Module.finrank K (sliceSpan π s₁) ≤ Module.finrank K (sliceSpan π s₂) + 1 := by
  have hdrop : ∀ (rest : Multiset (U ⊗[K] V ⊗[K] W)) (t₁ t₂ t₁' t₂' : U ⊗[K] V ⊗[K] W),
      t₁ + t₂ = t₁' + t₂' →
      Module.finrank K (sliceSpan π (t₁ ::ₘ t₂ ::ₘ rest)) ≤
        Module.finrank K (sliceSpan π (t₁' ::ₘ t₂' ::ₘ rest)) + 1 := by
    intro rest t₁ t₂ t₁' t₂' hsum
    have hle : sliceSpan π (t₁ ::ₘ t₂ ::ₘ rest) ≤
        sliceSpan π (t₁' ::ₘ t₂' ::ₘ rest) ⊔ Submodule.span K {π t₁} := by
      rw [sliceSpan_eq_span, Submodule.span_le]
      rintro _ ⟨t, ht, rfl⟩
      simp only [Set.mem_ofPred_eq, Multiset.mem_cons] at ht
      rcases ht with h1 | h2 | hr
      · rw [h1]
        exact Submodule.mem_sup_right (Submodule.subset_span rfl)
      · rw [h2]
        have ht₂ : π t₂ = (π t₁' + π t₂') - π t₁ := by
          have := congrArg π hsum
          simp only [map_add] at this
          exact eq_sub_of_add_eq' this
        rw [ht₂, sub_eq_add_neg]
        refine Submodule.add_mem _ (Submodule.mem_sup_left ?_)
          (Submodule.neg_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl)))
        refine Submodule.add_mem _ ?_ ?_
        · exact Submodule.subset_span ⟨t₁', by simp, rfl⟩
        · exact Submodule.subset_span ⟨t₂', by simp, rfl⟩
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨t, by simp [hr], rfl⟩)
    have hsup : Module.finrank K ↥(sliceSpan π (t₁' ::ₘ t₂' ::ₘ rest) ⊔ Submodule.span K {π t₁}) ≤
        Module.finrank K (sliceSpan π (t₁' ::ₘ t₂' ::ₘ rest)) +
          Module.finrank K (Submodule.span K ({π t₁} : Set E)) := by
      have heq := Submodule.finrank_sup_add_finrank_inf_eq
        (sliceSpan π (t₁' ::ₘ t₂' ::ₘ rest)) (Submodule.span K {π t₁})
      omega
    calc Module.finrank K (sliceSpan π (t₁ ::ₘ t₂ ::ₘ rest))
      _ ≤ Module.finrank K ↥(sliceSpan π (t₁' ::ₘ t₂' ::ₘ rest) ⊔ Submodule.span K {π t₁}) :=
          Submodule.finrank_mono hle
      _ ≤ Module.finrank K (sliceSpan π (t₁' ::ₘ t₂' ::ₘ rest)) +
            Module.finrank K (Submodule.span K ({π t₁} : Set E)) := hsup
      _ ≤ Module.finrank K (sliceSpan π (t₁' ::ₘ t₂' ::ₘ rest)) + 1 := by
          gcongr
          exact finrank_span_singleton_le_one (π t₁)
  cases h with
  | mode1 rest u v₁ v₂ w₁ w₂ lam =>
    refine hdrop rest _ _ _ _ ?_
    simp only [TensorProduct.tmul_sub, TensorProduct.sub_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    abel
  | mode2 rest u₁ u₂ v w₁ w₂ lam =>
    refine hdrop rest _ _ _ _ ?_
    simp only [TensorProduct.sub_tmul, TensorProduct.tmul_add,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    abel
  | mode3 rest u₁ u₂ v₁ v₂ w lam =>
    refine hdrop rest _ _ _ _ ?_
    simp only [TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.add_tmul,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    abel

/-- Along any flip-only path of length `f`, `sliceSpan π` can drop in dimension by at most `f`. -/
theorem finrank_sliceSpan_le_of_flipPath (π : (U ⊗[K] V ⊗[K] W) →ₗ[K] E)
    [FiniteDimensional K E] {T : U ⊗[K] V ⊗[K] W} {R₁ R₂ : TensorRep K T} {f : ℕ}
    (p : FlipPath K R₁ R₂ f 0) :
    Module.finrank K (sliceSpan π R₁.terms) ≤ Module.finrank K (sliceSpan π R₂.terms) + f := by
  generalize hr : (0 : ℕ) = r at p
  induction p with
  | refl R => simp
  | flip h _ ih =>
    have h1 := finrank_sliceSpan_le_of_flip π ((isFlip_iff K).mp h)
    have h2 := ih hr
    omega
  | red _ _ _ => omega

end SliceDim

/-! ### 3. Lemma B: Sharp Repair (`nm + n + m` Flips), Lower Bound & Counterexample -/

section LemmaB

variable (K : Type*) [Field K]

/-- Last evaluation node index `n + m : Fin (n + m + 1)`. -/
def lastIdx (n m : ℕ) : Fin (n + m + 1) :=
  ⟨n + m, Nat.lt_succ_self (n + m)⟩

@[simp]
theorem lastIdx_val (n m : ℕ) : (lastIdx n m).val = n + m := by
  rfl

/-- `lastIdx n m` coincides with `Fin.last (n + m)`. -/
theorem lastIdx_eq_last (n m : ℕ) : lastIdx n m = Fin.last (n + m) := by
  ext
  simp [lastIdx_val]

/-- Shifted second-factor sum `∑_{k = j+1}^m z^{k - (j+1)} b_k` appearing in Lemma B
(`main.tex:495`) and equation `(1)` (`main.tex:585`). -/
noncomputable def tildeB (m : ℕ) (z : K) (j : Fin m) : PolySpace K m :=
  ∑ r : Fin (m - j.val), z ^ (r : ℕ) • mono K m ⟨j.val + 1 + r.val, by omega⟩

/-- Sum expansion of `tildeB`. -/
theorem tildeB_eq_sum (m : ℕ) (z : K) (j : Fin m) :
    tildeB K m z j =
      ∑ r : Fin (m - j.val), z ^ (r : ℕ) • mono K m ⟨j.val + 1 + r.val, by omega⟩ := by
  rfl

/-- The target multiset of Lemma B (`main.tex:493-495`). -/
noncomputable def lemmaBTargetTerms (n m : ℕ) (x : Fin (n + m + 1) → K)
    (hx : Function.Injective x) : Multiset (PolyMulSpace K n m) :=
  let z := x (lastIdx n m)
  let t0 : PolyMulSpace K n m :=
    evalVec K n z ⊗ₜ[K] evalVec K m z ⊗ₜ[K]
      (∑ l : Fin (n + m + 1), lagrangePoly K n m x hx l)
  let line2 : Multiset (PolyMulSpace K n m) :=
    (Finset.univ : Finset (Fin n)).val.map fun i ↦
      mono K n i.succ ⊗ₜ[K] evalVec K m z ⊗ₜ[K]
        (∑ l : Fin (n + m),
          ((x l.castSucc) ^ (i.val + 1) - z ^ (i.val + 1)) •
            lagrangePoly K n m x hx l.castSucc)
  let line3 : Multiset (PolyMulSpace K n m) :=
    (Finset.univ : Finset (Fin (n + 1) × Fin m)).val.map fun p ↦
      mono K n p.1 ⊗ₜ[K] tildeB K m z p.2 ⊗ₜ[K]
        (∑ l : Fin (n + m),
          ((x l.castSucc) ^ (p.1.val + p.2.val) * (x l.castSucc - z)) •
            lagrangePoly K n m x hx l.castSucc)
  (t0 ::ₘ line2) + line3

/-- Explicit decomposition of `lemmaBTargetTerms`. -/
theorem lemmaBTargetTerms_eq (n m : ℕ) (x : Fin (n + m + 1) → K) (hx : Function.Injective x) :
    lemmaBTargetTerms K n m x hx =
      ((evalVec K n (x (lastIdx n m)) ⊗ₜ[K] evalVec K m (x (lastIdx n m)) ⊗ₜ[K]
          (∑ l : Fin (n + m + 1), lagrangePoly K n m x hx l)) ::ₘ
        ((Finset.univ : Finset (Fin n)).val.map fun i ↦
          mono K n i.succ ⊗ₜ[K] evalVec K m (x (lastIdx n m)) ⊗ₜ[K]
            (∑ l : Fin (n + m),
              ((x l.castSucc) ^ (i.val + 1) - (x (lastIdx n m)) ^ (i.val + 1)) •
                lagrangePoly K n m x hx l.castSucc))) +
      ((Finset.univ : Finset (Fin (n + 1) × Fin m)).val.map fun p ↦
        mono K n p.1 ⊗ₜ[K] tildeB K m (x (lastIdx n m)) p.2 ⊗ₜ[K]
          (∑ l : Fin (n + m),
            ((x l.castSucc) ^ (p.1.val + p.2.val) * (x l.castSucc - x (lastIdx n m))) •
              lagrangePoly K n m x hx l.castSucc)) := by
  rfl

private theorem multiset_sum_map_eq_bind {α γ : Type*} (m : Multiset α) (f : α → Multiset γ) :
    (m.map f).sum = m.bind f := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private theorem finset_sum_map_eq_map_prod {α β γ : Type*} [Fintype α] [Fintype β]
    (g : α → β → γ) :
    (Finset.univ : Finset α).sum (fun i ↦ (Finset.univ : Finset β).val.map (fun j ↦ g i j)) =
      (Finset.univ : Finset (α × β)).val.map (fun p ↦ g p.1 p.2) := by
  change ((Finset.univ : Finset α).val.map
      (fun i ↦ (Finset.univ : Finset β).val.map (fun j ↦ g i j))).sum = _
  rw [multiset_sum_map_eq_bind, ← Finset.univ_product_univ, Finset.product_val]
  change _ = ((Finset.univ : Finset α).val.bind
      (fun i ↦ (Finset.univ : Finset β).val.map (fun j ↦ (i, j)))).map (fun p ↦ g p.1 p.2)
  rw [Multiset.map_bind]
  refine Multiset.bind_congr fun i _ ↦ ?_
  rw [Multiset.map_map]
  rfl

private theorem finset_sum_singleton_eq_map {α γ : Type*} (s : Finset α) (f : α → γ) :
    s.sum (fun i ↦ ({f i} : Multiset γ)) = s.val.map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.insert_val_of_notMem ha, Multiset.map_cons, ih,
      Multiset.singleton_add]

/-- Multiset-level proof of the sharp repaired Lemma B (`n * m + n + m` flips). -/
theorem lemma_B_multiset (n m : ℕ) (x : Fin (n + m + 1) → K) (hx : Function.Injective x) :
    FlipPathMultiset K (stdPolyMulTerms K n m) (lemmaBTargetTerms K n m x hx)
      (n * m + n + m) 0 := by
  let z := x (lastIdx n m)
  let rowStart : Fin (n + 1) → Multiset (PolyMulSpace K n m) := fun i ↦
    (Finset.univ : Finset (Fin (m + 1))).val.map fun j ↦
      mono K n i ⊗ₜ[K] mono K m j ⊗ₜ[K] mono K (n + m) (addFin i j)
  let rowMid : Fin (n + 1) → Multiset (PolyMulSpace K n m) := fun i ↦
    (mono K n i ⊗ₜ[K] evalVec K m z ⊗ₜ[K] mono K (n + m) (addFin i 0)) ::ₘ
      (Finset.univ : Finset (Fin m)).val.map fun j ↦
        mono K n i ⊗ₜ[K] tildeB K m z j ⊗ₜ[K]
          (mono K (n + m) (addFin i j.succ) - z • mono K (n + m) (addFin i j.castSucc))
  have hrows : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      FlipPathMultiset K (rowStart i) (rowMid i) m 0 := by
    intro i _
    have hch := flipPathMultiset_mode1_chain K (mono K n i) z m (mono K m)
      (fun j ↦ mono K (n + m) (addFin i j))
    simpa [rowStart, rowMid, evalVec_eq_sum, tildeB_eq_sum] using hch
  have hphase12 := FlipPathMultiset.sum_finset K Finset.univ rowStart rowMid
    (fun _ ↦ m) (fun _ ↦ 0) hrows
  have hsum_start : (Finset.univ : Finset (Fin (n + 1))).sum rowStart = stdPolyMulTerms K n m := by
    rw [stdPolyMulTerms_eq]
    exact finset_sum_map_eq_map_prod fun i j ↦
      mono K n i ⊗ₜ[K] mono K m j ⊗ₜ[K] mono K (n + m) (addFin i j)
  let col0 : Multiset (PolyMulSpace K n m) :=
    (mono K n 0 ⊗ₜ[K] evalVec K m z ⊗ₜ[K] mono K (n + m) (addFin (0 : Fin (n + 1)) 0)) ::ₘ
      (Finset.univ : Finset (Fin n)).val.map fun i ↦
        mono K n i.succ ⊗ₜ[K] evalVec K m z ⊗ₜ[K] mono K (n + m) (addFin i.succ 0)
  let line3 : Multiset (PolyMulSpace K n m) :=
    (Finset.univ : Finset (Fin (n + 1) × Fin m)).val.map fun p ↦
      mono K n p.1 ⊗ₜ[K] tildeB K m z p.2 ⊗ₜ[K]
        (∑ l : Fin (n + m),
          ((x l.castSucc) ^ (p.1.val + p.2.val) * (x l.castSucc - z)) •
            lagrangePoly K n m x hx l.castSucc)
  have hw_diff : ∀ (i : Fin (n + 1)) (j : Fin m),
      mono K (n + m) (addFin i j.succ) - z • mono K (n + m) (addFin i j.castSucc) =
        ∑ l : Fin (n + m),
          ((x l.castSucc) ^ (i.val + j.val) * (x l.castSucc - z)) •
            lagrangePoly K n m x hx l.castSucc := by
    intro i j
    rw [← lemma_A K n m x hx i j.succ, ← lemma_A K n m x hx i j.castSucc, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Fin.sum_univ_castSucc]
    have hlast : (x (Fin.last (n + m))) ^ (i.val + j.succ.val) •
        lagrangePoly K n m x hx (Fin.last (n + m)) -
        z • (x (Fin.last (n + m))) ^ (i.val + j.castSucc.val) •
          lagrangePoly K n m x hx (Fin.last (n + m)) = 0 := by
      rw [← lastIdx_eq_last, smul_smul, ← sub_smul]
      have hpow : z ^ (i.val + j.succ.val) - z * z ^ (i.val + j.castSucc.val) = 0 := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        rw [show i.val + (j.val + 1) = (i.val + j.val) + 1 by omega, pow_succ']
        ring
      rw [hpow, zero_smul]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_smul, ← sub_smul]
    congr 1
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [show i.val + (j.val + 1) = (i.val + j.val) + 1 by omega, pow_succ]
    ring
  have hsum_mid : (Finset.univ : Finset (Fin (n + 1))).sum rowMid = col0 + line3 := by
    have hsplit : ∀ i : Fin (n + 1), rowMid i =
        {mono K n i ⊗ₜ[K] evalVec K m z ⊗ₜ[K] mono K (n + m) (addFin i 0)} +
        ((Finset.univ : Finset (Fin m)).val.map fun j ↦
          mono K n i ⊗ₜ[K] tildeB K m z j ⊗ₜ[K]
            (∑ l : Fin (n + m),
              ((x l.castSucc) ^ (i.val + j.val) * (x l.castSucc - z)) •
                lagrangePoly K n m x hx l.castSucc)) := by
      intro i
      dsimp only [rowMid]
      rw [← Multiset.singleton_add]
      congr 1
      refine Multiset.map_congr rfl fun j _ ↦ ?_
      rw [hw_diff i j]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    congr 1
    · dsimp only [col0]
      rw [Fin.sum_univ_succ, Multiset.singleton_add]
      congr 1
      exact finset_sum_singleton_eq_map Finset.univ fun i : Fin n ↦
        mono K n i.succ ⊗ₜ[K] evalVec K m z ⊗ₜ[K] mono K (n + m) (addFin i.succ 0)
    · dsimp only [line3]
      exact finset_sum_map_eq_map_prod fun i j ↦
        mono K n i ⊗ₜ[K] tildeB K m z j ⊗ₜ[K]
          (∑ l : Fin (n + m),
            ((x l.castSucc) ^ (i.val + j.val) * (x l.castSucc - z)) •
              lagrangePoly K n m x hx l.castSucc)
  have hphase3_raw := flipPathMultiset_mode2_star K (Finset.univ : Finset (Fin n))
    (evalVec K m z) (mono K n 0) (mono K (n + m) (addFin (0 : Fin (n + 1)) 0))
    (fun i : Fin n ↦ mono K n i.succ)
    (fun i : Fin n ↦ mono K (n + m) (addFin i.succ 0))
    (fun i : Fin n ↦ z ^ (i.val + 1))
  have hphase3 := hphase3_raw.add_right K line3
  have hu0 : mono K n 0 + ∑ i : Fin n, z ^ (i.val + 1) • mono K n i.succ = evalVec K n z :=
    (evalVec_eq_add_sum_succ K n z).symm
  have hw0 : mono K (n + m) (addFin (0 : Fin (n + 1)) 0) =
      ∑ l : Fin (n + m + 1), lagrangePoly K n m x hx l := by
    rw [← lemma_A K n m x hx 0 0]
    simp
  have hwi : ∀ i : Fin n,
      mono K (n + m) (addFin i.succ 0) -
        z ^ (i.val + 1) • mono K (n + m) (addFin (0 : Fin (n + 1)) 0) =
      ∑ l : Fin (n + m),
        ((x l.castSucc) ^ (i.val + 1) - z ^ (i.val + 1)) •
          lagrangePoly K n m x hx l.castSucc := by
    intro i
    rw [← lemma_A K n m x hx i.succ 0, ← lemma_A K n m x hx 0 0, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Fin.sum_univ_castSucc]
    have hlast : (x (Fin.last (n + m))) ^ (i.succ.val + (0 : Fin (m + 1)).val) •
        lagrangePoly K n m x hx (Fin.last (n + m)) -
        z ^ (i.val + 1) •
          (x (Fin.last (n + m))) ^ ((0 : Fin (n + 1)).val + (0 : Fin (m + 1)).val) •
            lagrangePoly K n m x hx (Fin.last (n + m)) = 0 := by
      rw [← lastIdx_eq_last]
      simp [z]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [sub_smul]
  rw [hsum_start, hsum_mid] at hphase12
  have htot := hphase12.trans K hphase3
  have hcard : (Finset.univ : Finset (Fin (n + 1))).sum (fun _ ↦ m) +
      (Finset.univ : Finset (Fin n)).card = n * m + n + m := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hr0 : (Finset.univ : Finset (Fin (n + 1))).sum (fun _ ↦ (0 : ℕ)) + 0 = 0 := by simp
  rw [hcard, hr0] at htot
  have htarget :
      (((mono K n 0 + ∑ i : Fin n, z ^ (i.val + 1) • mono K n i.succ) ⊗ₜ[K]
        evalVec K m z ⊗ₜ[K] mono K (n + m) (addFin (0 : Fin (n + 1)) 0)) ::ₘ
        ((Finset.univ : Finset (Fin n)).val.map fun i ↦
          mono K n i.succ ⊗ₜ[K] evalVec K m z ⊗ₜ[K]
            (mono K (n + m) (addFin i.succ 0) -
              z ^ (i.val + 1) • mono K (n + m) (addFin (0 : Fin (n + 1)) 0)))) + line3 =
      lemmaBTargetTerms K n m x hx := by
    rw [lemmaBTargetTerms_eq, hu0]
    congr 1
    congr 1
    · rw [hw0]
    · refine Multiset.map_congr rfl fun i _ ↦ ?_
      rw [hwi i]
  rwa [htarget] at htot

/-- The target tensor representation of Lemma B (`main.tex:493-495`). -/
noncomputable def lemmaBTargetRep (n m : ℕ) (x : Fin (n + m + 1) → K)
    (hx : Function.Injective x) : TensorRep K (polyMulTensor K n m) where
  terms := lemmaBTargetTerms K n m x hx
  all_pure := (lemma_B_multiset K n m x hx).all_pure K
    (stdPolyMulRep_terms K n m ▸ (stdPolyMulRep K n m).all_pure)
  sum_eq := (lemma_B_multiset K n m x hx).sum_eq K |>.symm.trans
    (stdPolyMulRep_terms K n m ▸ (stdPolyMulRep K n m).sum_eq)

@[simp]
theorem lemmaBTargetRep_terms (n m : ℕ) (x : Fin (n + m + 1) → K) (hx : Function.Injective x) :
    (lemmaBTargetRep K n m x hx).terms = lemmaBTargetTerms K n m x hx := by
  rfl

/-- **Sharp Repaired Lemma B** (`\label{B}`, `main.tex:486-497`): for all `n, m : ℕ`, it takes at
most `n * m + n + m` flips (and `0` reductions) to get from the standard representation to the
Lemma B target representation. -/
theorem lemma_B_repaired (n m : ℕ) (x : Fin (n + m + 1) → K) (hx : Function.Injective x) :
    FlipPath K (stdPolyMulRep K n m) (lemmaBTargetRep K n m x hx) (n * m + n + m) 0 :=
  FlipPathMultiset.toFlipPath K
    (by simpa [stdPolyMulRep_terms, lemmaBTargetRep_terms] using lemma_B_multiset K n m x hx)

/-- **Large-degree recovery of literal Lemma B**: for `3 ≤ n` and `2 ≤ m`, our sharp bound
`n * m + n + m` is at most the literal bound `n * m + (n - 1) * (m - 1) + n` stated in
`main.tex:487`. -/
theorem lemma_B_literal_of_large {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m)
    (x : Fin (n + m + 1) → K) (hx : Function.Injective x) :
    ∃ f ≤ n * m + (n - 1) * (m - 1) + n,
      FlipPath K (stdPolyMulRep K n m) (lemmaBTargetRep K n m x hx) f 0 := by
  refine ⟨n * m + n + m, ?_, lemma_B_repaired K n m x hx⟩
  have h1 : (n - 1) * (m - 1) ≥ m := by
    have : (n - 1) * (m - 1) ≥ 2 * (m - 1) := Nat.mul_le_mul_right (m - 1) (by omega)
    omega
  omega

/-- Linear extraction of the `c^{(n+m)}`-slice
`PolyMulSpace K n m →ₗ[K] PolySpace K n ⊗[K] PolySpace K m`. -/
noncomputable def lastSliceMap (n m : ℕ) (x : Fin (n + m + 1) → K) (hx : Function.Injective x) :
    PolyMulSpace K n m →ₗ[K] (PolySpace K n ⊗[K] PolySpace K m) :=
  (TensorProduct.rid K (PolySpace K n ⊗[K] PolySpace K m)).toLinearMap.comp
    (TensorProduct.map LinearMap.id ((lagrangeBasis K n m x hx).coord (lastIdx n m)))

@[simp]
theorem lastSliceMap_tmul (n m : ℕ) (x : Fin (n + m + 1) → K) (hx : Function.Injective x)
    (u : PolySpace K n) (v : PolySpace K m) (w : PolySpace K (n + m)) :
    lastSliceMap K n m x hx (u ⊗ₜ[K] v ⊗ₜ[K] w) =
      ((lagrangeBasis K n m x hx).coord (lastIdx n m) w) • (u ⊗ₜ[K] v) := by
  simp [lastSliceMap]

/-- Whenever `x_{n+m} ≠ 0`, the `c^{(n+m)}`-slice of `stdPolyMulRep K n m` spans the entire
`(n + 1)(m + 1)`-dimensional space `PolySpace K n ⊗[K] PolySpace K m`. -/
theorem finrank_lastSlice_std (n m : ℕ) (x : Fin (n + m + 1) → K) (hx : Function.Injective x)
    (hz : x (lastIdx n m) ≠ 0) :
    Module.finrank K (sliceSpan (lastSliceMap K n m x hx) (stdPolyMulRep K n m).terms) =
      (n + 1) * (m + 1) := by
  let π := lastSliceMap K n m x hx
  let hB := (monomialBasis K n).tensorProduct (monomialBasis K m)
  have hstd_top : sliceSpan π (stdPolyMulRep K n m).terms = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_span : v ∈ Submodule.span K (Set.range hB) := by
      rw [hB.span_eq]; exact Submodule.mem_top
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ Submodule.smul_mem _ r ha) hv_span
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have hmem : mono K n i ⊗ₜ[K] mono K m j ⊗ₜ[K] mono K (n + m) (addFin i j) ∈
        (stdPolyMulRep K n m).terms := by
      rw [stdPolyMulRep_terms, stdPolyMulTerms_eq]
      exact Multiset.mem_map.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
    have himg : π (mono K n i ⊗ₜ[K] mono K m j ⊗ₜ[K] mono K (n + m) (addFin i j)) =
        (x (lastIdx n m)) ^ (i.val + j.val) • (mono K n i ⊗ₜ[K] mono K m j) := by
      rw [lastSliceMap_tmul]
      congr 1
      rw [← lemma_A K n m x hx i j, map_sum]
      rw [Finset.sum_eq_single (lastIdx n m)]
      · rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, ← lagrangeBasis_apply,
          Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
      · intro k _ hk
        rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, ← lagrangeBasis_apply,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne hk.symm, mul_zero]
      · intro hl; exact (hl (Finset.mem_univ _)).elim
    have hpow_ne : (x (lastIdx n m)) ^ (i.val + j.val) ≠ 0 := pow_ne_zero _ hz
    have hgen : (x (lastIdx n m)) ^ (i.val + j.val) • (mono K n i ⊗ₜ[K] mono K m j) ∈
        sliceSpan π (stdPolyMulRep K n m).terms := by
      rw [← himg]
      exact Submodule.subset_span ⟨_, hmem, rfl⟩
    have hscaled := Submodule.smul_mem _ ((x (lastIdx n m)) ^ (i.val + j.val))⁻¹ hgen
    rw [inv_smul_smul₀ hpow_ne] at hscaled
    simpa [hB, Module.Basis.tensorProduct_apply, mono_eq_basis] using hscaled
  rw [hstd_top, finrank_top, Module.finrank_eq_card_basis hB, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- **Sharpness lower bound for Lemma B**: whenever `x_{n+m} ≠ 0`, any flip-only path from the
standard representation to the Lemma B target representation requires at least `n * m + n + m`
flips. -/
theorem lemma_B_lower_bound (n m : ℕ) (x : Fin (n + m + 1) → K) (hx : Function.Injective x)
    (hz : x (lastIdx n m) ≠ 0) {f : ℕ}
    (p : FlipPath K (stdPolyMulRep K n m) (lemmaBTargetRep K n m x hx) f 0) :
    n * m + n + m ≤ f := by
  let π := lastSliceMap K n m x hx
  let hB := (monomialBasis K n).tensorProduct (monomialBasis K m)
  have : FiniteDimensional K (PolySpace K n ⊗[K] PolySpace K m) := Module.Finite.of_basis hB
  have hdrop := finrank_sliceSpan_le_of_flipPath π p
  have hfin_std := finrank_lastSlice_std K n m x hx hz
  let z := x (lastIdx n m)
  have hcoord_castSucc : ∀ l : Fin (n + m),
      (lagrangeBasis K n m x hx).coord (lastIdx n m) (lagrangePoly K n m x hx l.castSucc) = 0 := by
    intro l
    rw [Module.Basis.coord_apply, ← lagrangeBasis_apply, Module.Basis.repr_self]
    refine Finsupp.single_eq_of_ne ?_
    intro h
    have hv := congrArg Fin.val h
    simp [lastIdx_val] at hv
    omega
  have htgt_le : sliceSpan π (lemmaBTargetRep K n m x hx).terms ≤
      Submodule.span K {evalVec K n z ⊗ₜ[K] evalVec K m z} := by
    rw [sliceSpan_eq_span, Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.mem_ofPred_eq, lemmaBTargetRep_terms, lemmaBTargetTerms_eq] at ht
    simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.mem_map] at ht
    rcases ht with (rfl | ⟨i, _, rfl⟩) | ⟨p, _, rfl⟩
    · rw [lastSliceMap_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [lastSliceMap_tmul, map_sum]
      simp only [map_smul, smul_eq_mul, hcoord_castSucc, mul_zero, Finset.sum_const_zero, zero_smul]
      exact Submodule.zero_mem _
    · rw [lastSliceMap_tmul, map_sum]
      simp only [map_smul, smul_eq_mul, hcoord_castSucc, mul_zero, Finset.sum_const_zero, zero_smul]
      exact Submodule.zero_mem _
  have hfin_tgt : Module.finrank K (sliceSpan π (lemmaBTargetRep K n m x hx).terms) ≤ 1 :=
    (Submodule.finrank_mono htgt_le).trans (finrank_span_singleton_le_one _)
  rw [hfin_std] at hdrop
  nlinarith

/-- **Counterexample to literal Lemma B** (`main.tex:486-497`): at `n = 1, m = 1` over `ℚ` with
distinct nodes `x = ![0, 1, 2]`, the literal bound `nm + (n-1)(m-1) + n` equals `2`, whereas
no flip-only path of at most `2` flips exists (at least `3` flips are required). -/
theorem lemma_B_literal_counterexample :
    ∃ (x : Fin 3 → ℚ) (hx : Function.Injective x),
      ∀ f ≤ 1 * 1 + (1 - 1) * (1 - 1) + 1,
        ¬ FlipPath ℚ (stdPolyMulRep ℚ 1 1) (lemmaBTargetRep ℚ 1 1 x hx) f 0 := by
  let x : Fin 3 → ℚ := ![0, 1, 2]
  have hx : Function.Injective x := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [x] at hab ⊢
  refine ⟨x, hx, fun f hf p ↦ ?_⟩
  have hz : x (lastIdx 1 1) ≠ 0 := by
    have : lastIdx 1 1 = 2 := by ext; simp [lastIdx_val]
    rw [this]; norm_num [x]
  have hlb := lemma_B_lower_bound ℚ 1 1 x hx hz p
  omega

end LemmaB

/-! ### 4. Lemma C (`\label{C}`, `main.tex:531-571`) -/

section LemmaC

variable (K : Type*) [Field K]

/-- Generalized subset-indexed Lemma C on multisets (`main.tex:531-571`). When `S` is a subset of
`Fin n` such that `y^{i+1} = x^{i+1}` for all `i ∉ S`, this eliminates `c_y` from Term `0` and
all `i ∈ S` while completing the second factor of the last term from `evalVec m y - evalVec m x`
to `evalVec m y`, using `2 * S.card + 1` flips and `0` reductions. -/
theorem lemma_C_finset_multiset {W : Type*} [AddCommGroup W] [Module K W]
    (n m : ℕ) (x y : K) (c_y : W) (T₀ : W) (T : Fin n → W) (S : Finset (Fin n))
    (hS : ∀ i : Fin n, i ∉ S → y ^ (i.val + 1) - x ^ (i.val + 1) = 0) :
    FlipPathMultiset K
      ((evalVec K n x ⊗ₜ[K] evalVec K m x ⊗ₜ[K] (c_y + T₀)) ::ₘ
        (evalVec K n y ⊗ₜ[K] (evalVec K m y - evalVec K m x) ⊗ₜ[K] c_y) ::ₘ
        (S.val.map fun i ↦
          ((y ^ (i.val + 1) - x ^ (i.val + 1)) • mono K n i.succ) ⊗ₜ[K]
            evalVec K m x ⊗ₜ[K] (c_y + T i)))
      ((evalVec K n x ⊗ₜ[K] evalVec K m x ⊗ₜ[K] T₀) ::ₘ
        (evalVec K n y ⊗ₜ[K] evalVec K m y ⊗ₜ[K] c_y) ::ₘ
        (S.val.map fun i ↦
          ((y ^ (i.val + 1) - x ^ (i.val + 1)) • mono K n i.succ) ⊗ₜ[K]
            evalVec K m x ⊗ₜ[K] T i))
      (2 * S.card + 1) 0 := by
  have hsumA : evalVec K n x + ∑ i ∈ S, (y ^ (i.val + 1) - x ^ (i.val + 1)) • mono K n i.succ =
      evalVec K n y := by
    have hall : ∑ i ∈ S, (y ^ (i.val + 1) - x ^ (i.val + 1)) • mono K n i.succ =
        ∑ i : Fin n, (y ^ (i.val + 1) - x ^ (i.val + 1)) • mono K n i.succ := by
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
      rw [hS i hi, zero_smul]
    rw [hall, ← evalVec_sub_evalVec]
    abel
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · have hxy : evalVec K n x = evalVec K n y := by simpa using hsumA
    rw [hxy]
    have hflip : IsFlipMultiset K
        ((evalVec K n y ⊗ₜ[K] (evalVec K m y - evalVec K m x) ⊗ₜ[K] c_y) ::ₘ
          (evalVec K n y ⊗ₜ[K] evalVec K m x ⊗ₜ[K] (c_y + T₀)) ::ₘ 0)
        ((evalVec K n y ⊗ₜ[K] ((evalVec K m y - evalVec K m x) - (-1 : K) • evalVec K m x) ⊗ₜ[K]
            c_y) ::ₘ
          (evalVec K n y ⊗ₜ[K] evalVec K m x ⊗ₜ[K] ((c_y + T₀) + (-1 : K) • c_y)) ::ₘ 0) :=
      IsFlipMultiset.mode1 0 (evalVec K n y) (evalVec K m y - evalVec K m x)
        (evalVec K m x) c_y (c_y + T₀) (-1)
    have h1 := FlipPathMultiset.single_flip K hflip
    have h1v : (evalVec K m y - evalVec K m x) - (-1 : K) • evalVec K m x = evalVec K m y := by
      rw [neg_smul, one_smul, sub_neg_eq_add, sub_add_cancel]
    have h1w : (c_y + T₀) + (-1 : K) • c_y = T₀ := by
      rw [neg_smul, one_smul]; abel
    rw [h1v, h1w] at h1
    rw [Multiset.cons_swap, Multiset.cons_swap (evalVec K n y ⊗ₜ[K] evalVec K m y ⊗ₜ[K] c_y)] at h1
    simpa using h1
  · let S' := S.erase p
    have hpS' : p ∉ S' := Finset.notMem_erase p S
    have hS_eq : S = insert p S' := (Finset.insert_erase hp).symm
    have hcard : S.card = S'.card + 1 := by
      rw [hS_eq, Finset.card_insert_of_notMem hpS']
    let Ax := evalVec K n x
    let Ay := evalVec K n y
    let Bx := evalVec K m x
    let By := evalVec K m y
    let u : Fin n → PolySpace K n := fun i ↦ (y ^ (i.val + 1) - x ^ (i.val + 1)) • mono K n i.succ
    let uSum : PolySpace K n := u p + ∑ i ∈ S', u i
    have huSum : Ax + uSum = Ay := by
      rw [hS_eq, Finset.sum_insert hpS'] at hsumA
      exact hsumA
    have hvalS : S.val = p ::ₘ S'.val := by
      rw [hS_eq, Finset.insert_val_of_notMem hpS']
    -- Stage 1: star flip on pivot `p` and spokes `S'` (`S'.card` flips)
    have hst1_raw := flipPathMultiset_mode2_star K S' Bx (u p) (c_y + T p) u
      (fun i ↦ c_y + T i) (fun _ ↦ 1)
    have hst1 := (hst1_raw.cons K (Ay ⊗ₜ[K] (By - Bx) ⊗ₜ[K] c_y)).cons K
      (Ax ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T₀))
    -- Stage 2: 1 flip (mode 2) on Term 0 and pivot `p` (`lam = -1`)
    let rest1 : Multiset (PolySpace K n ⊗[K] PolySpace K m ⊗[K] W) :=
      (Ay ⊗ₜ[K] (By - Bx) ⊗ₜ[K] c_y) ::ₘ
        (S'.val.map fun i ↦ u i ⊗ₜ[K] Bx ⊗ₜ[K] (T i - T p))
    have hst2_flip : IsFlipMultiset K
        ((uSum ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T p)) ::ₘ
          (Ax ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T₀)) ::ₘ rest1)
        (((uSum - (-1 : K) • Ax) ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T p)) ::ₘ
          (Ax ⊗ₜ[K] Bx ⊗ₜ[K] ((c_y + T₀) + (-1 : K) • (c_y + T p))) ::ₘ rest1) :=
      IsFlipMultiset.mode2 rest1 uSum Ax Bx (c_y + T p) (c_y + T₀) (-1)
    -- Stage 3: 1 flip (mode 1) on Term `n+1` and pivot `p` (`lam = -1`)
    let rest2 : Multiset (PolySpace K n ⊗[K] PolySpace K m ⊗[K] W) :=
      (Ax ⊗ₜ[K] Bx ⊗ₜ[K] (T₀ - T p)) ::ₘ
        (S'.val.map fun i ↦ u i ⊗ₜ[K] Bx ⊗ₜ[K] (T i - T p))
    have hst3_flip : IsFlipMultiset K
        ((Ay ⊗ₜ[K] (By - Bx) ⊗ₜ[K] c_y) ::ₘ
          (Ay ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T p)) ::ₘ rest2)
        ((Ay ⊗ₜ[K] ((By - Bx) - (-1 : K) • Bx) ⊗ₜ[K] c_y) ::ₘ
          (Ay ⊗ₜ[K] Bx ⊗ₜ[K] ((c_y + T p) + (-1 : K) • c_y)) ::ₘ rest2) :=
      IsFlipMultiset.mode1 rest2 Ay (By - Bx) Bx c_y (c_y + T p) (-1)
    -- Stage 4: 1 flip (mode 2) on pivot `p` and Term 0 (`lam = 1`)
    let rest3 : Multiset (PolySpace K n ⊗[K] PolySpace K m ⊗[K] W) :=
      (Ay ⊗ₜ[K] By ⊗ₜ[K] c_y) ::ₘ
        (S'.val.map fun i ↦ u i ⊗ₜ[K] Bx ⊗ₜ[K] (T i - T p))
    have hst4_flip : IsFlipMultiset K
        ((Ay ⊗ₜ[K] Bx ⊗ₜ[K] T p) ::ₘ
          (Ax ⊗ₜ[K] Bx ⊗ₜ[K] (T₀ - T p)) ::ₘ rest3)
        (((Ay - (1 : K) • Ax) ⊗ₜ[K] Bx ⊗ₜ[K] T p) ::ₘ
          (Ax ⊗ₜ[K] Bx ⊗ₜ[K] ((T₀ - T p) + (1 : K) • T p)) ::ₘ rest3) :=
      IsFlipMultiset.mode2 rest3 Ay Ax Bx (T p) (T₀ - T p) 1
    -- Stage 5: star flip on pivot `p` and spokes `S'` with `lam = -1` (`S'.card` flips)
    have hst5_raw := flipPathMultiset_mode2_star K S' Bx uSum (T p) u
      (fun i ↦ T i - T p) (fun _ ↦ -1)
    have hst5 := (hst5_raw.cons K (Ay ⊗ₜ[K] By ⊗ₜ[K] c_y)).cons K
      (Ax ⊗ₜ[K] Bx ⊗ₜ[K] T₀)
    have h1_clean :
        FlipPathMultiset K
          ((Ax ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T₀)) ::ₘ
            (Ay ⊗ₜ[K] (By - Bx) ⊗ₜ[K] c_y) ::ₘ
            (S.val.map fun i ↦ u i ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T i)))
          ((uSum ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T p)) ::ₘ
            (Ax ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T₀)) ::ₘ rest1)
          S'.card 0 := by
      rw [hvalS, Multiset.map_cons]
      have hs1_eq :
          ((Ax ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T₀)) ::ₘ (Ay ⊗ₜ[K] (By - Bx) ⊗ₜ[K] c_y) ::ₘ
            ((u p + ∑ i ∈ S', (1 : K) • u i) ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T p)) ::ₘ
            (S'.val.map fun i ↦ u i ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T i - (1 : K) • (c_y + T p)))) =
          ((uSum ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T p)) ::ₘ
            (Ax ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T₀)) ::ₘ rest1) := by
        simp only [one_smul, add_sub_add_left_eq_sub]
        dsimp only [uSum, rest1]
        rw [Multiset.cons_swap (Ay ⊗ₜ[K] (By - Bx) ⊗ₜ[K] c_y),
          Multiset.cons_swap (Ax ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T₀))]
      rwa [hs1_eq] at hst1
    have h2_clean :
        FlipPathMultiset K
          ((uSum ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T p)) ::ₘ
            (Ax ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T₀)) ::ₘ rest1)
          ((Ay ⊗ₜ[K] (By - Bx) ⊗ₜ[K] c_y) ::ₘ
            (Ay ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T p)) ::ₘ rest2)
          1 0 := by
      have h2 := FlipPathMultiset.single_flip K hst2_flip
      have h2eq :
          (((uSum - (-1 : K) • Ax) ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T p)) ::ₘ
            (Ax ⊗ₜ[K] Bx ⊗ₜ[K] ((c_y + T₀) + (-1 : K) • (c_y + T p))) ::ₘ rest1) =
          ((Ay ⊗ₜ[K] (By - Bx) ⊗ₜ[K] c_y) ::ₘ
            (Ay ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T p)) ::ₘ rest2) := by
        have hu : uSum - (-1 : K) • Ax = Ay := by
          rw [neg_smul, one_smul, sub_neg_eq_add, add_comm, huSum]
        have hw : (c_y + T₀) + (-1 : K) • (c_y + T p) = T₀ - T p := by
          simp only [neg_smul, one_smul]; abel
        rw [hu, hw]
        dsimp only [rest1, rest2]
        rw [Multiset.cons_swap (Ax ⊗ₜ[K] Bx ⊗ₜ[K] (T₀ - T p)),
          Multiset.cons_swap (Ay ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T p))]
      rwa [h2eq] at h2
    have h3_clean :
        FlipPathMultiset K
          ((Ay ⊗ₜ[K] (By - Bx) ⊗ₜ[K] c_y) ::ₘ
            (Ay ⊗ₜ[K] Bx ⊗ₜ[K] (c_y + T p)) ::ₘ rest2)
          ((Ay ⊗ₜ[K] Bx ⊗ₜ[K] T p) ::ₘ
            (Ax ⊗ₜ[K] Bx ⊗ₜ[K] (T₀ - T p)) ::ₘ rest3)
          1 0 := by
      have h3 := FlipPathMultiset.single_flip K hst3_flip
      have h3eq :
          ((Ay ⊗ₜ[K] ((By - Bx) - (-1 : K) • Bx) ⊗ₜ[K] c_y) ::ₘ
            (Ay ⊗ₜ[K] Bx ⊗ₜ[K] ((c_y + T p) + (-1 : K) • c_y)) ::ₘ rest2) =
          ((Ay ⊗ₜ[K] Bx ⊗ₜ[K] T p) ::ₘ
            (Ax ⊗ₜ[K] Bx ⊗ₜ[K] (T₀ - T p)) ::ₘ rest3) := by
        have hv : (By - Bx) - (-1 : K) • Bx = By := by
          rw [neg_smul, one_smul, sub_neg_eq_add, sub_add_cancel]
        have hw : (c_y + T p) + (-1 : K) • c_y = T p := by
          rw [neg_smul, one_smul]; abel
        rw [hv, hw]
        dsimp only [rest2, rest3]
        rw [Multiset.cons_swap (Ay ⊗ₜ[K] By ⊗ₜ[K] c_y),
          Multiset.cons_swap (Ay ⊗ₜ[K] By ⊗ₜ[K] c_y)]
      rwa [h3eq] at h3
    have h4_clean :
        FlipPathMultiset K
          ((Ay ⊗ₜ[K] Bx ⊗ₜ[K] T p) ::ₘ
            (Ax ⊗ₜ[K] Bx ⊗ₜ[K] (T₀ - T p)) ::ₘ rest3)
          ((Ax ⊗ₜ[K] Bx ⊗ₜ[K] T₀) ::ₘ (Ay ⊗ₜ[K] By ⊗ₜ[K] c_y) ::ₘ
            (uSum ⊗ₜ[K] Bx ⊗ₜ[K] T p) ::ₘ
            (S'.val.map fun i ↦ u i ⊗ₜ[K] Bx ⊗ₜ[K] (T i - T p)))
          1 0 := by
      have h4 := FlipPathMultiset.single_flip K hst4_flip
      have h4eq :
          (((Ay - (1 : K) • Ax) ⊗ₜ[K] Bx ⊗ₜ[K] T p) ::ₘ
            (Ax ⊗ₜ[K] Bx ⊗ₜ[K] ((T₀ - T p) + (1 : K) • T p)) ::ₘ rest3) =
          ((Ax ⊗ₜ[K] Bx ⊗ₜ[K] T₀) ::ₘ (Ay ⊗ₜ[K] By ⊗ₜ[K] c_y) ::ₘ
            (uSum ⊗ₜ[K] Bx ⊗ₜ[K] T p) ::ₘ
            (S'.val.map fun i ↦ u i ⊗ₜ[K] Bx ⊗ₜ[K] (T i - T p))) := by
        have hu : Ay - (1 : K) • Ax = uSum := by
          rw [one_smul, ← huSum]; abel
        rw [hu, one_smul, sub_add_cancel]
        dsimp only [rest3]
        rw [Multiset.cons_swap (uSum ⊗ₜ[K] Bx ⊗ₜ[K] T p),
          Multiset.cons_swap (uSum ⊗ₜ[K] Bx ⊗ₜ[K] T p)]
      rwa [h4eq] at h4
    have h5_clean :
        FlipPathMultiset K
          ((Ax ⊗ₜ[K] Bx ⊗ₜ[K] T₀) ::ₘ (Ay ⊗ₜ[K] By ⊗ₜ[K] c_y) ::ₘ
            (uSum ⊗ₜ[K] Bx ⊗ₜ[K] T p) ::ₘ
            (S'.val.map fun i ↦ u i ⊗ₜ[K] Bx ⊗ₜ[K] (T i - T p)))
          ((Ax ⊗ₜ[K] Bx ⊗ₜ[K] T₀) ::ₘ (Ay ⊗ₜ[K] By ⊗ₜ[K] c_y) ::ₘ
            (S.val.map fun i ↦ u i ⊗ₜ[K] Bx ⊗ₜ[K] T i))
          S'.card 0 := by
      rw [hvalS, Multiset.map_cons]
      have h5eq :
          ((Ax ⊗ₜ[K] Bx ⊗ₜ[K] T₀) ::ₘ (Ay ⊗ₜ[K] By ⊗ₜ[K] c_y) ::ₘ
            ((uSum + ∑ i ∈ S', (-1 : K) • u i) ⊗ₜ[K] Bx ⊗ₜ[K] T p) ::ₘ
            (S'.val.map fun i ↦ u i ⊗ₜ[K] Bx ⊗ₜ[K] (T i - T p - (-1 : K) • T p))) =
          ((Ax ⊗ₜ[K] Bx ⊗ₜ[K] T₀) ::ₘ (Ay ⊗ₜ[K] By ⊗ₜ[K] c_y) ::ₘ
            (u p ⊗ₜ[K] Bx ⊗ₜ[K] T p) ::ₘ
            (S'.val.map fun i ↦ u i ⊗ₜ[K] Bx ⊗ₜ[K] T i)) := by
        have hu : uSum + ∑ i ∈ S', (-1 : K) • u i = u p := by
          dsimp only [uSum]
          simp only [neg_smul, one_smul, Finset.sum_neg_distrib]
          abel
        rw [hu]
        congr 3
        refine Multiset.map_congr rfl fun i _ ↦ ?_
        simp only [neg_smul, one_smul, sub_neg_eq_add, sub_add_cancel]
      rwa [h5eq] at hst5
    have hall := (((h1_clean.trans K h2_clean).trans K h3_clean).trans K h4_clean).trans K h5_clean
    have hfl : S'.card + 1 + 1 + 1 + S'.card = 2 * S.card + 1 := by omega
    simpa [hfl] using hall

/-- The source multiset of Lemma C (`main.tex:533-537`). -/
noncomputable def lemmaCSourceTerms {W : Type*} [AddCommGroup W] [Module K W]
    (n m : ℕ) (x y : K) (c_y T₀ : W) (T : Fin n → W) :
    Multiset (PolySpace K n ⊗[K] PolySpace K m ⊗[K] W) :=
  (evalVec K n x ⊗ₜ[K] evalVec K m x ⊗ₜ[K] (c_y + T₀)) ::ₘ
    (evalVec K n y ⊗ₜ[K]
      (∑ j : Fin m, (y ^ (j.val + 1) - x ^ (j.val + 1)) • mono K m j.succ) ⊗ₜ[K] c_y) ::ₘ
    ((Finset.univ : Finset (Fin n)).val.map fun i ↦
      ((y ^ (i.val + 1) - x ^ (i.val + 1)) • mono K n i.succ) ⊗ₜ[K]
        evalVec K m x ⊗ₜ[K] (c_y + T i))

/-- The target multiset of Lemma C (`main.tex:539-543`). -/
noncomputable def lemmaCTargetTerms {W : Type*} [AddCommGroup W] [Module K W]
    (n m : ℕ) (x y : K) (c_y T₀ : W) (T : Fin n → W) :
    Multiset (PolySpace K n ⊗[K] PolySpace K m ⊗[K] W) :=
  (evalVec K n x ⊗ₜ[K] evalVec K m x ⊗ₜ[K] T₀) ::ₘ
    (evalVec K n y ⊗ₜ[K] evalVec K m y ⊗ₜ[K] c_y) ::ₘ
    ((Finset.univ : Finset (Fin n)).val.map fun i ↦
      ((y ^ (i.val + 1) - x ^ (i.val + 1)) • mono K n i.succ) ⊗ₜ[K]
        evalVec K m x ⊗ₜ[K] T i)

/-- The source tensor representation of Lemma C (`main.tex:533-537`). -/
noncomputable def lemmaCSourceRep {W : Type*} [AddCommGroup W] [Module K W]
    (n m : ℕ) (x y : K) (c_y T₀ : W) (T : Fin n → W) :
    TensorRep K (lemmaCSourceTerms K n m x y c_y T₀ T).sum where
  terms := lemmaCSourceTerms K n m x y c_y T₀ T
  all_pure t ht := by
    dsimp only [lemmaCSourceTerms] at ht
    simp only [Multiset.mem_cons, Multiset.mem_map] at ht
    rcases ht with rfl | rfl | ⟨_, _, rfl⟩ <;> exact isPureTensor_tmul K _ _ _
  sum_eq := rfl

/-- The target tensor representation of Lemma C (`main.tex:539-543`), representing the same
tensor as `lemmaCSourceRep`. -/
noncomputable def lemmaCTargetRep {W : Type*} [AddCommGroup W] [Module K W]
    (n m : ℕ) (x y : K) (c_y T₀ : W) (T : Fin n → W) :
    TensorRep K (lemmaCSourceTerms K n m x y c_y T₀ T).sum where
  terms := lemmaCTargetTerms K n m x y c_y T₀ T
  all_pure t ht := by
    dsimp only [lemmaCTargetTerms] at ht
    simp only [Multiset.mem_cons, Multiset.mem_map] at ht
    rcases ht with rfl | rfl | ⟨_, _, rfl⟩ <;> exact isPureTensor_tmul K _ _ _
  sum_eq := by
    have hp := lemma_C_finset_multiset K n m x y c_y T₀ T Finset.univ
      (fun _ h ↦ (h (Finset.mem_univ _)).elim)
    have hsum := hp.sum_eq K
    have hsrc : lemmaCSourceTerms K n m x y c_y T₀ T =
        (evalVec K n x ⊗ₜ[K] evalVec K m x ⊗ₜ[K] (c_y + T₀)) ::ₘ
          (evalVec K n y ⊗ₜ[K] (evalVec K m y - evalVec K m x) ⊗ₜ[K] c_y) ::ₘ
          ((Finset.univ : Finset (Fin n)).val.map fun i ↦
            ((y ^ (i.val + 1) - x ^ (i.val + 1)) • mono K n i.succ) ⊗ₜ[K]
              evalVec K m x ⊗ₜ[K] (c_y + T i)) := by
      dsimp only [lemmaCSourceTerms]
      rw [← evalVec_sub_evalVec]
    rw [hsrc]
    exact hsum.symm

/-- **Lemma C** (`\label{C}`, `main.tex:531-571`): for all `n, m : ℕ`, `x, y : K`, and
`c_y, T₀, T_1, …, T_n ∈ W`, it takes at most `2 * n + 1` flips (and `0` reductions) to get
from the Lemma C source representation to the Lemma C target representation. -/
theorem lemma_C {W : Type*} [AddCommGroup W] [Module K W]
    (n m : ℕ) (x y : K) (c_y T₀ : W) (T : Fin n → W) :
    FlipPath K (lemmaCSourceRep K n m x y c_y T₀ T)
      (lemmaCTargetRep K n m x y c_y T₀ T) (2 * n + 1) 0 := by
  have hp := lemma_C_finset_multiset K n m x y c_y T₀ T Finset.univ
    (fun _ h ↦ (h (Finset.mem_univ _)).elim)
  have hsrc : (lemmaCSourceRep K n m x y c_y T₀ T).terms =
      (evalVec K n x ⊗ₜ[K] evalVec K m x ⊗ₜ[K] (c_y + T₀)) ::ₘ
        (evalVec K n y ⊗ₜ[K] (evalVec K m y - evalVec K m x) ⊗ₜ[K] c_y) ::ₘ
        ((Finset.univ : Finset (Fin n)).val.map fun i ↦
          ((y ^ (i.val + 1) - x ^ (i.val + 1)) • mono K n i.succ) ⊗ₜ[K]
            evalVec K m x ⊗ₜ[K] (c_y + T i)) := by
    dsimp only [lemmaCSourceRep, lemmaCSourceTerms]
    rw [← evalVec_sub_evalVec]
  refine FlipPathMultiset.toFlipPath K ?_
  rw [hsrc]
  simpa [lemmaCTargetRep, lemmaCTargetTerms] using hp

end LemmaC

end Papers.arxiv_2502_06264

end
