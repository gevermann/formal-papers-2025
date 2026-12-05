module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac H. Kim, Tuomas Laakkonen, "Any
   Clifford+T circuit can be controlled with constant T-depth overhead", arXiv:2512.24982,
   https://arxiv.org/abs/2512.24982. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24982.CompanionCNOT

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Controlled CNOT Circuits: Low Toffoli-Count Synthesis (Theorem 2)

This module formalizes the block-diagonal assembly and construction half of Theorem 2
(`thm:cnotcontrolled`) of Isaac H. Kim and Tuomas Laakkonen, *"Any Clifford+T circuit can be
controlled with constant T-depth overhead"* (`arXiv:2512.24982`, Section 3.1).

## Main definitions

- `blockEmb`, `blockEmbedGL`: block wire embeddings and single-block matrices in
  `GL (Fin n) (ZMod 2)`.

## Main results

- `controlled_cnot_toffoliCount` (Theorem 2, construction half): `c(U_A)` can be implemented
  without ancillas over `cliffordToffoliGateSet` using exactly `n - c` Toffoli gates, where
  `c = Module.finrank (ZMod 2) (LinearMap.ker (A.val - 1).mulVecLin)`.
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset
open scoped Polynomial

/-! ### Block embeddings and Theorem 2 (construction half, `thm:cnotcontrolled`) -/

/-- Embedding of block `k`'s `r k` wires into the flattened `n`-qubit register (`∑ i, r i = n`). -/
@[expose] def blockEmb {s n : ℕ} (r : Fin s → ℕ) (hsum : ∑ i : Fin s, r i = n) (k : Fin s) :
    Fin (r k) ↪ Fin n :=
  ⟨fun j ↦ Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩), fun j₁ j₂ h ↦ by
    have h1 := finSigmaFinEquiv.injective (Fin.cast_injective hsum h)
    exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2⟩

theorem blockEmb_disjoint {s n : ℕ} (r : Fin s → ℕ) (hsum : ∑ i : Fin s, r i = n)
    {k₁ k₂ : Fin s} (hk : k₁ ≠ k₂) (j₁ : Fin (r k₁)) (j₂ : Fin (r k₂)) :
    blockEmb r hsum k₁ j₁ ≠ blockEmb r hsum k₂ j₂ := by
  intro h
  have h1 := finSigmaFinEquiv.injective (Fin.cast_injective hsum h)
  exact hk (Sigma.mk.inj_iff.mp h1).1

/-- Embed an invertible `r k × r k` matrix `M` as a single diagonal block in `GL (Fin n) (ZMod 2)`,
acting as the identity on all other blocks. -/
def blockEmbedGL {s n : ℕ} (r : Fin s → ℕ) (hsum : ∑ i : Fin s, r i = n) (k : Fin s)
    (M : GL (Fin (r k)) (ZMod 2)) : GL (Fin n) (ZMod 2) :=
  let mkMat (A : Matrix (Fin (r k)) (Fin (r k)) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
    sigmaBlockDiag r hsum (fun i ↦ if h : i = k then h ▸ A else 1)
  have hmul (A B : Matrix (Fin (r k)) (Fin (r k)) (ZMod 2)) :
      mkMat A * mkMat B = mkMat (A * B) := by
    let e : (Σ i : Fin s, Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
    ext a b
    obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective b
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma]
    by_cases h12 : i₁ = i₂
    · subst h12
      rw [Finset.sum_eq_single i₁]
      · simp only [mkMat]
        change ∑ j : Fin (r i₁),
          sigmaBlockDiag r hsum (fun i ↦ if h : i = k then h ▸ A else 1)
            (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₁⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j⟩)) *
          sigmaBlockDiag r hsum (fun i ↦ if h : i = k then h ▸ B else 1)
            (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₂⟩)) =
          sigmaBlockDiag r hsum (fun i ↦ if h : i = k then h ▸ (A * B) else 1)
            (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₁⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₂⟩))
        simp_rw [sigmaBlockDiag_apply_same]
        by_cases hik : i₁ = k
        · subst hik; simp [Matrix.mul_apply]
        · simp [hik, Matrix.one_apply]
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        change sigmaBlockDiag r hsum _ (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₁⟩))
            (Fin.cast hsum (finSigmaFinEquiv ⟨i', j⟩)) * _ = 0
        rw [sigmaBlockDiag_apply_ne _ _ _ hi'.symm, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i₁) hi
    · have hRHS : mkMat (A * B) (e ⟨i₁, j₁⟩) (e ⟨i₂, j₂⟩) = 0 :=
        sigmaBlockDiag_apply_ne _ _ _ h12 j₁ j₂
      rw [hRHS]
      refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hi1 : i₁ = i'
      · subst hi1
        change _ * sigmaBlockDiag r hsum _ (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j⟩))
            (Fin.cast hsum (finSigmaFinEquiv ⟨i₂, j₂⟩)) = 0
        rw [sigmaBlockDiag_apply_ne _ _ _ h12, mul_zero]
      · change sigmaBlockDiag r hsum _ (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₁⟩))
            (Fin.cast hsum (finSigmaFinEquiv ⟨i', j⟩)) * _ = 0
        rw [sigmaBlockDiag_apply_ne _ _ _ hi1, zero_mul]
  have hone : mkMat 1 = 1 := by
    let e : (Σ i : Fin s, Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
    ext a b
    obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective b
    rw [Matrix.one_apply]
    by_cases h12 : i₁ = i₂
    · subst h12
      change sigmaBlockDiag r hsum
          (fun i ↦ if h : i = k then h ▸ (1 : Matrix (Fin (r k)) (Fin (r k)) (ZMod 2)) else 1)
          (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₁⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₂⟩)) =
        if e ⟨i₁, j₁⟩ = e ⟨i₁, j₂⟩ then 1 else 0
      rw [sigmaBlockDiag_apply_same]
      have hiff : e ⟨i₁, j₁⟩ = e ⟨i₁, j₂⟩ ↔ j₁ = j₂ := by
        rw [e.apply_eq_iff_eq, Sigma.mk.inj_iff]; simp
      rw [if_congr hiff rfl rfl]
      by_cases hik : i₁ = k
      · subst hik; simp [Matrix.one_apply]
      · simp [hik, Matrix.one_apply]
    · have hne : e ⟨i₁, j₁⟩ ≠ e ⟨i₂, j₂⟩ := fun h ↦ h12 (Sigma.mk.inj_iff.mp (e.injective h)).1
      rw [ite_eq_right hne]
      exact sigmaBlockDiag_apply_ne _ _ _ h12 j₁ j₂
  ⟨mkMat M.val, mkMat M.inv, by rw [hmul, M.val_inv, hone], by rw [hmul, M.inv_val, hone]⟩

/-- Placing `cnotUnitary M` along `blockEmb r hsum k` equals
`cnotUnitary (blockEmbedGL r hsum k M)`. -/
theorem place_blockEmb_cnotUnitary {s n : ℕ} (r : Fin s → ℕ) (hsum : ∑ i : Fin s, r i = n)
    (k : Fin s) (M : GL (Fin (r k)) (ZMod 2)) :
    place (blockEmb r hsum k) (cnotUnitary M) = cnotUnitary (blockEmbedGL r hsum k M) := by
  let e : (Σ i : Fin s, Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  apply Subtype.ext
  ext y x
  rw [place_apply, cnotUnitary_apply, cnotUnitary_apply]
  have hmulVec (a : Fin n) :
      ((blockEmbedGL r hsum k M).val *ᵥ vecBoolToZMod2 x) a =
        if h : (e.symm a).1 = k then
          (M.val *ᵥ vecBoolToZMod2 (x ∘ blockEmb r hsum k)) (Fin.cast (congrArg r h) (e.symm a).2)
        else vecBoolToZMod2 x a := by
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective a
    have hsym : e.symm (e ⟨i, j⟩) = ⟨i, j⟩ := e.symm_apply_apply ⟨i, j⟩
    rw [Matrix.mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
    · generalize e.symm (e ⟨i, j⟩) = p at hsym ⊢
      subst hsym
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceDIte, Fin.cast_refl]
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        change sigmaBlockDiag r hsum (fun i' ↦ if h : i' = i then h ▸ M.val else 1)
            (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩))
            (Fin.cast hsum (finSigmaFinEquiv ⟨i, j'⟩)) * _ = M.val j j' * _
        rw [sigmaBlockDiag_apply_same]
        simp only [↓reduceDIte]
        rfl
      · simp only [hik, ↓reduceDIte]
        rw [Finset.sum_eq_single j]
        · change sigmaBlockDiag r hsum (fun i' ↦ if h : i' = k then h ▸ M.val else 1)
              (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩))
              (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩)) * _ = _
          rw [sigmaBlockDiag_apply_same]
          simp [hik]
        · intro j' _ hj'
          change sigmaBlockDiag r hsum (fun i' ↦ if h : i' = k then h ▸ M.val else 1)
              (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩))
              (Fin.cast hsum (finSigmaFinEquiv ⟨i, j'⟩)) * _ = 0
          rw [sigmaBlockDiag_apply_same]
          simp [hik, Ne.symm hj']
        · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      change sigmaBlockDiag r hsum _ (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨i', j'⟩)) * _ = 0
      rw [sigmaBlockDiag_apply_ne _ _ _ hi'.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hiff : ((∀ a : Fin n, (¬∃ j : Fin (r k), blockEmb r hsum k j = a) → y a = x a) ∧
      vecBoolToZMod2 (y ∘ blockEmb r hsum k) = M.val *ᵥ vecBoolToZMod2 (x ∘ blockEmb r hsum k)) ↔
      vecBoolToZMod2 y = (blockEmbedGL r hsum k M).val *ᵥ vecBoolToZMod2 x := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext a
      rw [hmulVec a]
      obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective a
      have hsym : e.symm (e ⟨i, j⟩) = ⟨i, j⟩ := e.symm_apply_apply ⟨i, j⟩
      generalize e.symm (e ⟨i, j⟩) = p at hsym ⊢
      subst hsym
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceDIte, Fin.cast_refl]
        exact congrFun hon j
      · simp only [hik, ↓reduceDIte]
        have hnot : ¬∃ j' : Fin (r k), blockEmb r hsum k j' = e ⟨i, j⟩ := by
          rintro ⟨j', hj'⟩
          exact hik (Sigma.mk.inj_iff.mp (e.injective hj')).1.symm
        change boolToZMod2 (y (e ⟨i, j⟩)) = boolToZMod2 (x (e ⟨i, j⟩))
        rw [hoff (e ⟨i, j⟩) hnot]
    · intro heq
      refine ⟨fun a ha ↦ ?_, funext fun j ↦ ?_⟩
      · have hpt := congrFun heq a
        rw [hmulVec a] at hpt
        have hne : (e.symm a).1 ≠ k := fun h ↦ by
          refine ha ⟨Fin.cast (congrArg r h) (e.symm a).2, ?_⟩
          have hpair : (⟨k, Fin.cast (congrArg r h) (e.symm a).2⟩ : Σ i, Fin (r i)) = e.symm a := by
            generalize hp : e.symm a = p at h ⊢
            rcases p with ⟨i, j⟩; dsimp only at h ⊢; subst h; rfl
          change e ⟨k, Fin.cast (congrArg r h) (e.symm a).2⟩ = a
          rw [hpair, e.apply_symm_apply]
        simp only [hne, ↓reduceDIte] at hpt
        exact boolToZMod2.injective hpt
      · have hpt := congrFun heq (blockEmb r hsum k j)
        rw [hmulVec (blockEmb r hsum k j)] at hpt
        have hsym : e.symm (blockEmb r hsum k j) = ⟨k, j⟩ := e.symm_apply_apply ⟨k, j⟩
        generalize e.symm (blockEmb r hsum k j) = p at hsym hpt
        subst hsym
        simpa using hpt
  rw [← ite_and, if_congr hiff rfl rfl]

/-- Lifting `place e (controlledUnitary U)` when `e = consEmb 0 (e'.trans (targetEmb n))` gives
`controlledUnitary (place e' U)`. -/
theorem place_consEmb_controlledUnitary {r n : ℕ} (e' : Fin r ↪ Fin n)
    (U : unitaryGroup (Fin r → Bool) ℂ) :
    place (consEmb (0 : Fin (n + 1)) (e'.trans (targetEmb n))
        (fun i ↦ Fin.succ_ne_zero (e' i))) (controlledUnitary U) =
      controlledUnitary (place e' U) := by
  let emb := consEmb (0 : Fin (n + 1)) (e'.trans (targetEmb n)) (fun i ↦ Fin.succ_ne_zero (e' i))
  apply Subtype.ext
  ext y x
  rw [place_apply, controlledUnitary_apply, controlledUnitary_apply, place_apply]
  have hcomp (z : Fin (n + 1) → Bool) : (z ∘ emb) ∘ Fin.succ = (z ∘ Fin.succ) ∘ e' := by
    funext i; rfl
  have hiff_off : (∀ j : Fin (n + 1), (¬∃ i : Fin (r + 1), emb i = j) → y j = x j) ↔
      ∀ j : Fin n, (¬∃ i : Fin r, e' i = j) → (y ∘ Fin.succ) j = (x ∘ Fin.succ) j := by
    constructor
    · intro h j hj
      refine h j.succ fun ⟨i, hi⟩ ↦ ?_
      revert hi
      refine Fin.cases (fun hi ↦ Fin.succ_ne_zero j hi.symm)
        (fun i' hi' ↦ hj ⟨i', Fin.succ_injective _ hi'⟩) i
    · intro h j
      refine Fin.cases (fun hj ↦ absurd ⟨0, rfl⟩ hj) (fun j' hj ↦ h j' fun ⟨i', hi'⟩ ↦ ?_) j
      exact hj ⟨i'.succ, congrArg Fin.succ hi'⟩
  change (if ∀ j : Fin (n + 1), (¬∃ i : Fin (r + 1), emb i = j) → y j = x j then
      if (y ∘ emb) 0 = (x ∘ emb) 0 then
        if (x ∘ emb) 0 = true then (U : Matrix _ _ ℂ) ((y ∘ emb) ∘ Fin.succ) ((x ∘ emb) ∘ Fin.succ)
        else if (y ∘ emb) ∘ Fin.succ = (x ∘ emb) ∘ Fin.succ then 1 else 0
      else 0 else 0) = _
  have hemb0 : emb 0 = 0 := rfl
  by_cases h0 : y 0 = x 0
  · rw [ite_eq_left h0]
    cases hx0 : x 0
    · have hy0 : y 0 = false := h0.trans hx0
      simp only [Function.comp_apply, hemb0, hy0, hx0, ↓reduceIte, Bool.false_eq_true, hcomp]
      rw [← ite_and]
      have hiff_f : ((∀ j : Fin (n + 1), (¬∃ i : Fin (r + 1), emb i = j) → y j = x j) ∧
          (y ∘ Fin.succ) ∘ e' = (x ∘ Fin.succ) ∘ e') ↔ y ∘ Fin.succ = x ∘ Fin.succ := by
        constructor
        · rintro ⟨hoff, hon⟩
          funext j
          by_cases hj : ∃ i, e' i = j
          · obtain ⟨i, rfl⟩ := hj; exact congrFun hon i
          · exact hiff_off.mp hoff j hj
        · intro hs
          exact ⟨hiff_off.mpr (fun j _ ↦ congrFun hs j), congrArg (· ∘ e') hs⟩
      exact if_congr hiff_f rfl rfl
    · have hy0 : y 0 = true := h0.trans hx0
      simp only [Function.comp_apply, hemb0, hy0, hx0, ↓reduceIte, hcomp]
      exact if_congr hiff_off rfl rfl
  · rw [ite_eq_right h0]
    by_cases hoff : ∀ j : Fin (n + 1), (¬∃ i : Fin (r + 1), emb i = j) → y j = x j
    · rw [ite_eq_left hoff, ite_eq_right (by simpa [Function.comp_apply, hemb0] using h0)]
    · rw [ite_eq_right hoff]

/-- The product of all single-block embeddings `blockEmbedGL r hsum k (M k)` equals the full
block-diagonal matrix `sigmaBlockDiag r hsum (fun k ↦ (M k).val)`. -/
theorem prod_blockEmbedGL {s n : ℕ} (r : Fin s → ℕ) (hsum : ∑ i : Fin s, r i = n)
    (M : ∀ k : Fin s, GL (Fin (r k)) (ZMod 2)) :
    (((List.finRange s).map fun k ↦ blockEmbedGL r hsum k (M k)).prod).val =
      sigmaBlockDiag r hsum (fun k ↦ (M k).val) := by
  let e : (Σ i : Fin s, Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  have haux : ∀ (l : List (Fin s)), l.Nodup →
      ((l.map fun k ↦ blockEmbedGL r hsum k (M k)).prod).val =
      sigmaBlockDiag r hsum (fun k ↦ if k ∈ l then (M k).val else 1) := by
    intro l
    induction l with
    | nil =>
      intro _
      ext a b
      obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective a
      obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective b
      simp only [List.map_nil, List.prod_nil, Units.val_one, Matrix.one_apply, List.not_mem_nil,
        ↓reduceIte]
      by_cases h12 : i₁ = i₂
      · subst h12
        change (if e ⟨i₁, j₁⟩ = e ⟨i₁, j₂⟩ then (1 : ZMod 2) else 0) =
          sigmaBlockDiag r hsum (fun _ ↦ (1 : Matrix _ _ (ZMod 2)))
            (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₁⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₂⟩))
        rw [sigmaBlockDiag_apply_same, Matrix.one_apply]
        have hiff : e ⟨i₁, j₁⟩ = e ⟨i₁, j₂⟩ ↔ j₁ = j₂ := by
          rw [e.apply_eq_iff_eq, Sigma.mk.inj_iff]; simp
        exact if_congr hiff rfl rfl
      · have hne : e ⟨i₁, j₁⟩ ≠ e ⟨i₂, j₂⟩ := fun h ↦ h12 (Sigma.mk.inj_iff.mp (e.injective h)).1
        rw [ite_eq_right hne]
        exact (sigmaBlockDiag_apply_ne _ _ _ h12 j₁ j₂).symm
    | cons k l ih =>
      intro hnd
      obtain ⟨hknl, hlnd⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.prod_cons, Units.val_mul, ih hlnd]
      ext a b
      obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective a
      obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective b
      rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma]
      by_cases h12 : i₁ = i₂
      · subst h12
        rw [Finset.sum_eq_single i₁]
        · change ∑ j : Fin (r i₁),
            sigmaBlockDiag r hsum (fun i ↦ if h : i = k then h ▸ (M k).val else 1)
              (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₁⟩))
              (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j⟩)) *
            sigmaBlockDiag r hsum (fun i ↦ if i ∈ l then (M i).val else 1)
              (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j⟩))
              (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₂⟩)) =
            sigmaBlockDiag r hsum (fun i ↦ if i ∈ k :: l then (M i).val else 1)
              (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₁⟩))
              (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₂⟩))
          simp_rw [sigmaBlockDiag_apply_same]
          by_cases hik : i₁ = k
          · subst hik
            simp only [↓reduceDIte, hknl, ↓reduceIte, List.mem_cons_self]
            rw [Finset.sum_eq_single j₂]
            · simp
            · intro j _ hj; simp [hj]
            · intro h; exact absurd (Finset.mem_univ j₂) h
          · simp only [hik, ↓reduceDIte, List.mem_cons, false_or]
            rw [Finset.sum_eq_single j₁]
            · simp
            · intro j _ hj; simp [Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ j₁) h
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          change sigmaBlockDiag r hsum _ (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₁⟩))
              (Fin.cast hsum (finSigmaFinEquiv ⟨i', j⟩)) * _ = 0
          rw [sigmaBlockDiag_apply_ne _ _ _ hi'.symm, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i₁) hi
      · change _ = sigmaBlockDiag r hsum _ (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₁⟩))
            (Fin.cast hsum (finSigmaFinEquiv ⟨i₂, j₂⟩))
        rw [sigmaBlockDiag_apply_ne _ _ _ h12 j₁ j₂]
        refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hi1 : i₁ = i'
        · subst hi1
          change _ * sigmaBlockDiag r hsum _ (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j⟩))
              (Fin.cast hsum (finSigmaFinEquiv ⟨i₂, j₂⟩)) = 0
          rw [sigmaBlockDiag_apply_ne _ _ _ h12, mul_zero]
        · change sigmaBlockDiag r hsum _ (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, j₁⟩))
              (Fin.cast hsum (finSigmaFinEquiv ⟨i', j⟩)) * _ = 0
          rw [sigmaBlockDiag_apply_ne _ _ _ hi1, zero_mul]
  rw [haux (List.finRange s) (List.nodup_finRange s)]
  congr 1; funext k; simp

/-- **Theorem 2 (construction half, `thm:cnotcontrolled`)**: Given any `n`-qubit CNOT circuit with
parity matrix `A : GL (Fin n) (ZMod 2)`, its controlled version `c(U_A)` can be implemented without
ancillas over `cliffordToffoliGateSet` using exactly `n - c` Toffoli gates, where
`c = Module.finrank (ZMod 2) (LinearMap.ker (A.val - 1).mulVecLin)` equals the number of
`(X + 1)^d` generalized Jordan blocks of `A`. -/
theorem controlled_cnot_toffoliCount {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    ∃ W : Circuit (n + 1),
      Circuit.IsOver cliffordToffoliGateSet W ∧
      Circuit.matrix W = controlledUnitary (cnotUnitary A) ∧
      toffoliCount W =
        n - Module.finrank (ZMod 2) (LinearMap.ker (A.val - 1).mulVecLin) := by
  classical
  obtain ⟨rcf⟩ := generalized_jordan_normal_form A.val
  have hc_eq : (Finset.univ.filter fun i : Fin rcf.numBlocks ↦
      rcf.irred i = Polynomial.X + 1).card =
      Module.finrank (ZMod 2) (LinearMap.ker (A.val - 1).mulVecLin) :=
    eigenblocks_eq_finrank_ker A rcf
  let r : Fin rcf.numBlocks → ℕ := fun k ↦ (rcf.irred k ^ rcf.exp k).natDegree
  have hr_pos (k : Fin rcf.numBlocks) : 1 ≤ r k := by
    dsimp only [r]
    rw [(rcf.irred_monic k).natDegree_pow]
    have hq1 : 1 ≤ (rcf.irred k).natDegree := by
      by_contra h0
      exact (rcf.irred_irreducible k).not_isUnit
        (Polynomial.eq_one_of_monic_natDegree_zero (rcf.irred_monic k)
          (Nat.eq_zero_of_not_pos h0) ▸ isUnit_one)
    exact Nat.mul_pos (rcf.exp_pos k) hq1
  let blockGL (k : Fin rcf.numBlocks) : GL (Fin (r k)) (ZMod 2) :=
    companionGL (r k) (rcf.irred k ^ rcf.exp k) (hr_pos k) (rcf.coeff_zero_eq_one_of_gl A k)
  -- For each block `k`, build its controlled circuit `W_k : Circuit (r k + 1)`.
  have hblock (k : Fin rcf.numBlocks) :
      ∃ Wk : Circuit (r k + 1),
        Circuit.IsOver cliffordToffoliGateSet Wk ∧
        Circuit.matrix Wk = controlledUnitary (cnotUnitary (blockGL k)) ∧
        toffoliCount Wk = if rcf.irred k = Polynomial.X + 1 then r k - 1 else r k := by
    by_cases hxp1 : rcf.irred k = Polynomial.X + 1
    · rw [ite_eq_left hxp1]
      have hdeg_eq : r k = rcf.exp k := by
        dsimp only [r]
        have hmon : (Polynomial.X + 1 : (ZMod 2)[X]).Monic := Polynomial.monic_X_add_C 1
        rw [hxp1, hmon.natDegree_pow]; simp
      obtain ⟨Wk0, h1, h2, h3⟩ := controlled_xp1_companion (d := rcf.exp k) (rcf.exp_pos k)
      have hex : ∃ Wk : Circuit (r k + 1),
          Circuit.IsOver cliffordToffoliGateSet Wk ∧
          Circuit.matrix Wk = controlledUnitary (cnotUnitary (blockGL k)) ∧
          toffoliCount Wk = r k - 1 := by
        refine ⟨Wk0.mapWires (finCongr (congrArg (· + 1) hdeg_eq.symm)),
          isOver_mapWires _ h1, ?_, ?_⟩
        · rw [circuit_matrix_mapWires_eq_place, h2]
          apply Subtype.ext; ext y x
          -- Reindex `finCongr` along `hdeg_eq` and `hxp1`.
          have hsub : ∀ (m : ℕ) (f : (ZMod 2)[X]) (hm : m = rcf.exp k)
              (hf : f = (Polynomial.X + 1 : (ZMod 2)[X]) ^ rcf.exp k)
              (hm1 : 1 ≤ m) (hf0 : f.coeff 0 = 1),
              place (finCongr (congrArg (· + 1) hm.symm))
                (controlledUnitary (cnotUnitary (companionGL (rcf.exp k)
                  ((Polynomial.X + 1 : (ZMod 2)[X]) ^ rcf.exp k) (rcf.exp_pos k)
                  (by rw [Polynomial.coeff_zero_eq_eval_zero]; simp)))) =
              controlledUnitary (cnotUnitary (companionGL m f hm1 hf0)) := by
            intro m f hm hf hm1 hf0
            subst hm; subst hf
            apply Subtype.ext; ext a b
            rw [place_apply]
            have htriv : ∀ j, (¬∃ i, (finCongr rfl).toEmbedding i = j) → a j = b j :=
              fun j hj ↦ absurd ⟨j, rfl⟩ hj
            rw [ite_eq_left htriv]; rfl
          exact congrFun (congrFun (congrArg Subtype.val
            (hsub (r k) (rcf.irred k ^ rcf.exp k) hdeg_eq (by rw [hxp1]) (hr_pos k)
              (rcf.coeff_zero_eq_one_of_gl A k))) y) x
        · rw [toffoliCount_mapWires]; exact h3.trans (by omega)
      exact hex
    · rw [ite_eq_right hxp1]
      -- Since `rcf.irred k ≠ X + 1` and `coeff 0 = 1`, `r k ≥ 2` and some middle coeff is `1`.
      have hdeg2 : 2 ≤ r k := by
        by_contra hlt
        have hr1 : r k = 1 := by have := hr_pos k; omega
        have he1 : rcf.exp k = 1 := by
          dsimp only [r] at hr1
          rw [(rcf.irred_monic k).natDegree_pow] at hr1
          have hq1 : 1 ≤ (rcf.irred k).natDegree := by
            by_contra h0
            exact (rcf.irred_irreducible k).not_isUnit
              (Polynomial.eq_one_of_monic_natDegree_zero (rcf.irred_monic k)
                (Nat.eq_zero_of_not_pos h0) ▸ isUnit_one)
          nlinarith [rcf.exp_pos k]
        have hqdeg : (rcf.irred k).natDegree = 1 := by
          dsimp only [r] at hr1
          rw [(rcf.irred_monic k).natDegree_pow, he1, one_mul] at hr1
          exact hr1
        have hc0 : (rcf.irred k).coeff 0 = 1 := by
          have h := rcf.coeff_zero_eq_one_of_gl A k
          rwa [he1, pow_one] at h
        apply hxp1
        ext m
        by_cases hm0 : m = 0
        · subst hm0; simp [hc0]
        · by_cases hm1 : m = 1
          · subst hm1
            have hlc := (rcf.irred_monic k).leadingCoeff
            rw [Polynomial.leadingCoeff, hqdeg] at hlc
            rw [hlc, Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_one]; simp
          · have hdeg1 : (Polynomial.X + 1 : (ZMod 2)[X]).natDegree = 1 := by simp
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      have hmid : ∃ j : Fin (r k), 0 < j.1 ∧ (rcf.irred k ^ rcf.exp k).coeff j.1 = 1 := by
        -- Evaluate `f_k` at `1`: since `X + 1 ∤ f_k`, `f_k.eval 1 ≠ 0`, hence `= 1`.
        have heval1 : (rcf.irred k ^ rcf.exp k).eval 1 ≠ 0 := by
          intro h0
          rw [Polynomial.eval_pow] at h0
          have hq0 : (rcf.irred k).eval 1 = 0 := eq_zero_of_pow_eq_zero h0
          have hdvd : (Polynomial.X + 1 : (ZMod 2)[X]) ∣ rcf.irred k := by
            have hsub : (Polynomial.X - Polynomial.C (1 : ZMod 2)) = Polynomial.X + 1 := by
              rw [Polynomial.C_1, sub_eq_add_neg]
              have hneg : -(1 : (ZMod 2)[X]) = 1 := by
                ext m; rw [Polynomial.coeff_neg, Polynomial.coeff_one]
                split_ifs <;> decide
              rw [hneg]
            rw [← hsub]
            exact Polynomial.dvd_iff_isRoot.mpr hq0
          obtain ⟨u, hu⟩ := hdvd
          have hnu : ¬ IsUnit (Polynomial.X + 1 : (ZMod 2)[X]) := fun h ↦ by
            have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit h
            have hdeg1 : (Polynomial.X + 1 : (ZMod 2)[X]).natDegree = 1 :=
              Polynomial.natDegree_X_add_C 1
            omega
          rcases (rcf.irred_irreducible k).isUnit_or_isUnit hu with h1 | hu_unit
          · exact hnu h1
          · have hassoc : Associated (Polynomial.X + 1 : (ZMod 2)[X]) (rcf.irred k) :=
              ⟨hu_unit.unit, by simpa [mul_comm] using hu.symm⟩
            exact hxp1 (Polynomial.eq_of_monic_of_associated
              (Polynomial.monic_X_add_C 1) (rcf.irred_monic k) hassoc).symm
        by_contra hno
        push Not at hno
        have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        have hzero_mid (j : ℕ) (hj0 : 0 < j) (hjlt : j < r k) :
            (rcf.irred k ^ rcf.exp k).coeff j = 0 :=
          (hz2 _).resolve_right (hno ⟨j, hjlt⟩ hj0)
        have hf_eval : (rcf.irred k ^ rcf.exp k).eval 1 =
            ∑ j ∈ Finset.range (r k + 1), (rcf.irred k ^ rcf.exp k).coeff j := by
          have hlt : (rcf.irred k ^ rcf.exp k).natDegree < r k + 1 := by dsimp only [r]; omega
          rw [Polynomial.eval_eq_sum_range' (n := r k + 1) hlt]
          simp
        rw [hf_eval, Finset.sum_range_succ] at heval1
        have hsum_zero : (∑ j ∈ Finset.range (r k - 1),
            (rcf.irred k ^ rcf.exp k).coeff (j + 1)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ hzero_mid (j + 1) (by omega)
            (by simp only [Finset.mem_range] at hj; omega)
        have hrange_eq : ∑ j ∈ Finset.range (r k), (rcf.irred k ^ rcf.exp k).coeff j =
            (∑ j ∈ Finset.range (r k - 1), (rcf.irred k ^ rcf.exp k).coeff (j + 1)) +
            (rcf.irred k ^ rcf.exp k).coeff 0 := by
          have hr' : r k = (r k - 1) + 1 := by omega
          conv_lhs => rw [hr', Finset.sum_range_succ']
        have hlc : (rcf.irred k ^ rcf.exp k).coeff (r k) = 1 :=
          ((rcf.irred_monic k).pow (rcf.exp k)).leadingCoeff
        have hc0 := rcf.coeff_zero_eq_one_of_gl A k
        have h11 : (1 : ZMod 2) + 1 = 0 := rfl
        have htot : (∑ j ∈ Finset.range (r k), (rcf.irred k ^ rcf.exp k).coeff j) +
            (rcf.irred k ^ rcf.exp k).coeff (r k) = 0 := by
          rw [hrange_eq, hsum_zero, zero_add, hc0, hlc, h11]
        exact heval1 htot
      obtain ⟨Wk, h1, h2, _, h4⟩ :=
        controlled_companion_matrix hdeg2 (rcf.irred k ^ rcf.exp k)
          (rcf.coeff_zero_eq_one_of_gl A k)
      exact ⟨Wk, h1, h2, h4 hmid⟩
  choose Wblock hWb_over hWb_mat hWb_cnt using hblock
  let blockCtrlEmb (k : Fin rcf.numBlocks) : Fin (r k + 1) ↪ Fin (n + 1) :=
    consEmb (0 : Fin (n + 1)) ((blockEmb r rcf.sum_deg k).trans (targetEmb n))
      (fun j ↦ Fin.succ_ne_zero _)
  -- Put blocks in reverse order so `Circuit.matrix` multiplies them in forward `finRange` order.
  let Wdiag : Circuit (n + 1) :=
    ((List.finRange rcf.numBlocks).reverse.map fun k ↦
      (Wblock k).mapWires (blockCtrlEmb k)).flatten
  obtain ⟨CS, hCS_over, hCS_mat⟩ := exists_cnotCircuit_of_invertible rcf.basisChange
  obtain ⟨CSinv, hCSinv_over, hCSinv_mat⟩ := exists_cnotCircuit_of_invertible rcf.basisChange⁻¹
  let W : Circuit (n + 1) :=
    CS.mapWires (targetEmb n) ++ Wdiag ++ CSinv.mapWires (targetEmb n)
  have hdiag_props :
      Circuit.IsOver cliffordToffoliGateSet Wdiag ∧
      Circuit.matrix Wdiag = controlledUnitary (cnotUnitary
        (((List.finRange rcf.numBlocks).map fun k ↦
          blockEmbedGL r rcf.sum_deg k (blockGL k)).prod)) ∧
      toffoliCount Wdiag =
        ∑ k : Fin rcf.numBlocks, if rcf.irred k = Polynomial.X + 1 then r k - 1 else r k := by
    have haux : ∀ l : List (Fin rcf.numBlocks),
        let C := (l.reverse.map fun k ↦ (Wblock k).mapWires (blockCtrlEmb k)).flatten
        Circuit.IsOver cliffordToffoliGateSet C ∧
        Circuit.matrix C = controlledUnitary (cnotUnitary
          ((l.map fun k ↦ blockEmbedGL r rcf.sum_deg k (blockGL k)).prod)) ∧
        toffoliCount C = (l.map fun k ↦
          if rcf.irred k = Polynomial.X + 1 then r k - 1 else r k).sum := by
      intro l
      induction l with
      | nil =>
        refine ⟨isOver_nil _, ?_, by simp⟩
        simp [cnotUnitary_one, controlledUnitary_one]
      | cons k l ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        have hsplit : ((k :: l).reverse.map fun j ↦ (Wblock j).mapWires (blockCtrlEmb j)).flatten =
            (l.reverse.map fun j ↦ (Wblock j).mapWires (blockCtrlEmb j)).flatten ++
            (Wblock k).mapWires (blockCtrlEmb k) := by
          simp [List.reverse_cons, List.map_append, List.flatten_append]
        refine ⟨?_, ?_, ?_⟩
        · rw [hsplit]
          exact isOver_append h1 (isOver_mapWires _ (hWb_over k))
        · rw [hsplit, Circuit.matrix_append, h2, circuit_matrix_mapWires_eq_place, hWb_mat k,
            place_consEmb_controlledUnitary, place_blockEmb_cnotUnitary, ← controlledUnitary_mul,
            ← cnotUnitary_mul, List.map_cons, List.prod_cons]
        · rw [hsplit, toffoliCount_append, toffoliCount_mapWires, h3, hWb_cnt k, List.map_cons,
            List.sum_cons, Nat.add_comm]
    obtain ⟨h1, h2, h3⟩ := haux (List.finRange rcf.numBlocks)
    refine ⟨h1, h2, ?_⟩
    rw [h3, ← Fin.sum_univ_def]
  obtain ⟨hD_over, hD_mat, hD_cnt⟩ := hdiag_props
  refine ⟨W, ?_, ?_, ?_⟩
  · have hS1 : Circuit.IsOver cliffordToffoliGateSet (CS.mapWires (targetEmb n)) :=
      isOver_mapWires _ (isOver_mono (cnotGateSet_subset_clifford.trans
        cliffordGateSet_subset_cliffordToffoli) hCS_over)
    have hS2 : Circuit.IsOver cliffordToffoliGateSet (CSinv.mapWires (targetEmb n)) :=
      isOver_mapWires _ (isOver_mono (cnotGateSet_subset_clifford.trans
        cliffordGateSet_subset_cliffordToffoli) hCSinv_over)
    exact isOver_append (isOver_append hS1 hD_over) hS2
  · rw [Circuit.matrix_append, Circuit.matrix_append, circuit_matrix_mapWires_eq_place,
      circuit_matrix_mapWires_eq_place, hD_mat, hCS_mat, hCSinv_mat]
    let Dgl : GL (Fin n) (ZMod 2) :=
      ((List.finRange rcf.numBlocks).map fun k ↦ blockEmbedGL r rcf.sum_deg k (blockGL k)).prod
    have hDval : Dgl.val =
        sigmaBlockDiag r rcf.sum_deg (fun k ↦ companionMatrix (r k) (rcf.irred k ^ rcf.exp k)) := by
      rw [prod_blockEmbedGL]
      simp_rw [blockGL, companionGL_val]
    have hA_eq : A = rcf.basisChange⁻¹ * Dgl * rcf.basisChange := by
      apply Units.ext
      change A.val = rcf.basisChange.inv * Dgl.val * rcf.basisChange.val
      have hrcf : rcf.basisChange.val * A.val * rcf.basisChange.inv = Dgl.val := by
        rw [hDval]; exact rcf.conj_eq
      rw [← hrcf, Matrix.mul_assoc, Matrix.mul_assoc, rcf.basisChange.inv_val, Matrix.mul_one,
        ← Matrix.mul_assoc, rcf.basisChange.inv_val, Matrix.one_mul]
    conv_rhs => rw [hA_eq]
    rw [cnotUnitary_mul, cnotUnitary_mul, cnotUnitary_inv,
      show (cnotUnitary rcf.basisChange)⁻¹ * cnotUnitary Dgl * cnotUnitary rcf.basisChange =
        (cnotUnitary rcf.basisChange)⁻¹ * cnotUnitary Dgl * ((cnotUnitary rcf.basisChange)⁻¹)⁻¹ by
          simp,
      controlledUnitary_conj]
    simp only [placeTarget_eq_place, mul_assoc, inv_inv]; rfl
  · have hS10 : toffoliCount (CS.mapWires (targetEmb n)) = 0 := by
      rw [toffoliCount_mapWires]
      exact toffoliCount_eq_zero_of_disjoint hCS_over disjoint_cnot_toffoliOnly
    have hS20 : toffoliCount (CSinv.mapWires (targetEmb n)) = 0 := by
      rw [toffoliCount_mapWires]
      exact toffoliCount_eq_zero_of_disjoint hCSinv_over disjoint_cnot_toffoliOnly
    simp only [W, toffoliCount_append, hS10, hS20, hD_cnt, zero_add, add_zero, ← hc_eq]
    -- `∑ k, (if P k then r k - 1 else r k) = (∑ k, r k) - card {k | P k} = n - c`.
    have hsum_add : (∑ k : Fin rcf.numBlocks,
          if rcf.irred k = Polynomial.X + 1 then r k - 1 else r k) +
        (Finset.univ.filter fun k : Fin rcf.numBlocks ↦ rcf.irred k = Polynomial.X + 1).card =
        n := by
      calc (∑ k : Fin rcf.numBlocks, if rcf.irred k = Polynomial.X + 1 then r k - 1 else r k) +
            (Finset.univ.filter fun k : Fin rcf.numBlocks ↦ rcf.irred k = Polynomial.X + 1).card
          = ∑ k : Fin rcf.numBlocks, ((if rcf.irred k = Polynomial.X + 1 then r k - 1 else r k) +
              if rcf.irred k = Polynomial.X + 1 then 1 else 0) := by
            rw [Finset.card_filter, ← Finset.sum_add_distrib]
        _ = ∑ k : Fin rcf.numBlocks, r k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hpos := hr_pos k
            by_cases h : rcf.irred k = Polynomial.X + 1
            · simp [h]; omega
            · simp [h]
        _ = n := rcf.sum_deg
    omega

end Papers.arxiv_2512_24982
