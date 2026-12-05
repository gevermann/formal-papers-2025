module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Padé, Stephen Fenner, Daniel Grier,
   Thomas Thierauf, "Tight bounds on depth-2 QAC-circuits computing parity", arXiv:2504.06433
   (v1), https://arxiv.org/abs/2504.06433. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06433.StateSeparation
public import Papers.arxiv_2504_06433.PolynomialIndecomposability

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.MvPolynomial.Variables

/-!
# The Entanglement Lemma, Gate Simplification Under Bipartitions, and Section 4 Errata

Formalizes the main results of Section 4 of
`main.tex` (`arXiv:2504.06433v1`), including the controlled-phase
generalization from Remark 4.5 (`G_\eta`) and explicit counterexample witnesses for two Section 4
source discrepancies:

- `cPhaseGate_entanglement` and `czGate_entanglement` (`\label{lem:S-entangled}` and Remark 4.5):
  for any qubit subset $S$ and state $\psi$, either $\psi$ is $S$-entangled, `cPhaseGate η S ψ`
  is $S$-entangled, or `cPhaseGate η S` simplifies on $\psi$.
- `cPhaseGate_simplify_of_separatesAt` and `czGate_simplify_of_separatesAt`: if $\psi$ separates
  at $\{A, B\}$ and `cPhaseGate η S ψ` separates at
  $\{C, D\}$, then either `cPhaseGate η S` disappears on $\psi$ or it simplifies to
  `cPhaseGate η T` for some $T \subseteq S$ contained in one of $A, B, C, D$.
- `entanglement_case2_extra_vars_decomposable_counterexample` and
  `simplification_prose_converse_counterexample`: explicit counterexamples to two informal claims
  in the Section 4 prose/proof of `arXiv:2504.06433v1`.

## Source correspondence

- `main.tex` (`arXiv:2504.06433v1`): Section 4
  (`\label{lem:S-entangled}`, Remark 4.5).

## Formalization Notes

- Proof of `\label{lem:S-entangled}`, Case (2) (`arXiv:2504.06433v1`, line 1266): when
  $\ell_1 = |A \cap D \cap S| = 0$ and $\ell_2 = |(A \cap D) \setminus S| > 0$, the four-block
  polynomial `polyState₄` of $\mathrm{C}_S Z(\psi)$ retains the extra non-$S$ variables from
  $A \cap D$ and can be decomposable (`entanglement_case2_extra_vars_decomposable_counterexample`).
  Specializing those non-$S$ blocks via `exists_bilinear_three_ne_zero` preserves $\{C, D\}$
  variable disjointness while reducing to `indecomposable_three_block_sub` (Case 2) or
  `indecomposable_two_block_sub` (Case 4).
- Section 4 prose characterization of gate simplification (`arXiv:2504.06433v1`, line 1035): the
  claim that $\mathrm{C}_S Z$ simplifies to $\mathrm{C}_T Z$ on $\ket{\psi}$ iff
  $\braket{x}{\psi} = 0$ for all $x$ having a $0$ in $S \setminus T$ omits the condition that $x$
  has $1$'s in all positions in $T$ (`simplification_prose_converse_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2504_06433

open Finset MvPolynomial

/-! ### Section 1: Four-Part Subcube Decomposition and Polynomial Reduction -/

section SubcubeReduction

private def splitFinAddEquiv (k₁ k₂ : ℕ) :
    (Fin k₁ → Bool) × (Fin k₂ → Bool) ≃ (Fin (k₁ + k₂) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun s := (fun i ↦ s (Fin.castAdd k₂ i), fun j ↦ s (Fin.natAdd k₁ j))
  left_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv s := by
    ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp [Fin.append_left]
    · simp [Fin.append_right]

private lemma disjoint_inter_sdiff {α : Type*} [DecidableEq α] (U S : Finset α) :
    Disjoint (U ∩ S) (U \ S) :=
  Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2

private lemma inter_union_sdiff {α : Type*} [DecidableEq α] (U S : Finset α) :
    (U ∩ S) ∪ (U \ S) = U := by
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

private noncomputable def splitBitstringEquiv {r : ℕ} (U S : Finset (Fin r)) :
    (Fin ((U ∩ S).card + (U \ S).card) → Bool) ≃ (U → Bool) :=
  (splitFinAddEquiv (U ∩ S).card (U \ S).card).symm.trans
    ((Equiv.prodCongr
      (Equiv.piCongrLeft (fun _ ↦ Bool) (U ∩ S).equivFin).symm
      (Equiv.piCongrLeft (fun _ ↦ Bool) (U \ S).equivFin).symm).trans
      (unionBitstringEquiv (disjoint_inter_sdiff U S) (inter_union_sdiff U S)))

private lemma splitBitstringEquiv_apply_mem {r : ℕ} (U S : Finset (Fin r))
    (s₁ : Fin (U ∩ S).card → Bool) (s₂ : Fin (U \ S).card → Bool)
    (i : U) (hiS : i.1 ∈ S) :
    splitBitstringEquiv U S (Fin.append s₁ s₂) i =
      s₁ ((U ∩ S).equivFin ⟨i.1, Finset.mem_inter.mpr ⟨i.2, hiS⟩⟩) := by
  have happ : (splitFinAddEquiv (U ∩ S).card (U \ S).card).symm (Fin.append s₁ s₂) = (s₁, s₂) :=
    (splitFinAddEquiv (U ∩ S).card (U \ S).card).symm_apply_apply (s₁, s₂)
  have hL := unionBitstringEquiv_apply_left (disjoint_inter_sdiff U S) (inter_union_sdiff U S)
    ((Equiv.piCongrLeft (fun _ ↦ Bool) (U ∩ S).equivFin).symm s₁)
    ((Equiv.piCongrLeft (fun _ ↦ Bool) (U \ S).equivFin).symm s₂)
    ⟨i.1, Finset.mem_inter.mpr ⟨i.2, hiS⟩⟩
  simp only [splitBitstringEquiv, Equiv.trans_apply, happ, Equiv.prodCongr_apply, Prod.map_apply]
  exact hL

private lemma splitBitstringEquiv_allOnes_iff {r : ℕ} (U S : Finset (Fin r))
    (s₁ : Fin (U ∩ S).card → Bool) (s₂ : Fin (U \ S).card → Bool) :
    (∀ i : U, i.1 ∈ S → splitBitstringEquiv U S (Fin.append s₁ s₂) i = true) ↔
      s₁ = (fun _ ↦ true) := by
  constructor
  · intro h
    ext idx
    obtain ⟨⟨x, hx⟩, hidx⟩ := (U ∩ S).equivFin.surjective idx
    have hxU : x ∈ U := (Finset.mem_inter.mp hx).1
    have hxS : x ∈ S := (Finset.mem_inter.mp hx).2
    have hmem := h ⟨x, hxU⟩ hxS
    rw [splitBitstringEquiv_apply_mem U S s₁ s₂ ⟨x, hxU⟩ hxS] at hmem
    simpa [← hidx] using hmem
  · rintro rfl i hiS
    rw [splitBitstringEquiv_apply_mem U S (fun _ ↦ true) s₂ i hiS]

private lemma fourPartEquiv_apply_U₁ {r : ℕ} {U₁ U₂ U₃ U₄ : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) (h14 : Disjoint U₁ U₄)
    (h23 : Disjoint U₂ U₃) (h24 : Disjoint U₂ U₄) (h34 : Disjoint U₃ U₄)
    (hcov : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ)
    (s : U₁ → Bool) (t : U₂ → Bool) (u : U₃ → Bool) (v : U₄ → Bool)
    {k : Fin r} (hk : k ∈ U₁) :
    fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v) k = s ⟨k, hk⟩ :=
  dite_eq_left hk

private lemma fourPartEquiv_apply_U₂ {r : ℕ} {U₁ U₂ U₃ U₄ : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) (h14 : Disjoint U₁ U₄)
    (h23 : Disjoint U₂ U₃) (h24 : Disjoint U₂ U₄) (h34 : Disjoint U₃ U₄)
    (hcov : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ)
    (s : U₁ → Bool) (t : U₂ → Bool) (u : U₃ → Bool) (v : U₄ → Bool)
    {k : Fin r} (hk : k ∈ U₂) :
    fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v) k = t ⟨k, hk⟩ :=
  (dite_eq_right (Finset.disjoint_right.mp h12 hk)).trans (dite_eq_left hk)

private lemma fourPartEquiv_apply_U₃ {r : ℕ} {U₁ U₂ U₃ U₄ : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) (h14 : Disjoint U₁ U₄)
    (h23 : Disjoint U₂ U₃) (h24 : Disjoint U₂ U₄) (h34 : Disjoint U₃ U₄)
    (hcov : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ)
    (s : U₁ → Bool) (t : U₂ → Bool) (u : U₃ → Bool) (v : U₄ → Bool)
    {k : Fin r} (hk : k ∈ U₃) :
    fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v) k = u ⟨k, hk⟩ :=
  (dite_eq_right (Finset.disjoint_right.mp h13 hk)).trans
    ((dite_eq_right (Finset.disjoint_right.mp h23 hk)).trans (dite_eq_left hk))

private lemma fourPartEquiv_apply_U₄ {r : ℕ} {U₁ U₂ U₃ U₄ : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) (h14 : Disjoint U₁ U₄)
    (h23 : Disjoint U₂ U₃) (h24 : Disjoint U₂ U₄) (h34 : Disjoint U₃ U₄)
    (hcov : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ)
    (s : U₁ → Bool) (t : U₂ → Bool) (u : U₃ → Bool) (v : U₄ → Bool)
    {k : Fin r} (hk : k ∈ U₄) :
    fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v) k = v ⟨k, hk⟩ :=
  (dite_eq_right (Finset.disjoint_right.mp h14 hk)).trans
    ((dite_eq_right (Finset.disjoint_right.mp h24 hk)).trans
      (dite_eq_right (Finset.disjoint_right.mp h34 hk)))

private lemma fourPartEquiv_forall_mem_S_iff {r : ℕ} {U₁ U₂ U₃ U₄ : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) (h14 : Disjoint U₁ U₄)
    (h23 : Disjoint U₂ U₃) (h24 : Disjoint U₂ U₄) (h34 : Disjoint U₃ U₄)
    (hcov : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ) (S : Finset (Fin r))
    (s : U₁ → Bool) (t : U₂ → Bool) (u : U₃ → Bool) (v : U₄ → Bool) :
    (∀ j ∈ S, fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v) j = true) ↔
      (∀ i : U₁, i.1 ∈ S → s i = true) ∧
      (∀ i : U₂, i.1 ∈ S → t i = true) ∧
      (∀ i : U₃, i.1 ∈ S → u i = true) ∧
      (∀ i : U₄, i.1 ∈ S → v i = true) := by
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [← fourPartEquiv_apply_U₁ h12 h13 h14 h23 h24 h34 hcov s t u v i.2]
      exact h i.1 hi
    · rw [← fourPartEquiv_apply_U₂ h12 h13 h14 h23 h24 h34 hcov s t u v i.2]
      exact h i.1 hi
    · rw [← fourPartEquiv_apply_U₃ h12 h13 h14 h23 h24 h34 hcov s t u v i.2]
      exact h i.1 hi
    · rw [← fourPartEquiv_apply_U₄ h12 h13 h14 h23 h24 h34 hcov s t u v i.2]
      exact h i.1 hi
  · rintro ⟨h1, h2, h3, h4⟩ j hjS
    have hjU : j ∈ U₁ ∪ U₂ ∪ U₃ ∪ U₄ := hcov ▸ Finset.mem_univ j
    simp only [Finset.mem_union] at hjU
    rcases hjU with ((hj | hj) | hj) | hj
    · rw [fourPartEquiv_apply_U₁ h12 h13 h14 h23 h24 h34 hcov s t u v hj]
      exact h1 ⟨j, hj⟩ hjS
    · rw [fourPartEquiv_apply_U₂ h12 h13 h14 h23 h24 h34 hcov s t u v hj]
      exact h2 ⟨j, hj⟩ hjS
    · rw [fourPartEquiv_apply_U₃ h12 h13 h14 h23 h24 h34 hcov s t u v hj]
      exact h3 ⟨j, hj⟩ hjS
    · rw [fourPartEquiv_apply_U₄ h12 h13 h14 h23 h24 h34 hcov s t u v hj]
      exact h4 ⟨j, hj⟩ hjS

private lemma fourPartEquiv_split_eq {r : ℕ} {U₁ U₂ U₃ U₄ : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) (h14 : Disjoint U₁ U₄)
    (h23 : Disjoint U₂ U₃) (h24 : Disjoint U₂ U₄) (h34 : Disjoint U₃ U₄)
    (hcov : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ) (S : Finset (Fin r))
    (x : Fin r → Bool) :
    x = fourPartEquiv h12 h13 h14 h23 h24 h34 hcov
      (splitBitstringEquiv U₁ S ((splitBitstringEquiv U₁ S).symm (fun i : U₁ ↦ x i.1)),
       splitBitstringEquiv U₂ S ((splitBitstringEquiv U₂ S).symm (fun i : U₂ ↦ x i.1)),
       splitBitstringEquiv U₃ S ((splitBitstringEquiv U₃ S).symm (fun i : U₃ ↦ x i.1)),
       splitBitstringEquiv U₄ S ((splitBitstringEquiv U₄ S).symm (fun i : U₄ ↦ x i.1))) := by
  ext j
  have hjU : j ∈ U₁ ∪ U₂ ∪ U₃ ∪ U₄ := hcov ▸ Finset.mem_univ j
  simp only [Finset.mem_union] at hjU
  rcases hjU with ((hj | hj) | hj) | hj
  · rw [fourPartEquiv_apply_U₁ h12 h13 h14 h23 h24 h34 hcov _ _ _ _ hj]
    simp
  · rw [fourPartEquiv_apply_U₂ h12 h13 h14 h23 h24 h34 hcov _ _ _ _ hj]
    simp
  · rw [fourPartEquiv_apply_U₃ h12 h13 h14 h23 h24 h34 hcov _ _ _ _ hj]
    simp
  · rw [fourPartEquiv_apply_U₄ h12 h13 h14 h23 h24 h34 hcov _ _ _ _ hj]
    simp

private lemma ketTensorUniv_fourPartEquiv {r : ℕ} {U₁ U₂ U₃ U₄ A B : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) (h14 : Disjoint U₁ U₄)
    (h23 : Disjoint U₂ U₃) (h24 : Disjoint U₂ U₄) (h34 : Disjoint U₃ U₄)
    (hcov : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ)
    (hAB : Disjoint A B) (hcovAB : A ∪ B = Finset.univ)
    (hunA : U₁ ∪ U₂ = A) (hunB : U₃ ∪ U₄ = B)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B)
    (s : U₁ → Bool) (t : U₂ → Bool) (u : U₃ → Bool) (v : U₄ → Bool) :
    (ketTensorUniv hAB hcovAB ψA ψB).ofLp
        (fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v)) =
      ψA.ofLp (unionBitstringEquiv h12 hunA (s, t)) *
        ψB.ofLp (unionBitstringEquiv h34 hunB (u, v)) := by
  rw [ketTensorUniv_apply]
  have hAeq :
      (fun i : A ↦ fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v) i.1) =
        unionBitstringEquiv h12 hunA (s, t) := by
    ext i
    have hi : i.1 ∈ U₁ ∪ U₂ := hunA ▸ i.2
    rcases Finset.mem_union.mp hi with hi1 | hi2
    · exact (fourPartEquiv_apply_U₁ h12 h13 h14 h23 h24 h34 hcov s t u v hi1).trans
        (unionBitstringEquiv_apply_left h12 hunA s t ⟨i.1, hi1⟩).symm
    · exact (fourPartEquiv_apply_U₂ h12 h13 h14 h23 h24 h34 hcov s t u v hi2).trans
        (unionBitstringEquiv_apply_right h12 hunA s t ⟨i.1, hi2⟩).symm
  have hBeq :
      (fun j : B ↦ fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v) j.1) =
        unionBitstringEquiv h34 hunB (u, v) := by
    ext j
    have hj : j.1 ∈ U₃ ∪ U₄ := hunB ▸ j.2
    rcases Finset.mem_union.mp hj with hj3 | hj4
    · exact (fourPartEquiv_apply_U₃ h12 h13 h14 h23 h24 h34 hcov s t u v hj3).trans
        (unionBitstringEquiv_apply_left h34 hunB u v ⟨j.1, hj3⟩).symm
    · exact (fourPartEquiv_apply_U₄ h12 h13 h14 h23 h24 h34 hcov s t u v hj4).trans
        (unionBitstringEquiv_apply_right h34 hunB u v ⟨j.1, hj4⟩).symm
  rw [hAeq, hBeq]

private noncomputable def subcubeFourPoly {k₁ k₂ l₁ l₂ m₁ m₂ n₁ n₂ : ℕ}
    (c : (Fin (k₁ + k₂) → Bool) → (Fin (l₁ + l₂) → Bool) → ℂ)
    (d : (Fin (m₁ + m₂) → Bool) → (Fin (n₁ + n₂) → Bool) → ℂ) (α : ℂ) :
    MvPolynomial ((Fin (k₁ + k₂) → Bool) ⊕ (Fin (l₁ + l₂) → Bool) ⊕
      (Fin (m₁ + m₂) → Bool) ⊕ (Fin (n₁ + n₂) → Bool)) ℂ :=
  let T₁ := ∑ s, ∑ t, MvPolynomial.C (c s t) *
    MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr (Sum.inl t))
  let T₂ := ∑ u, ∑ v, MvPolynomial.C (d u v) *
    MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u))) *
    MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v)))
  let S₁ := ∑ s₂, ∑ t₂,
    MvPolynomial.C (c (Fin.append (fun _ ↦ true) s₂) (Fin.append (fun _ ↦ true) t₂)) *
      MvPolynomial.X (Sum.inl (Fin.append (fun _ ↦ true) s₂)) *
      MvPolynomial.X (Sum.inr (Sum.inl (Fin.append (fun _ ↦ true) t₂)))
  let S₂ := ∑ u₂, ∑ v₂,
    MvPolynomial.C (d (Fin.append (fun _ ↦ true) u₂) (Fin.append (fun _ ↦ true) v₂)) *
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (Fin.append (fun _ ↦ true) u₂)))) *
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Fin.append (fun _ ↦ true) v₂))))
  T₁ * T₂ - MvPolynomial.C α * S₁ * S₂

private lemma isDecomposablePoly_of_block_factors {σ ι : Type*} [DecidableEq ι]
    (blk : σ → ι) (iC iD : ι)
    (P' g h : MvPolynomial σ ℂ) (hP' : P' = g * h) (hP'0 : P' ≠ 0)
    (hg_hom : g.IsWeightedHomogeneous (fun v ↦ if blk v = iC then 1 else 0) 1)
    (hh_hom : h.IsWeightedHomogeneous (fun v ↦ if blk v = iD then 1 else 0) 1)
    (hdisj : Disjoint g.vars h.vars) :
    IsDecomposablePoly P' := by
  have hg0 : g ≠ 0 := fun h0 ↦ hP'0 (by rw [hP', h0, zero_mul])
  have hh0 : h ≠ 0 := fun h0 ↦ hP'0 (by rw [hP', h0, mul_zero])
  exact ⟨g, h,
    not_isConstPoly_of_isWeightedHomogeneous_one hg0 hg_hom,
    not_isConstPoly_of_isWeightedHomogeneous_one hh0 hh_hom,
    hdisj, hP'⟩

private lemma isWeightedHomogeneous_sum_pair {σ ι₁ ι₂ F : Type*} [CommSemiring F]
    [Fintype ι₁] [Fintype ι₂] (f : ι₁ → ι₂ → MvPolynomial σ F) (w : σ → ℕ) (d : ℕ)
    (hf : ∀ a b, (f a b).IsWeightedHomogeneous w d) :
    (∑ a : ι₁, ∑ b : ι₂, f a b).IsWeightedHomogeneous w d :=
  isWeightedHomogeneous_sum _ _ _ _ fun a _ ↦ isWeightedHomogeneous_sum _ _ _ _ fun b _ ↦ hf a b

private lemma sum_collapse_zero_block {σ : Type*} {l k : ℕ} (hl : l = 0)
    (f : (Fin (l + k) → Bool) → ℂ) (lam : (Fin k → Bool) → ℂ) (p : MvPolynomial σ ℂ) :
    (∑ t : Fin (l + k) → Bool,
      MvPolynomial.C (f t) * p * MvPolynomial.C (lam (fun j ↦ t (Fin.natAdd l j)))) =
    MvPolynomial.C (∑ t₂ : Fin k → Bool, f (Fin.append (fun _ ↦ true) t₂) * lam t₂) * p := by
  have hsub : Subsingleton (Fin l → Bool) :=
    ⟨fun a b ↦ funext fun ⟨i, hi⟩ ↦ absurd (hl ▸ hi) (Nat.not_lt_zero _)⟩
  rw [← (splitFinAddEquiv l k).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun _ ↦ true)
    (fun t₁ _ ht₁ ↦ absurd (@Subsingleton.elim _ hsub t₁ (fun _ ↦ true)) ht₁)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp_rw [splitFinAddEquiv, Equiv.coe_fn_mk, Fin.append_right, mul_right_comm _ p, ← map_mul]
  simp only [← Finset.sum_mul, ← map_sum]

private lemma rename_polyState₄_cPhaseGate_eq {r : ℕ} (η : ℂ) (S A B C D : Finset (Fin r))
    (hAB : Disjoint A B) (hcovAB : A ∪ B = Finset.univ)
    (hCD : Disjoint C D) (hcovCD : C ∪ D = Finset.univ)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    let U₁ := A ∩ C
    let U₂ := A ∩ D
    let U₃ := B ∩ C
    let U₄ := B ∩ D
    have h12 : Disjoint U₁ U₂ := hCD.mono Finset.inter_subset_right Finset.inter_subset_right
    have h13 : Disjoint U₁ U₃ := hAB.mono Finset.inter_subset_left Finset.inter_subset_left
    have h14 : Disjoint U₁ U₄ := hAB.mono Finset.inter_subset_left Finset.inter_subset_left
    have h23 : Disjoint U₂ U₃ := hAB.mono Finset.inter_subset_left Finset.inter_subset_left
    have h24 : Disjoint U₂ U₄ := hAB.mono Finset.inter_subset_left Finset.inter_subset_left
    have h34 : Disjoint U₃ U₄ := hCD.mono Finset.inter_subset_right Finset.inter_subset_right
    have hunA : U₁ ∪ U₂ = A := by rw [← Finset.inter_union_distrib_left, hcovCD, Finset.inter_univ]
    have hunB : U₃ ∪ U₄ = B := by rw [← Finset.inter_union_distrib_left, hcovCD, Finset.inter_univ]
    have hcov4 : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ := by
      rw [hunA, Finset.union_assoc, hunB, hcovAB]
    let e₁ := splitBitstringEquiv U₁ S
    let e₂ := splitBitstringEquiv U₂ S
    let e₃ := splitBitstringEquiv U₃ S
    let e₄ := splitBitstringEquiv U₄ S
    let eVar :
        ((Fin ((U₁ ∩ S).card + (U₁ \ S).card) → Bool) ⊕
         (Fin ((U₂ ∩ S).card + (U₂ \ S).card) → Bool) ⊕
         (Fin ((U₃ ∩ S).card + (U₃ \ S).card) → Bool) ⊕
         (Fin ((U₄ ∩ S).card + (U₄ \ S).card) → Bool)) ≃
        ((U₁ → Bool) ⊕ (U₂ → Bool) ⊕ (U₃ → Bool) ⊕ (U₄ → Bool)) :=
      Equiv.sumCongr e₁ (Equiv.sumCongr e₂ (Equiv.sumCongr e₃ e₄))
    let c : (Fin ((U₁ ∩ S).card + (U₁ \ S).card) → Bool) →
        (Fin ((U₂ ∩ S).card + (U₂ \ S).card) → Bool) → ℂ :=
      fun s t ↦ ψA.ofLp (unionBitstringEquiv h12 hunA (e₁ s, e₂ t))
    let d : (Fin ((U₃ ∩ S).card + (U₃ \ S).card) → Bool) →
        (Fin ((U₄ ∩ S).card + (U₄ \ S).card) → Bool) → ℂ :=
      fun u v ↦ ψB.ofLp (unionBitstringEquiv h34 hunB (e₃ u, e₄ v))
    MvPolynomial.rename eVar.symm
      (polyState₄ h12 h13 h14 h23 h24 h34 hcov4
        (cPhaseGate η S (ketTensorUniv hAB hcovAB ψA ψB))) =
      subcubeFourPoly c d (1 - η) := by
  intro U₁ U₂ U₃ U₄ h12 h13 h14 h23 h24 h34 hunA hunB hcov4 e₁ e₂ e₃ e₄ eVar c d
  classical
  let k₁ := (U₁ ∩ S).card; let k₂ := (U₁ \ S).card
  let l₁ := (U₂ ∩ S).card; let l₂ := (U₂ \ S).card
  let m₁ := (U₃ ∩ S).card; let m₂ := (U₃ \ S).card
  let n₁ := (U₄ ∩ S).card; let n₂ := (U₄ \ S).card
  let σ' := (Fin (k₁ + k₂) → Bool) ⊕ (Fin (l₁ + l₂) → Bool) ⊕
    (Fin (m₁ + m₂) → Bool) ⊕ (Fin (n₁ + n₂) → Bool)
  let Xs : (Fin (k₁ + k₂) → Bool) → MvPolynomial σ' ℂ := fun s ↦ MvPolynomial.X (Sum.inl s)
  let Yt : (Fin (l₁ + l₂) → Bool) → MvPolynomial σ' ℂ :=
    fun t ↦ MvPolynomial.X (Sum.inr (Sum.inl t))
  let Zu : (Fin (m₁ + m₂) → Bool) → MvPolynomial σ' ℂ :=
    fun u ↦ MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u)))
  let Wv : (Fin (n₁ + n₂) → Bool) → MvPolynomial σ' ℂ :=
    fun v ↦ MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v)))
  have he1 : ∀ s, eVar.symm (Sum.inl (e₁ s)) = Sum.inl s := fun s ↦ by simp [eVar]
  have he2 : ∀ t, eVar.symm (Sum.inr (Sum.inl (e₂ t))) = Sum.inr (Sum.inl t) :=
    fun t ↦ by simp [eVar]
  have he3 : ∀ u, eVar.symm (Sum.inr (Sum.inr (Sum.inl (e₃ u)))) =
      Sum.inr (Sum.inr (Sum.inl u)) := fun u ↦ by simp [eVar]
  have he4 : ∀ v, eVar.symm (Sum.inr (Sum.inr (Sum.inr (e₄ v)))) =
      Sum.inr (Sum.inr (Sum.inr v)) := fun v ↦ by simp [eVar]
  rw [polyState₄_apply, map_sum, ← e₁.sum_comp]
  simp_rw [map_sum, ← e₂.sum_comp, ← e₃.sum_comp, ← e₄.sum_comp]
  simp only [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, he1, he2, he3, he4]
  have hsplit_term : ∀ s t u v,
      MvPolynomial.C ((cPhaseGate η S (ketTensorUniv hAB hcovAB ψA ψB)).ofLp
        (fourPartEquiv h12 h13 h14 h23 h24 h34 hcov4 (e₁ s, e₂ t, e₃ u, e₄ v))) *
        Xs s * Yt t * Zu u * Wv v =
      (MvPolynomial.C (c s t * d u v) * Xs s * Yt t * Zu u * Wv v) -
      (if (∀ i : U₁, i.1 ∈ S → e₁ s i = true) ∧ (∀ i : U₂, i.1 ∈ S → e₂ t i = true) ∧
          (∀ i : U₃, i.1 ∈ S → e₃ u i = true) ∧ (∀ i : U₄, i.1 ∈ S → e₄ v i = true)
       then MvPolynomial.C ((1 - η) * (c s t * d u v)) * Xs s * Yt t * Zu u * Wv v
       else 0) := by
    intro s t u v
    rw [cPhaseGate_apply,
      ketTensorUniv_fourPartEquiv h12 h13 h14 h23 h24 h34 hcov4 hAB hcovAB hunA hunB ψA ψB]
    change MvPolynomial.C ((if ∀ j ∈ S,
        fourPartEquiv h12 h13 h14 h23 h24 h34 hcov4 (e₁ s, e₂ t, e₃ u, e₄ v) j = true
        then η else 1) * (c s t * d u v)) * Xs s * Yt t * Zu u * Wv v = _
    have hiff := fourPartEquiv_forall_mem_S_iff h12 h13 h14 h23 h24 h34 hcov4 S
      (e₁ s) (e₂ t) (e₃ u) (e₄ v)
    split_ifs <;> simp_all [map_mul, map_sub, map_one]; ring
  dsimp only [Xs, Yt, Zu, Wv] at hsplit_term
  simp_rw [hsplit_term, Finset.sum_sub_distrib]
  congr 1
  · simp only [map_mul]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  · have hsum_allOnes : ∀ {a b : ℕ} (U : Finset (Fin r))
        (e : (Fin (a + b) → Bool) ≃ (U → Bool))
        (hall : ∀ x y, (∀ i : U, i.1 ∈ S → e (Fin.append x y) i = true) ↔ x = (fun _ ↦ true))
        (g : (Fin (a + b) → Bool) → MvPolynomial σ' ℂ),
        (∑ x, if ∀ i : U, i.1 ∈ S → e x i = true then g x else 0) =
        ∑ x₂ : Fin b → Bool, g (Fin.append (fun _ ↦ true) x₂) := by
      intro a b U e hall g
      rw [← (splitFinAddEquiv a b).sum_comp, Fintype.sum_prod_type]
      simp_rw [splitFinAddEquiv, Equiv.coe_fn_mk, hall]
      rw [Finset.sum_eq_single (fun _ ↦ true)
        (fun x₁ _ hx₁ ↦ Finset.sum_eq_zero fun x₂ _ ↦ by simp [hx₁])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    have hite_split : ∀ s t u v,
        (if (∀ i : U₁, i.1 ∈ S → e₁ s i = true) ∧ (∀ i : U₂, i.1 ∈ S → e₂ t i = true) ∧
            (∀ i : U₃, i.1 ∈ S → e₃ u i = true) ∧ (∀ i : U₄, i.1 ∈ S → e₄ v i = true)
         then MvPolynomial.C ((1 - η) * (c s t * d u v)) * Xs s * Yt t * Zu u * Wv v
         else 0) =
        if ∀ i : U₁, i.1 ∈ S → e₁ s i = true then
          if ∀ i : U₂, i.1 ∈ S → e₂ t i = true then
            if ∀ i : U₃, i.1 ∈ S → e₃ u i = true then
              if ∀ i : U₄, i.1 ∈ S → e₄ v i = true then
                MvPolynomial.C ((1 - η) * (c s t * d u v)) * Xs s * Yt t * Zu u * Wv v
              else 0
            else 0
          else 0
        else 0 := fun s t u v ↦ by
      rw [ite_and, ite_and, ite_and]
    dsimp only [Xs, Yt, Zu, Wv] at hite_split
    simp_rw [hite_split, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [hsum_allOnes U₁ e₁ (splitBitstringEquiv_allOnes_iff U₁ S)]
    simp_rw [hsum_allOnes U₂ e₂ (splitBitstringEquiv_allOnes_iff U₂ S)]
    simp_rw [hsum_allOnes U₃ e₃ (splitBitstringEquiv_allOnes_iff U₃ S)]
    simp_rw [hsum_allOnes U₄ e₄ (splitBitstringEquiv_allOnes_iff U₄ S)]
    simp only [map_mul]
    rw [mul_assoc (MvPolynomial.C (1 - η))]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦
      Finset.sum_congr rfl fun u₂ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
    ring

private lemma subcubeFourPoly_case1_contradiction
    {k₁ k₂ l₁ l₂ m₁ m₂ n₁ n₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hl₁ : 1 ≤ l₁) (hm₁ : 1 ≤ m₁) (hn₁ : 1 ≤ n₁)
    (c : (Fin (k₁ + k₂) → Bool) → (Fin (l₁ + l₂) → Bool) → ℂ)
    (d : (Fin (m₁ + m₂) → Bool) → (Fin (n₁ + n₂) → Bool) → ℂ)
    (a : (Fin (k₁ + k₂) → Bool) → (Fin (m₁ + m₂) → Bool) → ℂ)
    (b : (Fin (l₁ + l₂) → Bool) → (Fin (n₁ + n₂) → Bool) → ℂ)
    {α : ℂ} (hα : α ≠ 0)
    (hc1 : ∃ s₂ t₂, c (Fin.append (fun _ ↦ true) s₂) (Fin.append (fun _ ↦ true) t₂) ≠ 0)
    (hd1 : ∃ u₂ v₂, d (Fin.append (fun _ ↦ true) u₂) (Fin.append (fun _ ↦ true) v₂) ≠ 0)
    (hcs : ∃ s₁ ≠ (fun _ ↦ true), ∃ s₂ t₁ t₂, c (Fin.append s₁ s₂) (Fin.append t₁ t₂) ≠ 0)
    (hct : ∃ s₁ s₂, ∃ t₁ ≠ (fun _ ↦ true), ∃ t₂, c (Fin.append s₁ s₂) (Fin.append t₁ t₂) ≠ 0)
    (hdu : ∃ u₁ ≠ (fun _ ↦ true), ∃ u₂ v₁ v₂, d (Fin.append u₁ u₂) (Fin.append v₁ v₂) ≠ 0)
    (hdv : ∃ u₁ u₂, ∃ v₁ ≠ (fun _ ↦ true), ∃ v₂, d (Fin.append u₁ u₂) (Fin.append v₁ v₂) ≠ 0)
    (hP_fac : subcubeFourPoly c d α =
      (∑ s, ∑ u, MvPolynomial.C (a s u) * MvPolynomial.X (Sum.inl s) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u)))) *
      (∑ t, ∑ v, MvPolynomial.C (b t v) * MvPolynomial.X (Sum.inr (Sum.inl t)) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v))))) :
    False := by
  classical
  obtain ⟨hP_indec, hP_irr⟩ := indecomposable_four_block_sub hk₁ hl₁ hm₁ hn₁
    c d α hc1 hd1 hcs hct hdu hdv hα
  let σ' := (Fin (k₁ + k₂) → Bool) ⊕ (Fin (l₁ + l₂) → Bool) ⊕
    (Fin (m₁ + m₂) → Bool) ⊕ (Fin (n₁ + n₂) → Bool)
  let FC : MvPolynomial σ' ℂ := ∑ s, ∑ u, MvPolynomial.C (a s u) *
    MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u)))
  let FD : MvPolynomial σ' ℂ := ∑ t, ∑ v, MvPolynomial.C (b t v) *
    MvPolynomial.X (Sum.inr (Sum.inl t)) * MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v)))
  let blk : σ' → Fin 4 := Sum.elim (fun _ ↦ 0)
    (Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 2) (fun _ ↦ 3)))
  have hFC_hom : FC.IsWeightedHomogeneous (fun v ↦ if blk v = 0 then 1 else 0) 1 := by
    refine isWeightedHomogeneous_sum_pair _ _ _ fun s u ↦ ?_
    have hw := ((MvPolynomial.isWeightedHomogeneous_C
      (fun v ↦ if blk v = 0 then 1 else 0) (a s u)).mul
      (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inl s))).mul
      (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inr (Sum.inr (Sum.inl u))))
    simpa [blk] using hw
  have hFD_hom : FD.IsWeightedHomogeneous (fun v ↦ if blk v = 1 then 1 else 0) 1 := by
    refine isWeightedHomogeneous_sum_pair _ _ _ fun t v ↦ ?_
    have hw := ((MvPolynomial.isWeightedHomogeneous_C
      (fun v' ↦ if blk v' = 1 then 1 else 0) (b t v)).mul
      (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inr (Sum.inl t)))).mul
      (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inr (Sum.inr (Sum.inr v))))
    simpa [blk] using hw
  have hdisj : Disjoint FC.vars FD.vars := by
    have hFC_sub : ∀ x ∈ FC.vars, ∃ s, x = Sum.inl s ∨
        ∃ u, x = Sum.inr (Sum.inr (Sum.inl u)) := by
      intro x hx
      obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx)
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hs)
      rcases Finset.mem_insert.mp (vars_C_mul_X_mul_X_le (a s u)
        (Sum.inl s : σ') (Sum.inr (Sum.inr (Sum.inl u))) hu) with rfl | hmem
      · exact ⟨s, Or.inl rfl⟩
      · exact ⟨s, Or.inr ⟨u, Finset.mem_singleton.mp hmem⟩⟩
    have hFD_sub : ∀ x ∈ FD.vars, ∃ t, x = Sum.inr (Sum.inl t) ∨
        ∃ v, x = Sum.inr (Sum.inr (Sum.inr v)) := by
      intro x hx
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx)
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ ht)
      rcases Finset.mem_insert.mp (vars_C_mul_X_mul_X_le (b t v)
        (Sum.inr (Sum.inl t) : σ') (Sum.inr (Sum.inr (Sum.inr v))) hv) with rfl | hmem
      · exact ⟨t, Or.inl rfl⟩
      · exact ⟨t, Or.inr ⟨v, Finset.mem_singleton.mp hmem⟩⟩
    rw [Finset.disjoint_left]
    intro x hxC hxD
    rcases hFC_sub x hxC with ⟨s, rfl | ⟨u, rfl⟩⟩ <;>
      rcases hFD_sub _ hxD with ⟨t, ht | ⟨v, hv⟩⟩
    · cases ht
    · cases hv
    · cases ht
    · cases hv
  exact hP_indec (isDecomposablePoly_of_block_factors blk (0 : Fin 4) 1
    (subcubeFourPoly c d α) FC FD hP_fac hP_irr.ne_zero hFC_hom hFD_hom hdisj)

private lemma subcubeFourPoly_case2_contradiction
    {k₁ k₂ l₁ l₂ m₁ m₂ n₁ n₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hl₁ : l₁ = 0) (hm₁ : 1 ≤ m₁) (hn₁ : 1 ≤ n₁)
    (c : (Fin (k₁ + k₂) → Bool) → (Fin (l₁ + l₂) → Bool) → ℂ)
    (d : (Fin (m₁ + m₂) → Bool) → (Fin (n₁ + n₂) → Bool) → ℂ)
    (a : (Fin (k₁ + k₂) → Bool) → (Fin (m₁ + m₂) → Bool) → ℂ)
    (b : (Fin (l₁ + l₂) → Bool) → (Fin (n₁ + n₂) → Bool) → ℂ)
    {α : ℂ} (hα : α ≠ 0)
    (hc1 : ∃ s₂ t₂, c (Fin.append (fun _ ↦ true) s₂) (Fin.append (fun _ ↦ true) t₂) ≠ 0)
    (hd1 : ∃ u₂ v₂, d (Fin.append (fun _ ↦ true) u₂) (Fin.append (fun _ ↦ true) v₂) ≠ 0)
    (hcs : ∃ s₁ ≠ (fun _ ↦ true), ∃ s₂ t₁ t₂, c (Fin.append s₁ s₂) (Fin.append t₁ t₂) ≠ 0)
    (hdu : ∃ u₁ ≠ (fun _ ↦ true), ∃ u₂ v₁ v₂, d (Fin.append u₁ u₂) (Fin.append v₁ v₂) ≠ 0)
    (hdv : ∃ u₁ u₂, ∃ v₁ ≠ (fun _ ↦ true), ∃ v₂, d (Fin.append u₁ u₂) (Fin.append v₁ v₂) ≠ 0)
    (hP_fac : subcubeFourPoly c d α =
      (∑ s, ∑ u, MvPolynomial.C (a s u) * MvPolynomial.X (Sum.inl s) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u)))) *
      (∑ t, ∑ v, MvPolynomial.C (b t v) * MvPolynomial.X (Sum.inr (Sum.inl t)) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v))))) :
    False := by
  classical
  have hsub_t₁ : Subsingleton (Fin l₁ → Bool) :=
    ⟨fun f g ↦ funext fun ⟨i, hi⟩ ↦ absurd (hl₁ ▸ hi) (Nat.not_lt_zero _)⟩
  obtain ⟨s₂_dot, t₂_dot, hc1_dot⟩ := hc1
  obtain ⟨s₁_0, hs₁_ne, s₂_a, t₁_a, t₂_a, hcs_nz⟩ := hcs
  have ht₁_a : t₁_a = (fun _ : Fin l₁ ↦ true) := @Subsingleton.elim _ hsub_t₁ _ _
  obtain ⟨lam₂, y₂, hc'1, hc's₀, _⟩ := exists_bilinear_three_ne_zero
    (fun (t₂ : Fin l₂ → Bool) (_ : Unit) ↦
      c (Fin.append (fun _ ↦ true) s₂_dot) (Fin.append (fun _ ↦ true) t₂))
    (fun (t₂ : Fin l₂ → Bool) (_ : Unit) ↦
      c (Fin.append s₁_0 s₂_a) (Fin.append (fun _ ↦ true) t₂))
    (fun (t₂ : Fin l₂ → Bool) (_ : Unit) ↦
      c (Fin.append (fun _ ↦ true) s₂_dot) (Fin.append (fun _ ↦ true) t₂))
    ⟨t₂_dot, (), hc1_dot⟩ ⟨t₂_a, (), ht₁_a ▸ hcs_nz⟩ ⟨t₂_dot, (), hc1_dot⟩
  let lam₂' : (Fin l₂ → Bool) → ℂ := fun t₂ ↦ lam₂ t₂ * y₂ ()
  have hc'1' : (∑ t₂, c (Fin.append (fun _ ↦ true) s₂_dot) (Fin.append (fun _ ↦ true) t₂) *
      lam₂' t₂) ≠ 0 := by simpa [lam₂', mul_assoc] using hc'1
  have hc's₀' : (∑ t₂, c (Fin.append s₁_0 s₂_a) (Fin.append (fun _ ↦ true) t₂) *
      lam₂' t₂) ≠ 0 := by simpa [lam₂', mul_assoc] using hc's₀
  let c' : (Fin (k₁ + k₂) → Bool) → ℂ := fun s ↦
    ∑ t₂, c s (Fin.append (fun _ ↦ true) t₂) * lam₂' t₂
  obtain ⟨hP'_indec, hP'_irr⟩ := indecomposable_three_block_sub hk₁ hm₁ hn₁
    c' d α ⟨s₂_dot, hc'1'⟩ hd1 ⟨s₁_0, hs₁_ne, s₂_a, hc's₀'⟩ hdu hdv hα
  let σ₃ := (Fin (k₁ + k₂) → Bool) ⊕ (Fin (m₁ + m₂) → Bool) ⊕ (Fin (n₁ + n₂) → Bool)
  let Φ : MvPolynomial _ ℂ →ₐ[ℂ] MvPolynomial σ₃ ℂ := MvPolynomial.aeval
    (Sum.elim (fun s : Fin (k₁ + k₂) → Bool ↦ MvPolynomial.X (Sum.inl s))
      (Sum.elim
        (fun t : Fin (l₁ + l₂) → Bool ↦ MvPolynomial.C (lam₂' (fun j ↦ t (Fin.natAdd l₁ j))))
        (Sum.elim (fun u : Fin (m₁ + m₂) → Bool ↦ MvPolynomial.X (Sum.inr (Sum.inl u)))
          (fun v : Fin (n₁ + n₂) → Bool ↦ MvPolynomial.X (Sum.inr (Sum.inr v))))))
  have hΦ_eq : Φ (subcubeFourPoly c d α) =
      (∑ s, MvPolynomial.C (c' s) * MvPolynomial.X (Sum.inl s)) *
        (∑ u, ∑ v, MvPolynomial.C (d u v) * MvPolynomial.X (Sum.inr (Sum.inl u)) *
          MvPolynomial.X (Sum.inr (Sum.inr v))) -
      MvPolynomial.C α *
        (∑ s₂, MvPolynomial.C (c' (Fin.append (fun _ ↦ true) s₂)) *
          MvPolynomial.X (Sum.inl (Fin.append (fun _ ↦ true) s₂))) *
        (∑ u₂, ∑ v₂,
          MvPolynomial.C (d (Fin.append (fun _ ↦ true) u₂) (Fin.append (fun _ ↦ true) v₂)) *
            MvPolynomial.X (Sum.inr (Sum.inl (Fin.append (fun _ ↦ true) u₂))) *
            MvPolynomial.X (Sum.inr (Sum.inr (Fin.append (fun _ ↦ true) v₂)))) := by
    dsimp only [Φ, subcubeFourPoly]
    simp only [map_sub, map_mul, map_sum, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      exact sum_collapse_zero_block hl₁ (c s) lam₂' (MvPolynomial.X (Sum.inl s))
    · congr 1
      congr 1
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      simp_rw [Fin.append_right,
        mul_right_comm _ (MvPolynomial.X (Sum.inl (Fin.append (fun _ ↦ true) s₂))),
        ← map_mul, ← Finset.sum_mul, ← map_sum]
      rfl
  let g : MvPolynomial σ₃ ℂ := ∑ s, ∑ u,
    MvPolynomial.C (a s u) * MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr (Sum.inl u))
  let h : MvPolynomial σ₃ ℂ := ∑ t, ∑ v,
    MvPolynomial.C (b t v * lam₂' (fun j ↦ t (Fin.natAdd l₁ j))) *
      MvPolynomial.X (Sum.inr (Sum.inr v))
  have hΦ_fac : Φ (subcubeFourPoly c d α) = g * h := by
    rw [hP_fac, map_mul]
    dsimp only [Φ, g, h]
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
  let blk₃ : σ₃ → Fin 3 := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2))
  have hg_hom : g.IsWeightedHomogeneous (fun v ↦ if blk₃ v = 0 then 1 else 0) 1 := by
    refine isWeightedHomogeneous_sum_pair _ _ _ fun s u ↦ ?_
    have hw := ((MvPolynomial.isWeightedHomogeneous_C
      (fun v ↦ if blk₃ v = 0 then 1 else 0) (a s u)).mul
      (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inl s))).mul
      (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inr (Sum.inl u)))
    simpa [blk₃] using hw
  have hh_hom : h.IsWeightedHomogeneous (fun v ↦ if blk₃ v = 2 then 1 else 0) 1 := by
    refine isWeightedHomogeneous_sum_pair _ _ _ fun t v ↦ ?_
    have hw := (MvPolynomial.isWeightedHomogeneous_C
      (fun v' ↦ if blk₃ v' = 2 then 1 else 0)
      (b t v * lam₂' (fun j ↦ t (Fin.natAdd l₁ j)))).mul
      (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inr (Sum.inr v)))
    simpa [blk₃] using hw
  have hdisj : Disjoint g.vars h.vars := by
    have h1 : ∀ x ∈ g.vars, ∃ s, x = Sum.inl s ∨ ∃ u, x = Sum.inr (Sum.inl u) := by
      intro x hx
      obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx)
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hs)
      rcases Finset.mem_insert.mp (vars_C_mul_X_mul_X_le (a s u)
        (Sum.inl s : σ₃) (Sum.inr (Sum.inl u)) hu) with rfl | hmem
      · exact ⟨s, Or.inl rfl⟩
      · exact ⟨s, Or.inr ⟨u, Finset.mem_singleton.mp hmem⟩⟩
    have h2 : ∀ x ∈ h.vars, ∃ v, x = Sum.inr (Sum.inr v) := by
      intro x hx
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx)
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ ht)
      exact ⟨v, Finset.mem_singleton.mp (vars_C_mul_X_le _ (Sum.inr (Sum.inr v) : σ₃) hv)⟩
    rw [Finset.disjoint_left]
    intro x hxg hxh
    obtain ⟨v, rfl⟩ := h2 x hxh
    rcases h1 _ hxg with ⟨s, hs | ⟨u, hu⟩⟩
    · cases hs
    · cases hu
  rw [← hΦ_eq] at hP'_indec hP'_irr
  exact hP'_indec (isDecomposablePoly_of_block_factors blk₃ (0 : Fin 3) 2
    (Φ (subcubeFourPoly c d α)) g h hΦ_fac hP'_irr.ne_zero hg_hom hh_hom hdisj)

private lemma subcubeFourPoly_case4_contradiction
    {k₁ k₂ l₁ l₂ m₁ m₂ n₁ n₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hl₁ : l₁ = 0) (hm₁ : m₁ = 0) (hn₁ : 1 ≤ n₁)
    (c : (Fin (k₁ + k₂) → Bool) → (Fin (l₁ + l₂) → Bool) → ℂ)
    (d : (Fin (m₁ + m₂) → Bool) → (Fin (n₁ + n₂) → Bool) → ℂ)
    (a : (Fin (k₁ + k₂) → Bool) → (Fin (m₁ + m₂) → Bool) → ℂ)
    (b : (Fin (l₁ + l₂) → Bool) → (Fin (n₁ + n₂) → Bool) → ℂ)
    {α : ℂ} (hα : α ≠ 0)
    (hc1 : ∃ s₂ t₂, c (Fin.append (fun _ ↦ true) s₂) (Fin.append (fun _ ↦ true) t₂) ≠ 0)
    (hd1 : ∃ u₂ v₂, d (Fin.append (fun _ ↦ true) u₂) (Fin.append (fun _ ↦ true) v₂) ≠ 0)
    (hcs : ∃ s₁ ≠ (fun _ ↦ true), ∃ s₂ t₁ t₂, c (Fin.append s₁ s₂) (Fin.append t₁ t₂) ≠ 0)
    (hdv : ∃ u₁ u₂, ∃ v₁ ≠ (fun _ ↦ true), ∃ v₂, d (Fin.append u₁ u₂) (Fin.append v₁ v₂) ≠ 0)
    (hP_fac : subcubeFourPoly c d α =
      (∑ s, ∑ u, MvPolynomial.C (a s u) * MvPolynomial.X (Sum.inl s) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u)))) *
      (∑ t, ∑ v, MvPolynomial.C (b t v) * MvPolynomial.X (Sum.inr (Sum.inl t)) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v))))) :
    False := by
  classical
  have hsub_t₁ : Subsingleton (Fin l₁ → Bool) :=
    ⟨fun f g ↦ funext fun ⟨i, hi⟩ ↦ absurd (hl₁ ▸ hi) (Nat.not_lt_zero _)⟩
  have hsub_u₁ : Subsingleton (Fin m₁ → Bool) :=
    ⟨fun f g ↦ funext fun ⟨i, hi⟩ ↦ absurd (hm₁ ▸ hi) (Nat.not_lt_zero _)⟩
  obtain ⟨s₂_dot, t₂_dot, hc1_dot⟩ := hc1
  obtain ⟨u₂_dot, v₂_dot, hd1_dot⟩ := hd1
  obtain ⟨s₁_0, hs₁_ne, s₂_a, t₁_a, t₂_a, hcs_nz⟩ := hcs
  obtain ⟨u₁_b, u₂_b, v₁_0, hv₁_ne, v₂_b, hdv_nz⟩ := hdv
  have ht₁_a : t₁_a = (fun _ : Fin l₁ ↦ true) := @Subsingleton.elim _ hsub_t₁ _ _
  have hu₁_b : u₁_b = (fun _ : Fin m₁ ↦ true) := @Subsingleton.elim _ hsub_u₁ _ _
  obtain ⟨lam₂, y₂, hc'1, hc's₀, _⟩ := exists_bilinear_three_ne_zero
    (fun (t₂ : Fin l₂ → Bool) (_ : Unit) ↦
      c (Fin.append (fun _ ↦ true) s₂_dot) (Fin.append (fun _ ↦ true) t₂))
    (fun (t₂ : Fin l₂ → Bool) (_ : Unit) ↦
      c (Fin.append s₁_0 s₂_a) (Fin.append (fun _ ↦ true) t₂))
    (fun (t₂ : Fin l₂ → Bool) (_ : Unit) ↦
      c (Fin.append (fun _ ↦ true) s₂_dot) (Fin.append (fun _ ↦ true) t₂))
    ⟨t₂_dot, (), hc1_dot⟩ ⟨t₂_a, (), ht₁_a ▸ hcs_nz⟩ ⟨t₂_dot, (), hc1_dot⟩
  obtain ⟨lam₃, y₃, hd'1, _, hd'v₀⟩ := exists_bilinear_three_ne_zero
    (fun (u₂ : Fin m₂ → Bool) (_ : Unit) ↦
      d (Fin.append (fun _ ↦ true) u₂) (Fin.append (fun _ ↦ true) v₂_dot))
    (fun (u₂ : Fin m₂ → Bool) (_ : Unit) ↦
      d (Fin.append (fun _ ↦ true) u₂) (Fin.append (fun _ ↦ true) v₂_dot))
    (fun (u₂ : Fin m₂ → Bool) (_ : Unit) ↦
      d (Fin.append (fun _ ↦ true) u₂) (Fin.append v₁_0 v₂_b))
    ⟨u₂_dot, (), hd1_dot⟩ ⟨u₂_dot, (), hd1_dot⟩ ⟨u₂_b, (), hu₁_b ▸ hdv_nz⟩
  let lam₂' : (Fin l₂ → Bool) → ℂ := fun t₂ ↦ lam₂ t₂ * y₂ ()
  let lam₃' : (Fin m₂ → Bool) → ℂ := fun u₂ ↦ lam₃ u₂ * y₃ ()
  have hc'1' : (∑ t₂, c (Fin.append (fun _ ↦ true) s₂_dot) (Fin.append (fun _ ↦ true) t₂) *
      lam₂' t₂) ≠ 0 := by simpa [lam₂', mul_assoc] using hc'1
  have hc's₀' : (∑ t₂, c (Fin.append s₁_0 s₂_a) (Fin.append (fun _ ↦ true) t₂) *
      lam₂' t₂) ≠ 0 := by simpa [lam₂', mul_assoc] using hc's₀
  have hd'1' : (∑ u₂, d (Fin.append (fun _ ↦ true) u₂) (Fin.append (fun _ ↦ true) v₂_dot) *
      lam₃' u₂) ≠ 0 := by simpa [lam₃', mul_assoc] using hd'1
  have hd'v₀' : (∑ u₂, d (Fin.append (fun _ ↦ true) u₂) (Fin.append v₁_0 v₂_b) *
      lam₃' u₂) ≠ 0 := by simpa [lam₃', mul_assoc] using hd'v₀
  let c' : (Fin (k₁ + k₂) → Bool) → ℂ := fun s ↦
    ∑ t₂, c s (Fin.append (fun _ ↦ true) t₂) * lam₂' t₂
  let d' : (Fin (n₁ + n₂) → Bool) → ℂ := fun v ↦
    ∑ u₂, d (Fin.append (fun _ ↦ true) u₂) v * lam₃' u₂
  obtain ⟨hP'_indec, hP'_irr⟩ := indecomposable_two_block_sub hk₁ hn₁
    c' d' α ⟨s₂_dot, hc'1'⟩ ⟨v₂_dot, hd'1'⟩
    ⟨s₁_0, hs₁_ne, s₂_a, hc's₀'⟩ ⟨v₁_0, hv₁_ne, v₂_b, hd'v₀'⟩ hα
  let σ₂ := (Fin (k₁ + k₂) → Bool) ⊕ (Fin (n₁ + n₂) → Bool)
  let Φ : MvPolynomial _ ℂ →ₐ[ℂ] MvPolynomial σ₂ ℂ := MvPolynomial.aeval
    (Sum.elim (fun s : Fin (k₁ + k₂) → Bool ↦ MvPolynomial.X (Sum.inl s))
      (Sum.elim
        (fun t : Fin (l₁ + l₂) → Bool ↦ MvPolynomial.C (lam₂' (fun j ↦ t (Fin.natAdd l₁ j))))
        (Sum.elim
          (fun u : Fin (m₁ + m₂) → Bool ↦ MvPolynomial.C (lam₃' (fun j ↦ u (Fin.natAdd m₁ j))))
          (fun v : Fin (n₁ + n₂) → Bool ↦ MvPolynomial.X (Sum.inr v)))))
  have hΦ_eq : Φ (subcubeFourPoly c d α) =
      (∑ s, MvPolynomial.C (c' s) * MvPolynomial.X (Sum.inl s)) *
        (∑ v, MvPolynomial.C (d' v) * MvPolynomial.X (Sum.inr v)) -
      MvPolynomial.C α *
        (∑ s₂, MvPolynomial.C (c' (Fin.append (fun _ ↦ true) s₂)) *
          MvPolynomial.X (Sum.inl (Fin.append (fun _ ↦ true) s₂))) *
        (∑ v₂, MvPolynomial.C (d' (Fin.append (fun _ ↦ true) v₂)) *
          MvPolynomial.X (Sum.inr (Fin.append (fun _ ↦ true) v₂))) := by
    dsimp only [Φ, subcubeFourPoly]
    simp only [map_sub, map_mul, map_sum, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        exact sum_collapse_zero_block hl₁ (c s) lam₂' (MvPolynomial.X (Sum.inl s))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp_rw [mul_right_comm (MvPolynomial.C (d _ v))]
        exact sum_collapse_zero_block hm₁ (fun u ↦ d u v) lam₃' (MvPolynomial.X (Sum.inr v))
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
        simp_rw [Fin.append_right,
          mul_right_comm _ (MvPolynomial.X (Sum.inl (Fin.append (fun _ ↦ true) s₂))),
          ← map_mul, ← Finset.sum_mul, ← map_sum]
        rfl
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
        simp_rw [Fin.append_right, ← map_mul, ← Finset.sum_mul, ← map_sum]
        rfl
  let g : MvPolynomial σ₂ ℂ := ∑ s, ∑ u,
    MvPolynomial.C (a s u * lam₃' (fun j ↦ u (Fin.natAdd m₁ j))) * MvPolynomial.X (Sum.inl s)
  let h : MvPolynomial σ₂ ℂ := ∑ t, ∑ v,
    MvPolynomial.C (b t v * lam₂' (fun j ↦ t (Fin.natAdd l₁ j))) * MvPolynomial.X (Sum.inr v)
  have hΦ_fac : Φ (subcubeFourPoly c d α) = g * h := by
    rw [hP_fac, map_mul]
    dsimp only [Φ, g, h]
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
    refine congrArg₂ (· * ·)
      (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring)
      (Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring)
  let blk₂ : σ₂ → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hg_hom : g.IsWeightedHomogeneous (fun v ↦ if blk₂ v = 0 then 1 else 0) 1 := by
    refine isWeightedHomogeneous_sum_pair _ _ _ fun s u ↦ ?_
    have hw := (MvPolynomial.isWeightedHomogeneous_C
      (fun v ↦ if blk₂ v = 0 then 1 else 0)
      (a s u * lam₃' (fun j ↦ u (Fin.natAdd m₁ j)))).mul
      (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inl s))
    simpa [blk₂] using hw
  have hh_hom : h.IsWeightedHomogeneous (fun v ↦ if blk₂ v = 1 then 1 else 0) 1 := by
    refine isWeightedHomogeneous_sum_pair _ _ _ fun t v ↦ ?_
    have hw := (MvPolynomial.isWeightedHomogeneous_C
      (fun v' ↦ if blk₂ v' = 1 then 1 else 0)
      (b t v * lam₂' (fun j ↦ t (Fin.natAdd l₁ j)))).mul
      (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inr v))
    simpa [blk₂] using hw
  have hdisj : Disjoint g.vars h.vars := by
    have h1 : ∀ x ∈ g.vars, ∃ s, x = Sum.inl s := by
      intro x hx
      obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx)
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hs)
      exact ⟨s, Finset.mem_singleton.mp (vars_C_mul_X_le _ (Sum.inl s : σ₂) hu)⟩
    have h2 : ∀ x ∈ h.vars, ∃ v, x = Sum.inr v := by
      intro x hx
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx)
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ ht)
      exact ⟨v, Finset.mem_singleton.mp (vars_C_mul_X_le _ (Sum.inr v : σ₂) hv)⟩
    rw [Finset.disjoint_left]
    intro x hxg hxh
    obtain ⟨s, rfl⟩ := h1 x hxg
    obtain ⟨v, hv⟩ := h2 _ hxh
    simp at hv
  rw [← hΦ_eq] at hP'_indec hP'_irr
  exact hP'_indec (isDecomposablePoly_of_block_factors blk₂ (0 : Fin 2) 1
    (Φ (subcubeFourPoly c d α)) g h hΦ_fac hP'_irr.ne_zero hg_hom hh_hom hdisj)

private lemma cPhaseGate_not_separatesAt_of_nonempty {r : ℕ} {η : ℂ} (hη1 : η ≠ 1)
    (S A B C D : Finset (Fin r))
    (hAB : Disjoint A B) (hcovAB : A ∪ B = Finset.univ)
    (hCD : Disjoint C D) (hcovCD : C ∪ D = Finset.univ)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B)
    (φC : SubQubitSpace C) (φD : SubQubitSpace D)
    (heq : cPhaseGate η S (ketTensorUniv hAB hcovAB ψA ψB) = ketTensorUniv hCD hcovCD φC φD)
    (hnotSimp : ¬ CPhaseSimplifiesOn η S (ketTensorUniv hAB hcovAB ψA ψB))
    (hk₁ : (A ∩ C ∩ S).Nonempty) (hn₁ : (B ∩ D ∩ S).Nonempty)
    (h23 : (A ∩ D ∩ S).Nonempty → (B ∩ C ∩ S).Nonempty) :
    False := by
  classical
  let ψ := ketTensorUniv hAB hcovAB ψA ψB
  let U₁ := A ∩ C; let U₂ := A ∩ D; let U₃ := B ∩ C; let U₄ := B ∩ D
  have h12 : Disjoint U₁ U₂ := hCD.mono Finset.inter_subset_right Finset.inter_subset_right
  have h13 : Disjoint U₁ U₃ := hAB.mono Finset.inter_subset_left Finset.inter_subset_left
  have h14 : Disjoint U₁ U₄ := hAB.mono Finset.inter_subset_left Finset.inter_subset_left
  have h23d : Disjoint U₂ U₃ := hAB.mono Finset.inter_subset_left Finset.inter_subset_left
  have h24 : Disjoint U₂ U₄ := hAB.mono Finset.inter_subset_left Finset.inter_subset_left
  have h34 : Disjoint U₃ U₄ := hCD.mono Finset.inter_subset_right Finset.inter_subset_right
  have hunA : U₁ ∪ U₂ = A := by rw [← Finset.inter_union_distrib_left, hcovCD, Finset.inter_univ]
  have hunB : U₃ ∪ U₄ = B := by rw [← Finset.inter_union_distrib_left, hcovCD, Finset.inter_univ]
  have hunC : U₁ ∪ U₃ = C := by rw [← Finset.union_inter_distrib_right, hcovAB, Finset.univ_inter]
  have hunD : U₂ ∪ U₄ = D := by rw [← Finset.union_inter_distrib_right, hcovAB, Finset.univ_inter]
  have hcov4 : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ := by rw [hunA, Finset.union_assoc, hunB, hcovAB]
  let e₁ := splitBitstringEquiv U₁ S; let e₂ := splitBitstringEquiv U₂ S
  let e₃ := splitBitstringEquiv U₃ S; let e₄ := splitBitstringEquiv U₄ S
  let eVar := Equiv.sumCongr e₁ (Equiv.sumCongr e₂ (Equiv.sumCongr e₃ e₄))
  let c : (Fin ((U₁ ∩ S).card + (U₁ \ S).card) → Bool) →
      (Fin ((U₂ ∩ S).card + (U₂ \ S).card) → Bool) → ℂ :=
    fun s t ↦ ψA.ofLp (unionBitstringEquiv h12 hunA (e₁ s, e₂ t))
  let d : (Fin ((U₃ ∩ S).card + (U₃ \ S).card) → Bool) →
      (Fin ((U₄ ∩ S).card + (U₄ \ S).card) → Bool) → ℂ :=
    fun u v ↦ ψB.ofLp (unionBitstringEquiv h34 hunB (e₃ u, e₄ v))
  let a : (Fin ((U₁ ∩ S).card + (U₁ \ S).card) → Bool) →
      (Fin ((U₃ ∩ S).card + (U₃ \ S).card) → Bool) → ℂ :=
    fun s u ↦ φC.ofLp (unionBitstringEquiv h13 hunC (e₁ s, e₃ u))
  let b : (Fin ((U₂ ∩ S).card + (U₂ \ S).card) → Bool) →
      (Fin ((U₄ ∩ S).card + (U₄ \ S).card) → Bool) → ℂ :=
    fun t v ↦ φD.ofLp (unionBitstringEquiv h24 hunD (e₂ t, e₄ v))
  have he1 : ∀ s, eVar.symm (Sum.inl (e₁ s)) = Sum.inl s := fun s ↦ by simp [eVar]
  have he2 : ∀ t, eVar.symm (Sum.inr (Sum.inl (e₂ t))) = Sum.inr (Sum.inl t) :=
    fun t ↦ by simp [eVar]
  have he3 : ∀ u, eVar.symm (Sum.inr (Sum.inr (Sum.inl (e₃ u)))) =
      Sum.inr (Sum.inr (Sum.inl u)) := fun u ↦ by simp [eVar]
  have he4 : ∀ v, eVar.symm (Sum.inr (Sum.inr (Sum.inr (e₄ v)))) =
      Sum.inr (Sum.inr (Sum.inr v)) := fun v ↦ by simp [eVar]
  have hFC_form :
      MvPolynomial.rename eVar.symm
        (MvPolynomial.rename embedVar₁₃ (subPolyState₂ h13 hunC φC)) =
      ∑ s, ∑ u, MvPolynomial.C (a s u) * MvPolynomial.X (Sum.inl s) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u))) := by
    have he13_l : ∀ s : U₁ → Bool,
        @embedVar₁₃ (U₁ → Bool) (U₂ → Bool) (U₃ → Bool) (U₄ → Bool) (Sum.inl s) =
          Sum.inl s := fun _ ↦ rfl
    have he13_r : ∀ u : U₃ → Bool,
        @embedVar₁₃ (U₁ → Bool) (U₂ → Bool) (U₃ → Bool) (U₄ → Bool) (Sum.inr u) =
          Sum.inr (Sum.inr (Sum.inl u)) := fun _ ↦ rfl
    rw [subPolyState₂_apply, map_sum, ← e₁.sum_comp]
    simp_rw [map_sum, ← e₃.sum_comp]
    simp only [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, he13_l, he13_r, he1, he3]
    rfl
  have hFD_form :
      MvPolynomial.rename eVar.symm
        (MvPolynomial.rename embedVar₂₄ (subPolyState₂ h24 hunD φD)) =
      ∑ t, ∑ v, MvPolynomial.C (b t v) * MvPolynomial.X (Sum.inr (Sum.inl t)) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v))) := by
    have he24_l : ∀ t : U₂ → Bool,
        @embedVar₂₄ (U₁ → Bool) (U₂ → Bool) (U₃ → Bool) (U₄ → Bool) (Sum.inl t) =
          Sum.inr (Sum.inl t) := fun _ ↦ rfl
    have he24_r : ∀ v : U₄ → Bool,
        @embedVar₂₄ (U₁ → Bool) (U₂ → Bool) (U₃ → Bool) (U₄ → Bool) (Sum.inr v) =
          Sum.inr (Sum.inr (Sum.inr v)) := fun _ ↦ rfl
    rw [subPolyState₂_apply, map_sum, ← e₂.sum_comp]
    simp_rw [map_sum, ← e₄.sum_comp]
    simp only [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, he24_l, he24_r, he2, he4]
    rfl
  have hP_sub := rename_polyState₄_cPhaseGate_eq η S A B C D hAB hcovAB hCD hcovCD ψA ψB
  have hP_CD : polyState₄ h12 h13 h14 h23d h24 h34 hcov4 (cPhaseGate η S ψ) =
      MvPolynomial.rename embedVar₁₃ (subPolyState₂ h13 hunC φC) *
        MvPolynomial.rename embedVar₂₄ (subPolyState₂ h24 hunD φD) := by
    rw [heq, polyState₄_ketTensorUniv_CD h12 h13 h14 h23d h24 h34 hcov4 hCD hcovCD hunC hunD]
  have hP_fac : subcubeFourPoly c d (1 - η) =
      (∑ s, ∑ u, MvPolynomial.C (a s u) * MvPolynomial.X (Sum.inl s) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u)))) *
      (∑ t, ∑ v, MvPolynomial.C (b t v) * MvPolynomial.X (Sum.inr (Sum.inl t)) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v)))) := by
    rw [← hFC_form, ← hFD_form, ← map_mul, ← hP_CD]
    exact hP_sub.symm
  have hnotDis : ¬ CPhaseDisappearsOn η S ψ := fun h ↦ hnotSimp (Or.inl h)
  have hψ_split : ∀ y : Fin r → Bool,
      ψ.ofLp y = c (e₁.symm (fun i : U₁ ↦ y i.1)) (e₂.symm (fun i : U₂ ↦ y i.1)) *
        d (e₃.symm (fun i : U₃ ↦ y i.1)) (e₄.symm (fun i : U₄ ↦ y i.1)) := fun y ↦ by
    conv_lhs => rw [fourPartEquiv_split_eq h12 h13 h14 h23d h24 h34 hcov4 S y]
    exact ketTensorUniv_fourPartEquiv h12 h13 h14 h23d h24 h34 hcov4
      hAB hcovAB hunA hunB ψA ψB _ _ _ _
  have hex_allOnes : ∃ s₂ t₂ u₂ v₂,
      c (Fin.append (fun _ ↦ true) s₂) (Fin.append (fun _ ↦ true) t₂) ≠ 0 ∧
      d (Fin.append (fun _ ↦ true) u₂) (Fin.append (fun _ ↦ true) v₂) ≠ 0 := by
    by_contra! hall
    apply hnotDis
    rw [cPhaseDisappearsOn_iff_forall_allOnes hη1]
    intro x hxS
    obtain ⟨⟨s₁, s₂⟩, hs⟩ := (splitFinAddEquiv (U₁ ∩ S).card (U₁ \ S).card).surjective
      (e₁.symm (fun i : U₁ ↦ x i.1))
    obtain ⟨⟨t₁, t₂⟩, ht⟩ := (splitFinAddEquiv (U₂ ∩ S).card (U₂ \ S).card).surjective
      (e₂.symm (fun i : U₂ ↦ x i.1))
    obtain ⟨⟨u₁, u₂⟩, hu⟩ := (splitFinAddEquiv (U₃ ∩ S).card (U₃ \ S).card).surjective
      (e₃.symm (fun i : U₃ ↦ x i.1))
    obtain ⟨⟨v₁, v₂⟩, hv⟩ := (splitFinAddEquiv (U₄ ∩ S).card (U₄ \ S).card).surjective
      (e₄.symm (fun i : U₄ ↦ x i.1))
    have hs_eq : (fun i : U₁ ↦ x i.1) = e₁ (Fin.append s₁ s₂) := e₁.symm_apply_eq.mp hs.symm
    have ht_eq : (fun i : U₂ ↦ x i.1) = e₂ (Fin.append t₁ t₂) := e₂.symm_apply_eq.mp ht.symm
    have hu_eq : (fun i : U₃ ↦ x i.1) = e₃ (Fin.append u₁ u₂) := e₃.symm_apply_eq.mp hu.symm
    have hv_eq : (fun i : U₄ ↦ x i.1) = e₄ (Fin.append v₁ v₂) := e₄.symm_apply_eq.mp hv.symm
    have hs₁ : s₁ = (fun _ ↦ true) := (splitBitstringEquiv_allOnes_iff U₁ S s₁ s₂).mp
      fun i hi ↦ by rw [← congrFun hs_eq i]; exact hxS i.1 hi
    have ht₁ : t₁ = (fun _ ↦ true) := (splitBitstringEquiv_allOnes_iff U₂ S t₁ t₂).mp
      fun i hi ↦ by rw [← congrFun ht_eq i]; exact hxS i.1 hi
    have hu₁ : u₁ = (fun _ ↦ true) := (splitBitstringEquiv_allOnes_iff U₃ S u₁ u₂).mp
      fun i hi ↦ by rw [← congrFun hu_eq i]; exact hxS i.1 hi
    have hv₁ : v₁ = (fun _ ↦ true) := (splitBitstringEquiv_allOnes_iff U₄ S v₁ v₂).mp
      fun i hi ↦ by rw [← congrFun hv_eq i]; exact hxS i.1 hi
    rw [hψ_split x, ← show Fin.append s₁ s₂ = _ from hs, ← show Fin.append t₁ t₂ = _ from ht,
      ← show Fin.append u₁ u₂ = _ from hu, ← show Fin.append v₁ v₂ = _ from hv,
      hs₁, ht₁, hu₁, hv₁]
    by_cases hc0 : c (Fin.append (fun _ ↦ true) s₂) (Fin.append (fun _ ↦ true) t₂) = 0
    · rw [hc0, zero_mul]
    · rw [hall s₂ t₂ u₂ v₂ hc0, mul_zero]
  obtain ⟨s₂_dot, t₂_dot, u₂_dot, v₂_dot, hc1_dot, hd1_dot⟩ := hex_allOnes
  have hex_false : ∀ p ∈ S, ∃ y : Fin r → Bool, y p = false ∧ ψ.ofLp y ≠ 0 := by
    intro p hpS
    have hne : cPhaseGate η S ψ ≠ cPhaseGate η (S.erase p) ψ :=
      fun heq' ↦ hnotSimp (Or.inr ⟨S.erase p, Finset.erase_ssubset hpS, heq', hnotDis⟩)
    have hnotall := mt (cPhaseGate_eq_cPhaseGate_iff_forall hη1 (Finset.erase_subset p S) ψ).mpr hne
    push Not at hnotall
    rcases hnotall with ⟨y, hyerase, ⟨q, hqS, hqf⟩, hy0⟩
    have hqp : q = p := by
      by_contra hne'
      have := hyerase q (Finset.mem_erase.mpr ⟨hne', hqS⟩)
      simp_all
    exact ⟨y, hqp ▸ hqf, hy0⟩
  have hex_split : ∀ (U : Finset (Fin r)), (U ∩ S).Nonempty →
      ∃ (y : Fin r → Bool) (a₁ : Fin (U ∩ S).card → Bool) (a₂ : Fin (U \ S).card → Bool),
        a₁ ≠ (fun _ ↦ true) ∧
        (splitBitstringEquiv U S).symm (fun i : U ↦ y i.1) = Fin.append a₁ a₂ ∧ ψ.ofLp y ≠ 0 := by
    intro U hUS
    obtain ⟨p, hp⟩ := hUS
    obtain ⟨y, hyp, hy0⟩ := hex_false p (Finset.mem_inter.mp hp).2
    obtain ⟨⟨a₁, a₂⟩, ha⟩ := (splitFinAddEquiv (U ∩ S).card (U \ S).card).surjective
      ((splitBitstringEquiv U S).symm (fun i : U ↦ y i.1))
    have ha_eq : Fin.append a₁ a₂ = (splitBitstringEquiv U S).symm (fun i : U ↦ y i.1) := ha
    have ha₁ : a₁ ≠ (fun _ ↦ true) := by
      intro htrue
      have heval : splitBitstringEquiv U S
          ((splitBitstringEquiv U S).symm (fun i : U ↦ y i.1))
          ⟨p, (Finset.mem_inter.mp hp).1⟩ = y p := by simp
      rw [← ha_eq, htrue, splitBitstringEquiv_apply_mem U S (fun _ ↦ true) a₂
        ⟨p, (Finset.mem_inter.mp hp).1⟩ (Finset.mem_inter.mp hp).2, hyp] at heval
      simp at heval
    exact ⟨y, a₁, a₂, ha₁, ha_eq.symm, hy0⟩
  have hex_U₁ : ∃ s₁ ≠ (fun _ ↦ true), ∃ s₂ t₁ t₂,
      c (Fin.append s₁ s₂) (Fin.append t₁ t₂) ≠ 0 := by
    obtain ⟨y, s₁, s₂, hs₁, hsy, hy0⟩ := hex_split U₁ hk₁
    obtain ⟨⟨t₁, t₂⟩, ht⟩ := (splitFinAddEquiv (U₂ ∩ S).card (U₂ \ S).card).surjective
      (e₂.symm (fun i : U₂ ↦ y i.1))
    rw [hψ_split y, hsy, ← show Fin.append t₁ t₂ = _ from ht] at hy0
    exact ⟨s₁, hs₁, s₂, t₁, t₂, left_ne_zero_of_mul hy0⟩
  have hex_U₄ : ∃ u₁ u₂, ∃ v₁ ≠ (fun _ ↦ true), ∃ v₂,
      d (Fin.append u₁ u₂) (Fin.append v₁ v₂) ≠ 0 := by
    obtain ⟨y, v₁, v₂, hv₁, hvy, hy0⟩ := hex_split U₄ hn₁
    obtain ⟨⟨u₁, u₂⟩, hu⟩ := (splitFinAddEquiv (U₃ ∩ S).card (U₃ \ S).card).surjective
      (e₃.symm (fun i : U₃ ↦ y i.1))
    rw [hψ_split y, ← show Fin.append u₁ u₂ = _ from hu, hvy] at hy0
    exact ⟨u₁, u₂, v₁, hv₁, v₂, right_ne_zero_of_mul hy0⟩
  have hk₁_pos : 1 ≤ (U₁ ∩ S).card := Finset.card_pos.mpr hk₁
  have hn₁_pos : 1 ≤ (U₄ ∩ S).card := Finset.card_pos.mpr hn₁
  have hα : (1 - η : ℂ) ≠ 0 := sub_ne_zero.mpr hη1.symm
  by_cases hl₁ : (U₂ ∩ S).Nonempty
  · have hm₁ : (U₃ ∩ S).Nonempty := h23 hl₁
    have hex_U₂ : ∃ s₁ s₂, ∃ t₁ ≠ (fun _ ↦ true), ∃ t₂,
        c (Fin.append s₁ s₂) (Fin.append t₁ t₂) ≠ 0 := by
      obtain ⟨y, t₁, t₂, ht₁, hty, hy0⟩ := hex_split U₂ hl₁
      obtain ⟨⟨s₁, s₂⟩, hs⟩ := (splitFinAddEquiv (U₁ ∩ S).card (U₁ \ S).card).surjective
        (e₁.symm (fun i : U₁ ↦ y i.1))
      rw [hψ_split y, ← show Fin.append s₁ s₂ = _ from hs, hty] at hy0
      exact ⟨s₁, s₂, t₁, ht₁, t₂, left_ne_zero_of_mul hy0⟩
    have hex_U₃ : ∃ u₁ ≠ (fun _ ↦ true), ∃ u₂ v₁ v₂,
        d (Fin.append u₁ u₂) (Fin.append v₁ v₂) ≠ 0 := by
      obtain ⟨y, u₁, u₂, hu₁, huy, hy0⟩ := hex_split U₃ hm₁
      obtain ⟨⟨v₁, v₂⟩, hv⟩ := (splitFinAddEquiv (U₄ ∩ S).card (U₄ \ S).card).surjective
        (e₄.symm (fun i : U₄ ↦ y i.1))
      rw [hψ_split y, huy, ← show Fin.append v₁ v₂ = _ from hv] at hy0
      exact ⟨u₁, hu₁, u₂, v₁, v₂, right_ne_zero_of_mul hy0⟩
    exact subcubeFourPoly_case1_contradiction hk₁_pos (Finset.card_pos.mpr hl₁)
      (Finset.card_pos.mpr hm₁) hn₁_pos c d a b hα
      ⟨s₂_dot, t₂_dot, hc1_dot⟩ ⟨u₂_dot, v₂_dot, hd1_dot⟩ hex_U₁ hex_U₂ hex_U₃ hex_U₄ hP_fac
  · have hl₁_zero : (U₂ ∩ S).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hl₁)
    by_cases hm₁ : (U₃ ∩ S).Nonempty
    · have hex_U₃ : ∃ u₁ ≠ (fun _ ↦ true), ∃ u₂ v₁ v₂,
          d (Fin.append u₁ u₂) (Fin.append v₁ v₂) ≠ 0 := by
        obtain ⟨y, u₁, u₂, hu₁, huy, hy0⟩ := hex_split U₃ hm₁
        obtain ⟨⟨v₁, v₂⟩, hv⟩ := (splitFinAddEquiv (U₄ ∩ S).card (U₄ \ S).card).surjective
          (e₄.symm (fun i : U₄ ↦ y i.1))
        rw [hψ_split y, huy, ← show Fin.append v₁ v₂ = _ from hv] at hy0
        exact ⟨u₁, hu₁, u₂, v₁, v₂, right_ne_zero_of_mul hy0⟩
      exact subcubeFourPoly_case2_contradiction hk₁_pos hl₁_zero (Finset.card_pos.mpr hm₁) hn₁_pos
        c d a b hα ⟨s₂_dot, t₂_dot, hc1_dot⟩ ⟨u₂_dot, v₂_dot, hd1_dot⟩
        hex_U₁ hex_U₃ hex_U₄ hP_fac
    · have hm₁_zero : (U₃ ∩ S).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hm₁)
      exact subcubeFourPoly_case4_contradiction hk₁_pos hl₁_zero hm₁_zero hn₁_pos
        c d a b hα ⟨s₂_dot, t₂_dot, hc1_dot⟩ ⟨u₂_dot, v₂_dot, hd1_dot⟩
        hex_U₁ hex_U₄ hP_fac

end SubcubeReduction

/-! ### Section 2: Entanglement Lemma, Remark 4.5, and Gate Simplification Under Bipartitions -/

section EntanglementResults

private lemma inter_nonempty_of_union_nonempty_right {r : ℕ} {X Y Z S : Finset (Fin r)}
    (hun : Y ∪ Z = Finset.univ) (hXS : (X ∩ S).Nonempty) (hnXY : ¬ (X ∩ Y ∩ S).Nonempty) :
    (X ∩ Z ∩ S).Nonempty := by
  obtain ⟨x, hx⟩ := hXS
  have hxX : x ∈ X := (Finset.mem_inter.mp hx).1
  have hxS : x ∈ S := (Finset.mem_inter.mp hx).2
  rcases Finset.mem_union.mp (hun ▸ Finset.mem_univ x) with hxY | hxZ
  · exact absurd ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hxX, hxY⟩, hxS⟩⟩ hnXY
  · exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hxX, hxZ⟩, hxS⟩⟩

private lemma inter_nonempty_of_union_nonempty_left {r : ℕ} {X Y Z S : Finset (Fin r)}
    (hun : X ∪ Y = Finset.univ) (hZS : (Z ∩ S).Nonempty) (hnXZ : ¬ (X ∩ Z ∩ S).Nonempty) :
    (Y ∩ Z ∩ S).Nonempty := by
  obtain ⟨x, hx⟩ := hZS
  have hxZ : x ∈ Z := (Finset.mem_inter.mp hx).1
  have hxS : x ∈ S := (Finset.mem_inter.mp hx).2
  rcases Finset.mem_union.mp (hun ▸ Finset.mem_univ x) with hxX | hxY
  · exact absurd ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hxX, hxZ⟩, hxS⟩⟩ hnXZ
  · exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hxY, hxZ⟩, hxS⟩⟩

/-- **Controlled-Phase Entanglement Lemma**: for any qubit subset
$S \subseteq \mathrm{Fin}\,r$, phase parameter $\eta \in \mathbb{C}$ with $\eta \ne 1$
(in particular, any unit-modulus phase parameter $|\eta| = 1$, $\eta \ne 1$), and $r$-qubit
state $\psi$, at least one of the following holds:
(1) $\psi$ is $S$-entangled;
(2) `cPhaseGate η S ψ` is $S$-entangled; or
(3) `cPhaseGate η S` simplifies on $\psi$. -/
theorem cPhaseGate_entanglement {r : ℕ} {η : ℂ} (hη1 : η ≠ 1)
    (S : Finset (Fin r)) (ψ : QuantumInformation.QubitSpace r) :
    IsSEntangled S ψ ∨ IsSEntangled S (cPhaseGate η S ψ) ∨ CPhaseSimplifiesOn η S ψ := by
  by_cases hψ : IsSEntangled S ψ
  · exact Or.inl hψ
  by_cases hφ : IsSEntangled S (cPhaseGate η S ψ)
  · exact Or.inr (Or.inl hφ)
  by_cases hsimp : CPhaseSimplifiesOn η S ψ
  · exact Or.inr (Or.inr hsimp)
  exfalso
  rw [isSEntangled_def, not_not] at hψ hφ
  rcases hψ with ⟨A, B, ⟨_, _, hAB, hcovAB, ψA, ψB, hψeq⟩, hAS, hBS⟩
  rcases hφ with ⟨C, D, ⟨_, _, hCD, hcovCD, φC, φD, hφeq⟩, hCS, hDS⟩
  have heq : cPhaseGate η S (ketTensorUniv hAB hcovAB ψA ψB) = ketTensorUniv hCD hcovCD φC φD := by
    rw [← hψeq, hφeq]
  have hnotSimp : ¬ CPhaseSimplifiesOn η S (ketTensorUniv hAB hcovAB ψA ψB) := by
    rwa [← hψeq]
  by_cases hk₁ : (A ∩ C ∩ S).Nonempty
  · by_cases hn₁ : (B ∩ D ∩ S).Nonempty
    · by_cases h23 : (A ∩ D ∩ S).Nonempty → (B ∩ C ∩ S).Nonempty
      · exact cPhaseGate_not_separatesAt_of_nonempty hη1 S A B C D
          hAB hcovAB hCD hcovCD ψA ψB φC φD heq hnotSimp hk₁ hn₁ h23
      · push Not at h23
        have heq' : cPhaseGate η S (ketTensorUniv hAB.symm (Finset.union_comm A B ▸ hcovAB) ψB ψA) =
            ketTensorUniv hCD.symm (Finset.union_comm C D ▸ hcovCD) φD φC := by
          rw [← ketTensorUniv_comm hAB hcovAB ψA ψB, ← ketTensorUniv_comm hCD hcovCD φC φD]
          exact heq
        have hnotSimp' : ¬ CPhaseSimplifiesOn η S
            (ketTensorUniv hAB.symm (Finset.union_comm A B ▸ hcovAB) ψB ψA) := by
          rwa [← ketTensorUniv_comm hAB hcovAB ψA ψB]
        exact cPhaseGate_not_separatesAt_of_nonempty hη1 S B A D C
          hAB.symm (Finset.union_comm A B ▸ hcovAB) hCD.symm (Finset.union_comm C D ▸ hcovCD)
          ψB ψA φD φC heq' hnotSimp' hn₁ hk₁ (fun _ ↦ h23.1)
    · have hm₁ : (B ∩ C ∩ S).Nonempty :=
        inter_nonempty_of_union_nonempty_right (Finset.union_comm C D ▸ hcovCD) hBS hn₁
      have hl₁ : (A ∩ D ∩ S).Nonempty :=
        inter_nonempty_of_union_nonempty_left (Finset.union_comm A B ▸ hcovAB) hDS hn₁
      have heq' : cPhaseGate η S (ketTensorUniv hAB.symm (Finset.union_comm A B ▸ hcovAB) ψB ψA) =
          ketTensorUniv hCD hcovCD φC φD := by
        rw [← ketTensorUniv_comm hAB hcovAB ψA ψB]
        exact heq
      have hnotSimp' : ¬ CPhaseSimplifiesOn η S
          (ketTensorUniv hAB.symm (Finset.union_comm A B ▸ hcovAB) ψB ψA) := by
        rwa [← ketTensorUniv_comm hAB hcovAB ψA ψB]
      exact cPhaseGate_not_separatesAt_of_nonempty hη1 S B A C D
        hAB.symm (Finset.union_comm A B ▸ hcovAB) hCD hcovCD
        ψB ψA φC φD heq' hnotSimp' hm₁ hl₁ (fun h ↦ absurd h hn₁)
  · have hl₁ : (A ∩ D ∩ S).Nonempty := inter_nonempty_of_union_nonempty_right hcovCD hAS hk₁
    have hm₁ : (B ∩ C ∩ S).Nonempty := inter_nonempty_of_union_nonempty_left hcovAB hCS hk₁
    have heq' : cPhaseGate η S (ketTensorUniv hAB hcovAB ψA ψB) =
        ketTensorUniv hCD.symm (Finset.union_comm C D ▸ hcovCD) φD φC := by
      rw [← ketTensorUniv_comm hCD hcovCD φC φD]
      exact heq
    exact cPhaseGate_not_separatesAt_of_nonempty hη1 S A B D C
      hAB hcovAB hCD.symm (Finset.union_comm C D ▸ hcovCD)
      ψA ψB φD φC heq' hnotSimp hl₁ hm₁ (fun h ↦ absurd h hk₁)

/-- **Entanglement Lemma for C-SIGN Gates**: for any qubit subset
$S \subseteq \mathrm{Fin}\,r$ and $r$-qubit state $\psi$, either $\psi$ is $S$-entangled,
`czGate S ψ` is $S$-entangled, or `czGate S` simplifies on $\psi$. -/
theorem czGate_entanglement {r : ℕ} (S : Finset (Fin r)) (ψ : QuantumInformation.QubitSpace r) :
    IsSEntangled S ψ ∨ IsSEntangled S (czGate S ψ) ∨ CZSimplifiesOn S ψ :=
  cPhaseGate_entanglement (by norm_num) S ψ

/-- **Controlled-Phase Gate Simplification Under Bipartitions**: if $\psi$
separates at $\{A, B\}$ and `cPhaseGate η S ψ` separates at $\{C, D\}$, then either
`cPhaseGate η S` disappears on $\psi$ or it simplifies to `cPhaseGate η T` on $\psi$ for some
$T \subseteq S$ contained in one of $A, B, C, D$. -/
theorem cPhaseGate_simplify_of_separatesAt {r : ℕ} {η : ℂ} (hη1 : η ≠ 1)
    {A B C D S : Finset (Fin r)} {ψ : QuantumInformation.QubitSpace r}
    (hAB : SeparatesAt A B ψ) (hCD : SeparatesAt C D (cPhaseGate η S ψ)) :
    CPhaseDisappearsOn η S ψ ∨
      ∃ T : Finset (Fin r),
        T ⊆ S ∧ (T ⊆ A ∨ T ⊆ B ∨ T ⊆ C ∨ T ⊆ D) ∧ (T = S ∨ CPhaseSimplifiesTo η S T ψ) := by
  by_cases hdis : CPhaseDisappearsOn η S ψ
  · exact Or.inl hdis
  refine Or.inr ?_
  have hind : ∀ (n : ℕ) (T : Finset (Fin r)),
      T.card = n → T ⊆ S → cPhaseGate η S ψ = cPhaseGate η T ψ →
      ∃ T' : Finset (Fin r),
        T' ⊆ S ∧ (T' ⊆ A ∨ T' ⊆ B ∨ T' ⊆ C ∨ T' ⊆ D) ∧ (T' = S ∨ CPhaseSimplifiesTo η S T' ψ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T hcard hTS heq
      by_cases hsub : T ⊆ A ∨ T ⊆ B ∨ T ⊆ C ∨ T ⊆ D
      · refine ⟨T, hTS, hsub, ?_⟩
        rcases eq_or_ssubset_of_subset hTS with rfl | hssub
        · exact Or.inl rfl
        · exact Or.inr ⟨hssub, heq, hdis⟩
      · push Not at hsub
        rcases hsub with ⟨hnTA, hnTB, hnTC, hnTD⟩
        have hsepT_ψ : IsSSeparable T ψ :=
          isSSeparable_of_separatesAt_not_subset hAB hnTA hnTB
        have hCD' : SeparatesAt C D (cPhaseGate η T ψ) := heq ▸ hCD
        have hsepT_φ : IsSSeparable T (cPhaseGate η T ψ) :=
          isSSeparable_of_separatesAt_not_subset hCD' hnTC hnTD
        rcases cPhaseGate_entanglement hη1 T ψ with hent1 | hent2 | hsimp
        · exact absurd hsepT_ψ hent1
        · exact absurd hsepT_φ hent2
        · rcases hsimp with hdisT | ⟨T₁, hT₁T, heqT₁, _⟩
          · exact absurd (heq.trans hdisT) hdis
          · exact ih T₁.card (hcard ▸ Finset.card_lt_card hT₁T) T₁ rfl
              (hT₁T.subset.trans hTS) (heq.trans heqT₁)
  exact hind S.card S rfl Finset.Subset.rfl rfl

/-- **C-SIGN Gate Simplification Under Bipartitions**: if $\psi$
separates at $\{A, B\}$ and `czGate S ψ` separates at $\{C, D\}$, then either `czGate S` disappears
on $\psi$ or it simplifies to `czGate T` on $\psi$ for some $T \subseteq S$ contained in one of
$A, B, C, D$. -/
theorem czGate_simplify_of_separatesAt {r : ℕ}
    {A B C D S : Finset (Fin r)} {ψ : QuantumInformation.QubitSpace r}
    (hAB : SeparatesAt A B ψ) (hCD : SeparatesAt C D (czGate S ψ)) :
    CZDisappearsOn S ψ ∨
      ∃ T : Finset (Fin r),
        T ⊆ S ∧ (T ⊆ A ∨ T ⊆ B ∨ T ⊆ C ∨ T ⊆ D) ∧ (T = S ∨ CZSimplifiesTo S T ψ) :=
  cPhaseGate_simplify_of_separatesAt (by norm_num) hAB hCD

end EntanglementResults

/-! ### Section 3: Confirmed Section 4 Errata Witnesses -/

section Section4Errata

/-- Explicit $4$-qubit counterexample showing that when $A \cap D \cap S = \emptyset$ and
$(A \cap D) \setminus S$ is nonempty ($S = \{0, 2, 3\}$, $A = \{0, 1\}$, $B = \{2, 3\}$,
$C = \{0, 2\}$, $D = \{1, 3\}$), there exists a normalized product state $\psi$ across $\{A, B\}$
on which $\mathrm{C}_S Z$ does not simplify yet
`polyState₄ h12 h13 h14 h23 h24 h34 hcov (czGate S ψ)` is decomposable. -/
theorem entanglement_case2_extra_vars_decomposable_counterexample :
    let S : Finset (Fin 4) := {0, 2, 3}
    let A : Finset (Fin 4) := {0, 1}
    let B : Finset (Fin 4) := {2, 3}
    let C : Finset (Fin 4) := {0, 2}
    let D : Finset (Fin 4) := {1, 3}
    have hAB : Disjoint A B := by decide
    have hcovAB : A ∪ B = Finset.univ := by decide
    have h12 : Disjoint (A ∩ C) (A ∩ D) := by decide
    have h13 : Disjoint (A ∩ C) (B ∩ C) := by decide
    have h14 : Disjoint (A ∩ C) (B ∩ D) := by decide
    have h23 : Disjoint (A ∩ D) (B ∩ C) := by decide
    have h24 : Disjoint (A ∩ D) (B ∩ D) := by decide
    have h34 : Disjoint (B ∩ C) (B ∩ D) := by decide
    have hcov : (A ∩ C) ∪ (A ∩ D) ∪ (B ∩ C) ∪ (B ∩ D) = Finset.univ := by decide
    ∃ (ψA : SubQubitSpace A) (ψB : SubQubitSpace B),
      QuantumInformation.IsNormalizedState ψA ∧
      QuantumInformation.IsNormalizedState ψB ∧
      let ψ := ketTensorUniv hAB hcovAB ψA ψB
      ¬ CZSimplifiesOn S ψ ∧
      IsDecomposablePoly (polyState₄ h12 h13 h14 h23 h24 h34 hcov (czGate S ψ)) := by
  intro S A B C D hAB hcovAB h12 h13 h14 h23 h24 h34 hcov
  classical
  let ψA : SubQubitSpace A := WithLp.toLp 2 (fun _ ↦ (2 : ℂ)⁻¹)
  let ψB : SubQubitSpace B := WithLp.toLp 2 (fun _ ↦ (2 : ℂ)⁻¹)
  have hnormA : QuantumInformation.IsNormalizedState ψA := by
    rw [QuantumInformation.isNormalizedState_iff, EuclideanSpace.norm_eq]
    have hAcard : A.card = 2 := by decide
    simp only [ψA, norm_inv, Complex.norm_ofNat, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, hAcard, nsmul_eq_mul]
    norm_num
  have hnormB : QuantumInformation.IsNormalizedState ψB := by
    rw [QuantumInformation.isNormalizedState_iff, EuclideanSpace.norm_eq]
    have hBcard : B.card = 2 := by decide
    simp only [ψB, norm_inv, Complex.norm_ofNat, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, hBcard, nsmul_eq_mul]
    norm_num
  refine ⟨ψA, ψB, hnormA, hnormB, ?_⟩
  intro ψ
  have hψ_val : ∀ x : Fin 4 → Bool, ψ.ofLp x = (4 : ℂ)⁻¹ := fun x ↦ by
    simp only [ψ, ketTensorUniv_apply, ψA, ψB]
    norm_num
  refine ⟨?_, ?_⟩
  · rintro (hdis | ⟨T, hTS, heq, _⟩)
    · have h0 := (czDisappearsOn_iff_forall_allOnes S ψ).mp hdis (fun _ ↦ true) (fun _ _ ↦ rfl)
      rw [hψ_val] at h0
      norm_num at h0
    · obtain ⟨p, hpS, hpT⟩ := Finset.exists_of_ssubset hTS
      let x : Fin 4 → Bool := fun j ↦ decide (j ≠ p)
      have hx := congrArg (fun φ : QuantumInformation.QubitSpace 4 ↦ φ.ofLp x) heq
      rw [czGate_apply, czGate_apply] at hx
      have hnS : ¬ ∀ j ∈ S, x j = true := fun h ↦ by
        have := h p hpS
        simp [x] at this
      have hT : ∀ j ∈ T, x j = true := fun j hjT ↦ by
        have hne : j ≠ p := fun h ↦ hpT (h ▸ hjT)
        simp [x, hne]
      rw [hψ_val x] at hx
      split_ifs at hx
      norm_num at hx
  · let U₁ := A ∩ C; let U₂ := A ∩ D; let U₃ := B ∩ C; let U₄ := B ∩ D
    have h1U₂ : (1 : Fin 4) ∈ U₂ := by decide
    let t₀ : U₂ → Bool := fun _ ↦ false
    let t₁ : U₂ → Bool := fun _ ↦ true
    have ht01 : t₀ ≠ t₁ := fun h ↦ by
      have := congrFun h ⟨1, h1U₂⟩
      simp [t₀, t₁] at this
    let eU₂ : (U₂ → Bool) ≃ Bool :=
      { toFun := fun t ↦ t ⟨1, h1U₂⟩
        invFun := fun b _ ↦ b
        left_inv := fun t ↦ funext fun ⟨k, hk⟩ ↦ by
          have hk1 : k = 1 := Finset.mem_singleton.mp
            (by simpa [show U₂ = {1} from by decide] using hk)
          subst hk1
          rfl
        right_inv := fun _ ↦ rfl }
    let σ₄ := (U₁ → Bool) ⊕ (U₂ → Bool) ⊕ (U₃ → Bool) ⊕ (U₄ → Bool)
    let g : MvPolynomial σ₄ ℂ :=
      MvPolynomial.X (Sum.inr (Sum.inl t₀)) + MvPolynomial.X (Sum.inr (Sum.inl t₁))
    let c₃ : (U₁ → Bool) → (U₃ → Bool) → (U₄ → Bool) → ℂ := fun s u v ↦
      (czGate S ψ).ofLp (fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t₀, u, v))
    let h : MvPolynomial σ₄ ℂ := ∑ s : U₁ → Bool, ∑ u : U₃ → Bool, ∑ v : U₄ → Bool,
      MvPolynomial.C (c₃ s u v) * MvPolynomial.X (Sum.inl s) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v)))
    have hindep : ∀ (s : U₁ → Bool) (t : U₂ → Bool) (u : U₃ → Bool) (v : U₄ → Bool),
        (czGate S ψ).ofLp (fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v)) = c₃ s u v := by
      intro s t u v
      simp only [c₃, czGate_apply, hψ_val]
      have hiff : (∀ j ∈ S, fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v) j = true) ↔
          (∀ j ∈ S, fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t₀, u, v) j = true) := by
        rw [fourPartEquiv_forall_mem_S_iff, fourPartEquiv_forall_mem_S_iff]
        have hnoU₂ : ∀ i : U₂, i.1 ∈ S → False := fun ⟨k, hk⟩ hkS ↦ by
          have hk1 : k = 1 := Finset.mem_singleton.mp
            (by simpa [show U₂ = {1} from by decide] using hk)
          subst hk1
          have : (1 : Fin 4) ∉ S := by decide
          exact this hkS
        refine and_congr Iff.rfl (and_congr ⟨fun _ i hi ↦ False.elim (hnoU₂ i hi),
          fun _ i hi ↦ False.elim (hnoU₂ i hi)⟩ Iff.rfl)
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · rfl
    have hP_eq : polyState₄ h12 h13 h14 h23 h24 h34 hcov (czGate S ψ) = g * h := by
      rw [polyState₄_apply]
      have hsum_t : ∀ (s : U₁ → Bool) (u : U₃ → Bool) (v : U₄ → Bool),
          (∑ t : U₂ → Bool,
            MvPolynomial.C ((czGate S ψ).ofLp
              (fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v))) *
              MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr (Sum.inl t)) *
              MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u))) *
              MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v)))) =
          g * (MvPolynomial.C (c₃ s u v) * MvPolynomial.X (Sum.inl s) *
            MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u))) *
            MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v)))) := fun s u v ↦ by
        rw [← eU₂.symm.sum_comp, Fintype.sum_bool]
        have hfalse : eU₂.symm false = t₀ := rfl
        have htrue : eU₂.symm true = t₁ := rfl
        rw [hfalse, htrue, hindep s t₀ u v, hindep s t₁ u v]
        dsimp only [g]
        ring
      have hreord : ∀ s : U₁ → Bool,
          (∑ t : U₂ → Bool, ∑ u : U₃ → Bool, ∑ v : U₄ → Bool,
            MvPolynomial.C ((czGate S ψ).ofLp
              (fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v))) *
              MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr (Sum.inl t)) *
              MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u))) *
              MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v)))) =
          ∑ u : U₃ → Bool, ∑ v : U₄ → Bool, ∑ t : U₂ → Bool,
            MvPolynomial.C ((czGate S ψ).ofLp
              (fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v))) *
              MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr (Sum.inl t)) *
              MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u))) *
              MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v))) := fun s ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      have hinner : ∀ s : U₁ → Bool,
          (∑ t : U₂ → Bool, ∑ u : U₃ → Bool, ∑ v : U₄ → Bool,
            MvPolynomial.C ((czGate S ψ).ofLp
              (fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v))) *
              MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr (Sum.inl t)) *
              MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u))) *
              MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v)))) =
          g * (∑ u : U₃ → Bool, ∑ v : U₄ → Bool,
            MvPolynomial.C (c₃ s u v) * MvPolynomial.X (Sum.inl s) *
              MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u))) *
              MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v)))) := fun s ↦ by
        rw [hreord s]
        simp_rw [hsum_t, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl fun s _ ↦ hinner s, ← Finset.mul_sum]
    let blk : σ₄ → Fin 4 := Sum.elim (fun _ ↦ 0)
      (Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 2) (fun _ ↦ 3)))
    have hg_hom : g.IsWeightedHomogeneous (fun v ↦ if blk v = 1 then 1 else 0) 1 := by
      have hw0 := MvPolynomial.isWeightedHomogeneous_X ℂ
        (fun v ↦ if blk v = 1 then 1 else 0) (Sum.inr (Sum.inl t₀))
      have hw1 := MvPolynomial.isWeightedHomogeneous_X ℂ
        (fun v ↦ if blk v = 1 then 1 else 0) (Sum.inr (Sum.inl t₁))
      simpa [g, blk] using hw0.add hw1
    have hh_hom : h.IsWeightedHomogeneous (fun v ↦ if blk v = 0 then 1 else 0) 1 := by
      refine isWeightedHomogeneous_sum _ _ _ _ fun s _ ↦
        isWeightedHomogeneous_sum_pair _ _ _ fun u v ↦ ?_
      have hw := (((MvPolynomial.isWeightedHomogeneous_C
        (fun v' ↦ if blk v' = 0 then 1 else 0) (c₃ s u v)).mul
        (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inl s))).mul
        (MvPolynomial.isWeightedHomogeneous_X ℂ _
          (Sum.inr (Sum.inr (Sum.inl u))))).mul
        (MvPolynomial.isWeightedHomogeneous_X ℂ _
          (Sum.inr (Sum.inr (Sum.inr v))))
      simpa [blk] using hw
    have hg_ne : g ≠ 0 := by
      intro h0
      have hcoeff := congrArg
        (fun p : MvPolynomial σ₄ ℂ ↦ p.coeff (Finsupp.single (Sum.inr (Sum.inl t₀)) 1)) h0
      have hne : Finsupp.single (Sum.inr (Sum.inl t₁) : σ₄) 1 ≠
          Finsupp.single (Sum.inr (Sum.inl t₀) : σ₄) 1 :=
        fun heq' ↦ ht01.symm
          (Sum.inl.inj (Sum.inr.inj ((Finsupp.single_left_inj one_ne_zero).mp heq')))
      simp [g, MvPolynomial.coeff_X, hne] at hcoeff
    have hh_ne : h ≠ 0 := by
      intro h0
      have hc0 : c₃ (fun _ ↦ false) (fun _ ↦ false) (fun _ ↦ false) ≠ 0 := by
        simp only [c₃, czGate_apply, hψ_val]
        split_ifs <;> norm_num
      have hP0 : polyState₄ h12 h13 h14 h23 h24 h34 hcov (czGate S ψ) = 0 := by
        rw [hP_eq, h0, mul_zero]
      have heq0 := polyState₄_injective h12 h13 h14 h23 h24 h34 hcov
        (hP0.trans (polyState₄ h12 h13 h14 h23 h24 h34 hcov).map_zero.symm)
      have hcoord := congrArg (fun φ : QuantumInformation.QubitSpace 4 ↦
        φ.ofLp (fourPartEquiv h12 h13 h14 h23 h24 h34 hcov
          (fun _ ↦ false, t₀, fun _ ↦ false, fun _ ↦ false))) heq0
      exact hc0 (by simpa [c₃] using hcoord)
    have hdisj : Disjoint g.vars h.vars := by
      have hg_sub : g.vars ⊆ {Sum.inr (Sum.inl t₀), Sum.inr (Sum.inl t₁)} :=
        (MvPolynomial.vars_add_subset _ _).trans (by simp)
      have hh_sub : ∀ x ∈ h.vars, ∃ i : Fin 4, blk x = i ∧ i ≠ 1 := by
        intro x hx
        obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx)
        obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hs)
        obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hu)
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with h1 | h4
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h1' | h3
          · have hsub := vars_C_mul_X_le (c₃ s u v) (Sum.inl s : σ₄) h1'
            rw [Finset.mem_singleton.mp hsub]
            exact ⟨0, rfl, by decide⟩
          · rw [Finset.mem_singleton.mp (MvPolynomial.vars_X.le h3)]
            exact ⟨2, rfl, by decide⟩
        · rw [Finset.mem_singleton.mp (MvPolynomial.vars_X.le h4)]
          exact ⟨3, rfl, by decide⟩
      rw [Finset.disjoint_left]
      intro x hxg hxh
      obtain ⟨i, hbx, hi1⟩ := hh_sub x hxh
      rcases Finset.mem_insert.mp (hg_sub hxg) with rfl | hmem
      · exact hi1 hbx.symm
      · rw [Finset.mem_singleton.mp hmem] at hbx
        exact hi1 hbx.symm
    exact ⟨g, h,
      not_isConstPoly_of_isWeightedHomogeneous_one hg_ne hg_hom,
      not_isConstPoly_of_isWeightedHomogeneous_one hh_ne hh_hom,
      hdisj, hP_eq⟩

/-- Explicit $2$-qubit counterexample showing that $\mathrm{C}_S Z$ can simplify to
$\mathrm{C}_T Z$ on a normalized state $\psi$ even when $\psi$ has nonzero amplitude on a
computational basis bitstring $x$ with a $0$ in $S \setminus T$ (on the Bell state
$\frac{1}{\sqrt{2}}(\ket{00} + \ket{11})$ with $S = \{0, 1\}$, $T = \{0\}$, and $x = 00$). -/
theorem simplification_prose_converse_counterexample :
    let S : Finset (Fin 2) := {0, 1}
    let T : Finset (Fin 2) := {0}
    let ψ : QuantumInformation.QubitSpace 2 :=
      ((Real.sqrt 2 : ℂ)⁻¹) •
        (QuantumInformation.ket (fun _ ↦ false) + QuantumInformation.ket (fun _ ↦ true))
    QuantumInformation.IsNormalizedState ψ ∧
    CZSimplifiesTo S T ψ ∧
    ∃ x : Fin 2 → Bool, x ⟨1, by decide⟩ = false ∧ ψ.ofLp x ≠ 0 := by
  intro S T ψ
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hbell_norm : ‖QuantumInformation.ket (fun _ : Fin 2 ↦ false) +
      QuantumInformation.ket (fun _ : Fin 2 ↦ true)‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
        {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
    rw [huniv]
    simp only [PiLp.add_apply, QuantumInformation.ket_apply]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have e00 : (![false, false] : Fin 2 → Bool) = (fun _ ↦ false) := by decide
    have e11 : (![true, true] : Fin 2 → Bool) = (fun _ ↦ true) := by decide
    have n01f : (![false, true] : Fin 2 → Bool) ≠ (fun _ ↦ false) := by decide
    have n01t : (![false, true] : Fin 2 → Bool) ≠ (fun _ ↦ true) := by decide
    have n10f : (![true, false] : Fin 2 → Bool) ≠ (fun _ ↦ false) := by decide
    have n10t : (![true, false] : Fin 2 → Bool) ≠ (fun _ ↦ true) := by decide
    have nft : (fun _ : Fin 2 ↦ false) ≠ (fun _ ↦ true) := by decide
    have ntf : (fun _ : Fin 2 ↦ true) ≠ (fun _ ↦ false) := by decide
    simp [e00, e11, n01f, n01t, n10f, n10t, nft, ntf]
    norm_num
  have hnorm : QuantumInformation.IsNormalizedState ψ := by
    rw [QuantumInformation.isNormalizedState_iff, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), hbell_norm,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  refine ⟨hnorm, ⟨by decide, ?_, ?_⟩, fun _ ↦ false, rfl, ?_⟩
  · ext x
    rw [czGate_apply, czGate_apply]
    have hx_cases : x = ![false, false] ∨ x = ![false, true] ∨
        x = ![true, false] ∨ x = ![true, true] := by
      rcases Bool.dichotomy (x 0) with h0 | h0 <;> rcases Bool.dichotomy (x 1) with h1 | h1
      · exact Or.inl (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
      · exact Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> simp [h0, h1]))
      · exact Or.inr (Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> simp [h0, h1])))
      · exact Or.inr (Or.inr (Or.inr (funext fun i ↦ by fin_cases i <;> simp [h0, h1])))
    rcases hx_cases with rfl | rfl | rfl | rfl
    · have hnS : ¬ ∀ j ∈ S, (![false, false] : Fin 2 → Bool) j = true := by decide
      have hnT : ¬ ∀ j ∈ T, (![false, false] : Fin 2 → Bool) j = true := by decide
      split_ifs <;> simp_all
    · have hnS : ¬ ∀ j ∈ S, (![false, true] : Fin 2 → Bool) j = true := by decide
      have hnT : ¬ ∀ j ∈ T, (![false, true] : Fin 2 → Bool) j = true := by decide
      split_ifs <;> simp_all
    · have nf : (![true, false] : Fin 2 → Bool) ≠ (fun _ ↦ false) := by decide
      have nt : (![true, false] : Fin 2 → Bool) ≠ (fun _ ↦ true) := by decide
      simp [ψ, nf, nt]
    · have hS : ∀ j ∈ S, (![true, true] : Fin 2 → Bool) j = true := by decide
      have hT : ∀ j ∈ T, (![true, true] : Fin 2 → Bool) j = true := by decide
      split_ifs <;> simp_all
  · intro heq
    have hx := congrArg (fun φ : QuantumInformation.QubitSpace 2 ↦ φ.ofLp (fun _ ↦ true)) heq
    have hS : ∀ j ∈ S, (fun _ : Fin 2 ↦ true) j = true := fun _ _ ↦ rfl
    have ntf : (fun _ : Fin 2 ↦ true) ≠ (fun _ ↦ false) := by decide
    rw [czGate_apply] at hx
    split_ifs at hx
    · simp only [ψ, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        QuantumInformation.ket_apply, ntf, ↓reduceIte, zero_add, mul_one] at hx
      have hinv : (Real.sqrt 2 : ℂ)⁻¹ = 0 := by linear_combination -hx / 2
      exact inv_ne_zero hsqrt2_ne hinv
    · contradiction
  · have nft : (fun _ : Fin 2 ↦ false) ≠ (fun _ ↦ true) := by decide
    simp only [ψ, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      QuantumInformation.ket_apply, ↓reduceIte, nft, add_zero, mul_one]
    exact inv_ne_zero hsqrt2_ne

end Section4Errata

end Papers.arxiv_2504_06433
