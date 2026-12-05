module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward E. Allen, Kyle Celano, Sarah K.
   Mason, "A new proof of an Eğecioğlu--Remmel inverse Kostka matrix problem via a
   Garsia--Milne involution involving Sym and NSym", arXiv:2511.18156v1,
   https://arxiv.org/abs/2511.18156v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.GarsiaMilne
public import Papers.arxiv_2511_18156.SymBadInvolution

import Mathlib.Tactic.FinCases

/-!
# Combinatorial Proof of $K^{-1}K = I$ via the Garsia--Milne Involution $\rho$

Formalizes the full Garsia--Milne involution $\rho_{\lambda,\mu}$ (`alg: sym involution FULL`,
`thm:sym-involution`) and the main theorem `thm:KinvK-involution` of Allen, Celano, and Mason
(`arXiv:2511.18156v1`) under standard Lean axioms, together with concrete witnesses (`Ex:ex53`
and a 3-step alternating-path witness exercising `psiPair`, `theta`, and `rho`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_18156

open Finset

/-! ### Full Garsia--Milne Involution $\rho_{\lambda,\mu}$ and `thm:KinvK-involution` -/

section FullInvolutionRho

/-- **Full Garsia--Milne involution** $\rho_{\lambda,\mu}$ (`alg: sym involution FULL`): fixes
every element when $\lambda = \mu$, and applies `Combinatorics.garsiaMilneFinsetInvolution` with
`ψ = psiPair` and `θ = theta lam mu` on `E = pairSetSymBig lam mu` and `D = pairSetSym lam mu`
when $\lambda \neq \mu$. -/
noncomputable def rho {n : ℕ} (lam mu : n.Partition)
    (p : WeightedTHCITPair n (partitionToComp mu).length) :
    WeightedTHCITPair n (partitionToComp mu).length :=
  if lam = mu then p
  else Combinatorics.garsiaMilneFinsetInvolution (pairSetSymBig lam mu) (pairSetSym lam mu)
    psiPair (theta lam mu)
    (fun _ hp ↦ psiPair_mem_pairSetSymBig hp)
    (fun p _ ↦ psiPair_involutive p)
    (fun _ hpE hpD ↦ (Finset.mem_sdiff.mp (theta_mem_sdiff (Finset.mem_sdiff.mpr ⟨hpE, hpD⟩))).1)
    (fun _ hpE hpD ↦ (Finset.mem_sdiff.mp (theta_mem_sdiff (Finset.mem_sdiff.mpr ⟨hpE, hpD⟩))).2)
    (fun p _ _ ↦ theta_involutive lam mu p)
    p

@[simp]
theorem rho_self {n : ℕ} (lam : n.Partition)
    (p : WeightedTHCITPair n (partitionToComp lam).length) : rho lam lam p = p :=
  ite_eq_left rfl

/-- `rho lam mu` maps $D_{\lambda,\mu}$ into $D_{\lambda,\mu}$. -/
theorem rho_mem {n : ℕ} {lam mu : n.Partition}
    {p : WeightedTHCITPair n (partitionToComp mu).length} (hp : p ∈ pairSetSym lam mu) :
    rho lam mu p ∈ pairSetSym lam mu := by
  by_cases h : lam = mu
  · rw [rho, ite_eq_left h]; exact hp
  · rw [rho, ite_eq_right h]
    exact Combinatorics.garsiaMilneFinsetInvolution_mem _ _ _ _ _
      (pairSetSym_subset_pairSetSymBig lam mu) hp

/-- **Theorem (`thm:sym-involution`, involutivity)**: $\rho_{\lambda,\mu}$ is an involution. -/
theorem rho_involutive {n : ℕ} (lam mu : n.Partition) : Function.Involutive (rho lam mu) := by
  intro p; by_cases h : lam = mu
  · simp [rho, h]
  · simp only [rho, ite_eq_right h]
    exact Combinatorics.garsiaMilneFinsetInvolution_involutive _ _ _ _ _ p

/-- **Theorem (`thm:sym-involution`, sign reversal)**: for distinct partitions $\lambda \neq \mu$,
$\rho_{\lambda,\mu}$ reverses signs on $D_{\lambda,\mu}$. -/
theorem rho_sgn {n : ℕ} {lam mu : n.Partition} (hne : lam ≠ mu)
    {p : WeightedTHCITPair n (partitionToComp mu).length} (hp : p ∈ pairSetSym lam mu) :
    (rho lam mu p).2.1.sgn = -p.2.1.sgn := by
  rw [rho, ite_eq_right hne]
  exact Combinatorics.garsiaMilneFinsetInvolution_sgn_neg
    (sgn := fun q ↦ q.2.1.sgn)
    (fun _ hq ↦ psiPair_mem_pairSetSymBig hq)
    (fun q _ ↦ psiPair_involutive q)
    (fun _ hq ↦ psiPair_sgn_of_mem_pairSetSymBig hne hq)
    (fun _ hqE hqD ↦ (Finset.mem_sdiff.mp (theta_mem_sdiff (Finset.mem_sdiff.mpr ⟨hqE, hqD⟩))).1)
    (fun _ hqE hqD ↦ (Finset.mem_sdiff.mp (theta_mem_sdiff (Finset.mem_sdiff.mpr ⟨hqE, hqD⟩))).2)
    (fun q _ _ ↦ theta_involutive lam mu q)
    (fun _ hqE hqD ↦ theta_sgn (Finset.mem_sdiff.mpr ⟨hqE, hqD⟩))
    (pairSetSym_subset_pairSetSymBig lam mu) hp

/-- Cancellation of the signed sum over $D_{\lambda,\mu}$ via $\rho_{\lambda,\mu}$. -/
theorem sum_sgn_pairSetSym_eq_ite {n : ℕ} (lam mu : n.Partition) :
    ∑ p ∈ pairSetSym lam mu, (p.2.1.sgn : ℤ) = if lam = mu then 1 else 0 := by
  by_cases h : lam = mu
  · subst h; rw [ite_eq_left rfl, sum_sgn_pairSetSym_self]
  · rw [ite_eq_right h]
    simpa using Combinatorics.sum_sign_eq_zero_of_involutive (R := ℤ)
      (s := pairSetSym lam mu) (sgn := fun p ↦ p.2.1.sgn) (rho lam mu)
      (fun _ hp ↦ rho_mem hp) (fun p _ ↦ rho_involutive lam mu p)
      (fun _ hp ↦ rho_sgn h hp)

/-- **Main Theorem (`thm:KinvK-involution`)**: the Garsia--Milne involution $\rho_{\lambda,\mu}$
provides a combinatorial proof that $\sum_{\nu \vdash n} K^{-1}_{\lambda,\nu} K_{\nu,\mu} =
\delta_{\lambda,\mu}$ for all partitions $\lambda, \mu \vdash n$. -/
theorem combinatorial_thm_KinvK {n : ℕ} (lam mu : n.Partition) :
    ∑ ν : n.Partition, (kostkaMatrix n)⁻¹ lam ν * kostkaMatrix n ν mu =
      if lam = mu then 1 else 0 := by
  rw [← Matrix.mul_apply, eq_KinvK_sym_setup, sum_sgn_pairSetSym_eq_ite]

end FullInvolutionRho

/-! ### Concrete Non-Vacuity Witnesses (`Ex:ex53` and 3-Step Alternating-Path Witness) -/

section Witnesses

private lemma mkBoundedITFromRows_val' {m : ℕ} {γ : List ℕ+} {rows : Fin γ.length → List ℕ}
    {hlen hsort hcol0 hbd} (i j : ℕ) :
    (mkBoundedITFromRows m γ rows hlen hsort hcol0 hbd).1 i j =
      if h : i < γ.length then if j < (γ[i]'h).val then (rows ⟨i, h⟩).getD j 0 else 0 else 0 := by
  by_cases hi : i < γ.length
  · rw [dite_eq_left hi]; by_cases hj : j < (γ[i]'hi).val
    · rw [ite_eq_left hj]; exact mkBoundedITFromRows_getD ⟨i, hi⟩ ⟨j, hj⟩
    · rw [ite_eq_right hj, ImmaculateTableau.zeros _ fun hm ↦ hj (mem_compDiagramList.mp hm).2]
  · rw [dite_eq_right hi, ImmaculateTableau.zeros _ fun hm ↦ hi (mem_compDiagramList.mp hm).1]

/-- The partition `(3, 2) ⊢ 5`. -/
def part32 : (5 : ℕ).Partition where
  parts := {3, 2}
  parts_pos := by simp
  parts_sum := by decide

/-- The partition `(2, 1) ⊢ 3`. -/
def part21 : (3 : ℕ).Partition where
  parts := {2, 1}
  parts_pos := by simp
  parts_sum := by decide

private lemma partitionToComp_ones (n : ℕ) :
    partitionToComp (TauCeti.Nat.Partition.ones n) = List.replicate n (1 : ℕ+) := by
  refine List.map_injective_iff.mpr (fun _ _ h ↦ PNat.eq h) ?_
  rw [map_val_partitionToComp, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    TauCeti.Nat.Partition.ones_parts, ← Multiset.coe_replicate, Multiset.coe_sort,
    List.map_replicate]
  have hm := List.mergeSort_perm (List.replicate n 1) (fun x1 x2 ↦ decide (x1 ≥ x2))
  exact (List.eq_replicate_iff (n := n) (a := 1)).mpr
    ⟨hm.length_eq.trans (by simp), fun x hx ↦ (List.mem_replicate.mp (hm.mem_iff.mp hx)).2⟩

/-- Tableau $S^{(1)}$ of shape `[2, 2, 1]` for `Ex:ex53`. -/
def ex53Tab1 : BoundedIT (partitionToComp (TauCeti.Nat.Partition.ones 5)).length [(2 : ℕ+), 2, 1] :=
  mkBoundedITFromRows _ [(2 : ℕ+), 2, 1] ![[0, 1], [2, 3], [4]] (by decide) (by decide)
    (fun i₁ i₂ h ↦ by revert h; fin_cases i₁ <;> fin_cases i₂ <;> decide)
    (fun i x hx ↦ by fin_cases i <;> (simp [partitionToComp_ones] at hx ⊢; omega))

/-- Tableau $S^{(2)} = S^{(3)}$ of shape `[2, 3]` for `Ex:ex53`. -/
def ex53Tab2 : BoundedIT (partitionToComp (TauCeti.Nat.Partition.ones 5)).length [(2 : ℕ+), 3] :=
  mkBoundedITFromRows _ [(2 : ℕ+), 3] ![[0, 1], [2, 3, 4]] (by decide) (by decide)
    (fun i₁ i₂ h ↦ by revert h; fin_cases i₁ <;> fin_cases i₂ <;> decide)
    (fun i x hx ↦ by fin_cases i <;> (simp [partitionToComp_ones] at hx ⊢; omega))

/-- Tableau $S^{(4)}$ of shape `[3, 2]` for `Ex:ex53`. -/
def ex53Tab4 : BoundedIT (partitionToComp (TauCeti.Nat.Partition.ones 5)).length [(3 : ℕ+), 2] :=
  mkBoundedITFromRows _ [(3 : ℕ+), 2] ![[0, 1, 4], [2, 3]] (by decide) (by decide)
    (fun i₁ i₂ h ↦ by revert h; fin_cases i₁ <;> fin_cases i₂ <;> decide)
    (fun i x hx ↦ by fin_cases i <;> (simp [partitionToComp_ones] at hx ⊢; omega))

private lemma theta_twoRow_eq {n m : ℕ} {a : ℕ+} {hwt : NSym.compWeight [a, a + 1] = n}
    (U : BoundedIT m [a, a + 1]) (hbad : ∃ i j, IsBadCell U.1 i j)
    (hjb : minBadCol U.1 hbad = a.val) (htb : maxBadRow U.1 hbad = 1) :
    thetaStep (⟨⟨[a, a + 1], NSym.mem_compsOfWeight_iff.mpr hwt⟩,
        permToTHC _ 1, U⟩ : WeightedTHCITPair n m) hbad =
      ⟨⟨[a, a + 1], NSym.mem_compsOfWeight_iff.mpr hwt⟩,
        permToTHC _ (Equiv.swap (0 : Fin 2) 1), U⟩ := by
  rw [thetaStep_def]
  have hsh : thetaShapeOf U.1 hbad = [a, a + 1] :=
    List.ext_getElem (by simp) fun k hk1 hk2 ↦ PNat.eq <| by
      rw [val_getElem_thetaShape]; simp only [htb]
      rcases (show k = 0 ∨ k = 1 by dsimp at hk2; omega) with rfl | rfl <;>
        simp [PNat.add_coe]
  refine weightedPair_ext hsh (fun i₁ i₂ hi12 ↦ ?_) (fun i₁ j ↦ ?_)
  · dsimp only at i₁ i₂ ⊢
    rw [thetaTHC_perm_eq, Equiv.Perm.mul_apply, perm_permToTHC, perm_permToTHC]
    simp only [htb, Equiv.Perm.coe_one, id_eq]
    have hi1_lt : i₁.1 < 2 := by have := i₁.2; simp at this; omega
    have hi1_eq : (⟨i₁.1, hi1_lt⟩ : Fin 2) = i₂ := Fin.ext hi12
    rw [hi1_eq]; fin_cases i₂ <;> rfl
  · dsimp only at i₁ j ⊢
    rw [thetaTab_entry U hbad i₁.2 j.2]; simp only [htb, hjb]
    rcases (show i₁.1 = 0 ∨ i₁.1 = 1 by have := i₁.2; simp at this; omega) with hi0 | hi1
    · have hja : j.1 < a.val := by
        have hlen : ((thetaShapeOf U.1 hbad)[i₁.1]'i₁.2).val = a.val := by
          rw [val_getElem_thetaShape]; simp [htb, hi0, PNat.add_coe]
        exact lt_of_lt_of_eq j.2 hlen
      rw [ite_eq_left (show i₁.1 = 1 - 1 by omega), ite_eq_left hja]
      exact congrArg (fun r ↦ U.1 r j.1) (by omega)
    · have hja1 : j.1 < a.val + 1 := by
        have hlen : ((thetaShapeOf U.1 hbad)[i₁.1]'i₁.2).val = a.val + 1 := by
          rw [val_getElem_thetaShape]; simp [htb, hi1]
        exact lt_of_lt_of_eq j.2 hlen
      rw [ite_eq_right (show i₁.1 ≠ 1 - 1 by omega), ite_eq_left hi1, ite_eq_left (by omega)]
      exact congrArg (fun r ↦ U.1 r j.1) (by omega)

/-- **Concrete witness for `Ex:ex53`**: verifies all four pairs `(T^(1), S^(1))`, `(T^(2), S^(2))`,
`(T^(3), S^(3))`, `(T^(4), S^(4))` for `λ = (3, 2)` and `μ = (1, 1, 1, 1, 1)`, including exact
`theta` action `(T^(2), S^(2)) ↦ (T^(3), S^(3))` and sign-reversing involution behavior of
`rho part32 (ones 5)` on `(T^(1), S^(1))`. -/
theorem ex53_witness :
    let mu := TauCeti.Nat.Partition.ones 5
    let p₁ : WeightedTHCITPair 5 (partitionToComp mu).length :=
      ⟨⟨[(2 : ℕ+), 2, 1], NSym.mem_compsOfWeight_iff.mpr (by simp)⟩,
        permToTHC _ (Equiv.swap (1 : Fin 3) 2), ex53Tab1⟩
    let p₂ : WeightedTHCITPair 5 (partitionToComp mu).length :=
      ⟨⟨[(2 : ℕ+), 3], NSym.mem_compsOfWeight_iff.mpr (by simp)⟩, permToTHC _ 1, ex53Tab2⟩
    let p₃ : WeightedTHCITPair 5 (partitionToComp mu).length :=
      ⟨⟨[(2 : ℕ+), 3], NSym.mem_compsOfWeight_iff.mpr (by simp)⟩,
        permToTHC _ (Equiv.swap (0 : Fin 2) 1), ex53Tab2⟩
    let p₄ : WeightedTHCITPair 5 (partitionToComp mu).length :=
      ⟨⟨[(3 : ℕ+), 2], NSym.mem_compsOfWeight_iff.mpr (by simp)⟩, permToTHC _ 1, ex53Tab4⟩
    p₁ ∈ pairSetSym part32 mu ∧
      p₂ ∈ pairSetSymBig part32 mu \ pairSetSym part32 mu ∧
      theta part32 mu p₂ = p₃ ∧
      p₃.2.1.sgn = -p₂.2.1.sgn ∧
      p₄ ∈ pairSetSym part32 mu ∧
      p₄.2.1.sgn = -p₁.2.1.sgn ∧
      rho part32 mu p₁ ∈ pairSetSym part32 mu ∧
      (rho part32 mu p₁).2.1.sgn = -p₁.2.1.sgn ∧
      rho part32 mu (rho part32 mu p₁) = p₁ := by
  intro mu p₁ p₂ p₃ p₄
  have hμ : partitionToComp mu = [(1 : ℕ+), 1, 1, 1, 1] := partitionToComp_ones 5
  have hne : part32 ≠ mu := fun h ↦ by
    have hmem : (3 : ℕ) ∈ part32.parts := by simp [part32]
    rw [congrArg Nat.Partition.parts h, TauCeti.Nat.Partition.ones_parts] at hmem; simp at hmem
  have hm23 : (↑([2, 3] : List ℕ) : Multiset ℕ) = part32.parts := by
    change (2 ::ₘ {3} : Multiset ℕ) = 3 ::ₘ {2}; exact Multiset.pair_comm 2 3
  have hc5 (c : Fin (partitionToComp mu).length) : c.1 < 5 :=
    lt_of_lt_of_eq c.2 (congrArg List.length hμ)
  have hμval (c : Fin (partitionToComp mu).length) : (partitionToComp mu)[c].val = 1 := by
    rw [Fin.getElem_fin]; simp only [hμ]
    rcases (show c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 ∨ c.1 = 3 ∨ c.1 = 4 by have := hc5 c; omega) with
      h | h | h | h | h <;> simp [h]
  have hT1δ : ∀ i : Fin 3, 0 ≤ p₁.2.1.delta i := fun i ↦ by
    rw [p₁.2.1.delta_eq, perm_permToTHC]; fin_cases i <;> decide
  have hT1c : (decComp p₁.2.1.content).parts = part32.parts := by
    have hc : p₁.2.1.content = [(2 : ℕ+), 3] := by
      rw [TunnelHookCovering.content_def, NSym.flattenIntSeq_def,
        show List.ofFn p₁.2.1.delta = [p₁.2.1.delta 0, p₁.2.1.delta 1, p₁.2.1.delta 2] from rfl]
      simp only [p₁.2.1.delta_eq]; decide
    rw [hc, decComp_parts]; exact hm23
  have hS1 : ex53Tab1 ∈ itFinset [(2 : ℕ+), 2, 1] (partitionToComp mu) :=
    mem_itFinset.mpr fun c ↦ by
      rw [content_eq_sum_count_tabRowList,
        show (∑ i : Fin [(2 : ℕ+), 2, 1].length, _) =
          ∑ i : Fin 3, (tabRowList ex53Tab1.1 i).count c.1 from rfl, Fin.sum_univ_three, hμval c]
      simp only [ex53Tab1, tabRowList_mkBoundedITFromRows]
      rcases (show c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 ∨ c.1 = 3 ∨ c.1 = 4 by have := hc5 c; omega) with
        h | h | h | h | h <;> simp [h]
  have hS1nb : ∀ i j, ¬ IsBadCell ex53Tab1.1 i j := by
    rintro i j ⟨hij, hi1, hdisj⟩; rcases mem_compDiagramList.mp hij with ⟨hi, hj⟩
    rcases (show i = 1 ∨ i = 2 by dsimp at hi; omega) with rfl | rfl
    · rcases (show j = 0 ∨ j = 1 by dsimp at hj; omega) with rfl | rfl <;>
        rcases hdisj with hno | hle <;> first
        | exact hno (by decide)
        | (rw [ex53Tab1, mkBoundedITFromRows_val', mkBoundedITFromRows_val'] at hle;
            exact absurd hle (by decide))
    · have hj0 : j = 0 := by dsimp at hj; omega
      subst hj0; rcases hdisj with hno | hle
      · exact hno (by decide)
      · rw [ex53Tab1, mkBoundedITFromRows_val', mkBoundedITFromRows_val'] at hle
        exact absurd hle (by decide)
  have hp₁ : p₁ ∈ pairSetSym part32 mu :=
    mem_pairSetSym.mpr ⟨mem_pairSetSymBig.mpr ⟨hT1δ, hT1c, hS1⟩, hS1nb⟩
  have hT2δ : ∀ i : Fin 2, 0 ≤ p₂.2.1.delta i := fun i ↦ by
    rw [p₂.2.1.delta_eq, perm_permToTHC]; fin_cases i <;> decide
  have hT2c : (decComp p₂.2.1.content).parts = part32.parts := by
    rw [(content_eq_shape_iff_perm_eq_one _).mpr (perm_permToTHC _ 1), decComp_parts]; exact hm23
  have hS2 : ex53Tab2 ∈ itFinset [(2 : ℕ+), 3] (partitionToComp mu) :=
    mem_itFinset.mpr fun c ↦ by
      rw [content_eq_sum_count_tabRowList,
        show (∑ i : Fin [(2 : ℕ+), 3].length, _) =
          ∑ i : Fin 2, (tabRowList ex53Tab2.1 i).count c.1 from rfl, Fin.sum_univ_two, hμval c]
      simp only [ex53Tab2, tabRowList_mkBoundedITFromRows]
      rcases (show c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 ∨ c.1 = 3 ∨ c.1 = 4 by have := hc5 c; omega) with
        h | h | h | h | h <;> simp [h]
  have hbad2 : IsBadCell ex53Tab2.1 1 2 := ⟨by decide, le_rfl, Or.inl (by decide)⟩
  have hp₂ : p₂ ∈ pairSetSymBig part32 mu \ pairSetSym part32 mu :=
    Finset.mem_sdiff.mpr ⟨mem_pairSetSymBig.mpr ⟨hT2δ, hT2c, hS2⟩,
      fun hD ↦ (mem_pairSetSym.mp hD).2 1 2 hbad2⟩
  have htheta2 : theta part32 mu p₂ = p₃ := by
    rw [theta_of_mem hp₂]
    have hmin : minBadCol ex53Tab2.1 (exists_badCell_of_mem_sdiff hp₂) = 2 :=
      minBadCol_eq_of_spec _ ⟨1, hbad2⟩ fun i j hj ⟨hij, hi1, hdisj⟩ ↦ by
        rcases mem_compDiagramList.mp hij with ⟨hi, _⟩
        have hi1' : i = 1 := by dsimp at hi; omega
        subst hi1'
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
          rcases hdisj with hno | hle <;> first
          | exact hno (by decide)
          | (rw [ex53Tab2, mkBoundedITFromRows_val', mkBoundedITFromRows_val'] at hle;
              exact absurd hle (by decide))
    have hmax : maxBadRow ex53Tab2.1 (exists_badCell_of_mem_sdiff hp₂) = 1 :=
      maxBadRow_eq_of_spec _ (hmin.symm ▸ hbad2) fun i hi hbc ↦ by
        have := (mem_compDiagramList.mp hbc.1).1; dsimp at this; omega
    exact theta_twoRow_eq (a := 2) (hwt := by decide) ex53Tab2 _ hmin hmax
  have hT4δ : ∀ i : Fin 2, 0 ≤ p₄.2.1.delta i := fun i ↦ by
    rw [p₄.2.1.delta_eq, perm_permToTHC]; fin_cases i <;> decide
  have hT4c : (decComp p₄.2.1.content).parts = part32.parts := by
    rw [(content_eq_shape_iff_perm_eq_one _).mpr (perm_permToTHC _ 1), decComp_parts]; rfl
  have hS4 : ex53Tab4 ∈ itFinset [(3 : ℕ+), 2] (partitionToComp mu) :=
    mem_itFinset.mpr fun c ↦ by
      rw [content_eq_sum_count_tabRowList,
        show (∑ i : Fin [(3 : ℕ+), 2].length, _) =
          ∑ i : Fin 2, (tabRowList ex53Tab4.1 i).count c.1 from rfl, Fin.sum_univ_two, hμval c]
      simp only [ex53Tab4, tabRowList_mkBoundedITFromRows]
      rcases (show c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 ∨ c.1 = 3 ∨ c.1 = 4 by have := hc5 c; omega) with
        h | h | h | h | h <;> simp [h]
  have hS4nb : ∀ i j, ¬ IsBadCell ex53Tab4.1 i j := by
    rintro i j ⟨hij, hi1, hdisj⟩; rcases mem_compDiagramList.mp hij with ⟨hi, hj⟩
    have hi1' : i = 1 := by dsimp at hi; omega
    subst hi1'
    rcases (show j = 0 ∨ j = 1 by dsimp at hj; omega) with rfl | rfl <;>
      rcases hdisj with hno | hle <;> first
      | exact hno (by decide)
      | (rw [ex53Tab4, mkBoundedITFromRows_val', mkBoundedITFromRows_val'] at hle;
          exact absurd hle (by decide))
  have hp₄ : p₄ ∈ pairSetSym part32 mu :=
    mem_pairSetSym.mpr ⟨mem_pairSetSymBig.mpr ⟨hT4δ, hT4c, hS4⟩, hS4nb⟩
  have hsgn14 : p₄.2.1.sgn = -p₁.2.1.sgn := by
    rw [p₄.2.1.sgn_eq, p₁.2.1.sgn_eq, perm_permToTHC, perm_permToTHC, map_one,
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]; rfl
  exact ⟨hp₁, hp₂, htheta2, (congrArg (fun q ↦ q.2.1.sgn) htheta2).symm.trans (theta_sgn hp₂),
    hp₄, hsgn14, rho_mem hp₁, rho_sgn hne hp₁, rho_involutive part32 mu p₁⟩

/-- Tableau `[[0], [1], [2]]` of shape `[1, 1, 1]` and content `(1, 1, 1)`. -/
def ex3Tab1 : BoundedIT (partitionToComp (TauCeti.Nat.Partition.ones 3)).length [(1 : ℕ+), 1, 1] :=
  mkBoundedITFromRows _ [(1 : ℕ+), 1, 1] ![[0], [1], [2]] (by decide) (by decide)
    (fun i₁ i₂ h ↦ by revert h; fin_cases i₁ <;> fin_cases i₂ <;> decide)
    (fun i x hx ↦ by fin_cases i <;> (simp [partitionToComp_ones] at hx ⊢; omega))

/-- Tableau `[[0], [1, 2]]` of shape `[1, 2]` and content `(1, 1, 1)`. -/
def ex3Tab2 : BoundedIT (partitionToComp (TauCeti.Nat.Partition.ones 3)).length [(1 : ℕ+), 2] :=
  mkBoundedITFromRows _ [(1 : ℕ+), 2] ![[0], [1, 2]] (by decide) (by decide)
    (fun i₁ i₂ h ↦ by revert h; fin_cases i₁ <;> fin_cases i₂ <;> decide)
    (fun i x hx ↦ by fin_cases i <;> (simp [partitionToComp_ones] at hx ⊢; omega))

private lemma perm_fin2_eq_one_of_sign_one {σ : Equiv.Perm (Fin 2)} (h : σ.sign = 1) : σ = 1 := by
  by_cases h0 : σ 0 = 0
  · ext x; fin_cases x
    · exact congrArg Fin.val h0
    · have hne := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
      generalize hy : σ 1 = y; fin_cases y <;> simp_all
  · have hsw : σ = Equiv.swap 0 1 := by
      have h01 : σ 0 = 1 := by generalize hy : σ 0 = y; fin_cases y <;> simp_all
      have h10 : σ 1 = 0 := by
        have hne := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
        generalize hy : σ 1 = y; fin_cases y <;> simp_all
      ext x; fin_cases x <;> simp [h01, h10]
    rw [hsw, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at h; exact absurd h (by decide)

private lemma shape3_eq_of_sgn_one {γ : List ℕ+} (hwt : NSym.compWeight γ = 3)
    {T : THC γ} (hδ : ∀ i, 0 ≤ T.delta i) (hsgn : T.sgn = 1)
    {α : List ℕ+} (hα : α = [(1 : ℕ+), 2] ∨ α = [(2 : ℕ+), 1]) (hTc : T.content = α) :
    γ = α := by
  cases γ with
  | nil => simp at hwt
  | cons a l1 => cases l1 with
    | nil =>
      simp only [NSym.compWeight_cons, NSym.compWeight_nil, add_zero] at hwt
      obtain rfl : a = 3 := PNat.eq hwt
      have hT1 : T.perm = 1 := Equiv.Perm.ext fun x ↦ Fin.ext (by
        have := x.2; have := (T.perm x).2; dsimp at *; omega)
      have h1 := (content_eq_shape_iff_perm_eq_one T).mpr hT1
      rcases hα with rfl | rfl <;> exact absurd (h1.symm.trans hTc) (by decide)
    | cons b l2 => cases l2 with
      | nil =>
        exact ((content_eq_shape_iff_perm_eq_one T).mpr
          (perm_fin2_eq_one_of_sign_one (T.sgn_eq ▸ hsgn))).symm.trans hTc
      | cons c l3 => cases l3 with
        | cons d l4 =>
          have h4 := a.pos; have h5 := b.pos; have h6 := c.pos; have h7 := d.pos
          simp only [NSym.compWeight_cons] at hwt; omega
        | nil =>
          exfalso
          have hsum : a.val + b.val + c.val = 3 := by
            simpa [NSym.compWeight_cons, NSym.compWeight_nil, Nat.add_assoc] using hwt
          have ha := a.pos; have hb := b.pos; have hc := c.pos
          obtain rfl : a = 1 := PNat.eq (by change a.val = 1; omega)
          obtain rfl : b = 1 := PNat.eq (by change b.val = 1; omega)
          obtain rfl : c = 1 := PNat.eq (by change c.val = 1; omega)
          have hfl : NSym.flattenIntList [T.delta 0, T.delta 1, T.delta 2] = α := by
            simpa [TunnelHookCovering.content_def, NSym.flattenIntSeq_def,
              List.ofFn_succ, List.ofFn_zero] using hTc
          have h0 : T.delta 0 = 1 + (T.perm 0 : ℕ) := by rw [T.delta_eq]; simp
          have h1 : T.delta 1 = (T.perm 1 : ℕ) := by rw [T.delta_eq]; simp
          have h2 : T.delta 2 = (T.perm 2 : ℕ) - 1 := by rw [T.delta_eq]; simp; omega
          have h2ge := hδ 2
          have hne01 : (T.perm 0 : ℕ) ≠ (T.perm 1 : ℕ) :=
            fun h ↦ absurd (T.perm.injective (Fin.ext h)) (by decide : (0 : Fin 3) ≠ 1)
          have hne02 : (T.perm 0 : ℕ) ≠ (T.perm 2 : ℕ) :=
            fun h ↦ absurd (T.perm.injective (Fin.ext h)) (by decide : (0 : Fin 3) ≠ 2)
          have hne12 : (T.perm 1 : ℕ) ≠ (T.perm 2 : ℕ) :=
            fun h ↦ absurd (T.perm.injective (Fin.ext h)) (by decide : (1 : Fin 3) ≠ 2)
          have hp0 : (T.perm 0 : ℕ) < 3 := (T.perm 0).2
          have hp1 : (T.perm 1 : ℕ) < 3 := (T.perm 1).2
          have hp2 : (T.perm 2 : ℕ) < 3 := (T.perm 2).2
          have hnot_sw12 : ¬ ((T.perm 0 : ℕ) = 0 ∧ (T.perm 1 : ℕ) = 2 ∧ (T.perm 2 : ℕ) = 1) := by
            rintro ⟨p0, p1, p2⟩
            have hTsw : T.perm = Equiv.swap (1 : Fin 3) 2 := by
              ext x; change (T.perm x : ℕ) = ((Equiv.swap (1 : Fin 3) 2) x : ℕ)
              fin_cases x <;> assumption
            rw [T.sgn_eq, hTsw, Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)] at hsgn
            exact absurd hsgn (by decide)
          have hnot_sw01 : ¬ ((T.perm 0 : ℕ) = 1 ∧ (T.perm 1 : ℕ) = 0 ∧ (T.perm 2 : ℕ) = 2) := by
            rintro ⟨p0, p1, p2⟩
            have hTsw : T.perm = Equiv.swap (0 : Fin 3) 1 := by
              ext x; change (T.perm x : ℕ) = ((Equiv.swap (0 : Fin 3) 1) x : ℕ)
              fin_cases x <;> assumption
            rw [T.sgn_eq, hTsw, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)] at hsgn
            exact absurd hsgn (by decide)
          have hpair : ((T.perm 0 : ℕ) = 0 ∧ (T.perm 1 : ℕ) = 1 ∧ (T.perm 2 : ℕ) = 2) ∨
              ((T.perm 0 : ℕ) = 2 ∧ (T.perm 1 : ℕ) = 0 ∧ (T.perm 2 : ℕ) = 1) := by
            by_contra hno
            by_cases h00 : (T.perm 0 : ℕ) = 0
            · exact hnot_sw12 ⟨h00, by omega, by omega⟩
            · exact hnot_sw01 ⟨by omega, by omega, by omega⟩
          rcases hpair with ⟨p0, p1, p2⟩ | ⟨p0, p1, p2⟩ <;>
            (rw [h0, h1, h2, p0, p1, p2] at hfl; rcases hα with rfl | rfl <;>
              exact absurd hfl (by decide))

/-- **End-to-end 3-step alternating-path witness for `rho`**: for `λ = (2, 1)` and `μ = (1, 1, 1)`,
starting at `p₁ ∈ D_{λ,μ}`, `psiPair p₁ = p₂ ∈ E_{λ,μ} \ D_{λ,μ}`,
`theta p₂ = p₃ ∈ E_{λ,μ} \ D_{λ,μ}`, `psiPair p₃ ∈ D_{λ,μ}`, and `rho lam mu p₁ = psiPair p₃`
with reversed sign. -/
theorem rho_three_step_witness :
    let mu := TauCeti.Nat.Partition.ones 3
    let p₁ : WeightedTHCITPair 3 (partitionToComp mu).length :=
      ⟨⟨[(1 : ℕ+), 1, 1], NSym.mem_compsOfWeight_iff.mpr (by simp)⟩,
        permToTHC _ (Equiv.swap (1 : Fin 3) 2), ex3Tab1⟩
    let p₂ : WeightedTHCITPair 3 (partitionToComp mu).length :=
      ⟨⟨[(1 : ℕ+), 2], NSym.mem_compsOfWeight_iff.mpr (by simp)⟩, permToTHC _ 1, ex3Tab2⟩
    let p₃ : WeightedTHCITPair 3 (partitionToComp mu).length :=
      ⟨⟨[(1 : ℕ+), 2], NSym.mem_compsOfWeight_iff.mpr (by simp)⟩,
        permToTHC _ (Equiv.swap (0 : Fin 2) 1), ex3Tab2⟩
    p₁ ∈ pairSetSym part21 mu ∧
      psiPair p₁ = p₂ ∧
      p₂ ∈ pairSetSymBig part21 mu \ pairSetSym part21 mu ∧
      theta part21 mu p₂ = p₃ ∧
      psiPair p₃ ∈ pairSetSym part21 mu ∧
      rho part21 mu p₁ = psiPair p₃ ∧
      (rho part21 mu p₁).2.1.sgn = -p₁.2.1.sgn := by
  intro mu p₁ p₂ p₃
  have hμ : partitionToComp mu = [(1 : ℕ+), 1, 1] := partitionToComp_ones 3
  have hne : part21 ≠ mu := fun h ↦ by
    have hmem : (2 : ℕ) ∈ part21.parts := by simp [part21]
    rw [congrArg Nat.Partition.parts h, TauCeti.Nat.Partition.ones_parts] at hmem; simp at hmem
  have hm12 : (↑([1, 2] : List ℕ) : Multiset ℕ) = part21.parts := by
    change (1 ::ₘ {2} : Multiset ℕ) = 2 ::ₘ {1}; exact Multiset.pair_comm 1 2
  have hc3 (c : Fin (partitionToComp mu).length) : c.1 < 3 :=
    lt_of_lt_of_eq c.2 (congrArg List.length hμ)
  have hμval (c : Fin (partitionToComp mu).length) : (partitionToComp mu)[c].val = 1 := by
    rw [Fin.getElem_fin]; simp only [hμ]
    rcases (show c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 by have := hc3 c; omega) with h | h | h <;> simp [h]
  have hT1δ : ∀ i : Fin 3, 0 ≤ p₁.2.1.delta i := fun i ↦ by
    rw [p₁.2.1.delta_eq, perm_permToTHC]; fin_cases i <;> decide
  have hT1c : p₁.2.1.content = [(1 : ℕ+), 2] := by
    rw [TunnelHookCovering.content_def, NSym.flattenIntSeq_def,
      show List.ofFn p₁.2.1.delta = [p₁.2.1.delta 0, p₁.2.1.delta 1, p₁.2.1.delta 2] from rfl]
    simp only [p₁.2.1.delta_eq]; decide
  have hS1 : ex3Tab1 ∈ itFinset [(1 : ℕ+), 1, 1] (partitionToComp mu) :=
    mem_itFinset.mpr fun c ↦ by
      rw [content_eq_sum_count_tabRowList,
        show (∑ i : Fin [(1 : ℕ+), 1, 1].length, _) =
          ∑ i : Fin 3, (tabRowList ex3Tab1.1 i).count c.1 from rfl, Fin.sum_univ_three, hμval c]
      simp only [ex3Tab1, tabRowList_mkBoundedITFromRows]
      rcases (show c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 by have := hc3 c; omega) with h | h | h <;> simp [h]
  have hp₁ : p₁ ∈ pairSetSym part21 mu :=
    mem_pairSetSym.mpr ⟨mem_pairSetSymBig.mpr
      ⟨hT1δ, by rw [hT1c, decComp_parts]; exact hm12, hS1⟩,
      fun i j ⟨hij, hi1, hdisj⟩ ↦ by
        rcases mem_compDiagramList.mp hij with ⟨hi, hj⟩
        have hj0 : j = 0 := by
          rcases (show i = 1 ∨ i = 2 by dsimp [p₁] at hi; omega) with rfl | rfl <;>
            (dsimp [p₁] at hj; omega)
        subst hj0; rcases hdisj with hno | hle
        · exact hno (firstCol_mem_compDiagramList (by omega))
        · exact not_lt_of_ge hle (ex3Tab1.1.firstCol_strict (by omega) hij)⟩
  have hS2 : ex3Tab2 ∈ itFinset [(1 : ℕ+), 2] (partitionToComp mu) :=
    mem_itFinset.mpr fun c ↦ by
      rw [content_eq_sum_count_tabRowList,
        show (∑ i : Fin [(1 : ℕ+), 2].length, _) =
          ∑ i : Fin 2, (tabRowList ex3Tab2.1 i).count c.1 from rfl, Fin.sum_univ_two, hμval c]
      simp only [ex3Tab2, tabRowList_mkBoundedITFromRows]
      rcases (show c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 by have := hc3 c; omega) with h | h | h <;> simp [h]
  have hbad2 : IsBadCell ex3Tab2.1 1 1 := ⟨by decide, le_rfl, Or.inl (by decide)⟩
  have hp₂ : p₂ ∈ pairSetSymBig part21 mu \ pairSetSym part21 mu :=
    Finset.mem_sdiff.mpr ⟨mem_pairSetSymBig.mpr
      ⟨fun i ↦ by rw [p₂.2.1.delta_eq, perm_permToTHC]; fin_cases i <;> decide,
       by rw [(content_eq_shape_iff_perm_eq_one _).mpr (perm_permToTHC _ 1), decComp_parts]
          exact hm12, hS2⟩,
      fun hD ↦ (mem_pairSetSym.mp hD).2 1 1 hbad2⟩
  have hpsi1 : psiPair p₁ = p₂ := by
    have hp1E := (mem_pairSetSym.mp hp₁).1
    have hqE := psiPair_mem_pairSetSymBig hp1E
    have hqsgn := psiPair_sgn_of_mem_pairSetSymBig hne hp1E
    have hS1pos (c : Fin (partitionToComp mu).length) : 0 < p₁.2.2.1.content c :=
      (mem_itFinset.mp hS1 c) ▸ (partitionToComp mu)[c].pos
    have hk1 : 0 < tailSplitK p₁.2.1 p₁.2.2 := Nat.pos_of_ne_zero fun hk0 ↦ by
      have h := (tailSplitK_eq_zero_iff (T := p₁.2.1) (S := p₁.2.2) hT1δ hS1pos).mp hk0
      rw [hT1c] at h; have := congrArg List.length h; simp [hμ] at this
    have hqpos := psiPair_of_pos (p := p₁) hT1δ hS1pos hk1
    rcases hq : psiPair p₁ with ⟨⟨γ, hγ⟩, T, S⟩
    rw [hq] at hqE hqsgn hqpos; dsimp only at hqE hqsgn hqpos
    have hTsgn : T.sgn = 1 := by
      have h1 : p₁.2.1.sgn = -1 := by
        rw [p₁.2.1.sgn_eq, perm_permToTHC, Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
      rw [hqsgn, h1]; rfl
    have hTc : T.content = [(1 : ℕ+), 2] := hqpos.2.1.trans hT1c
    have hSit := (mem_pairSetSymBig.mp hqE).2.2
    have hγ_eq : γ = [(1 : ℕ+), 2] := shape3_eq_of_sgn_one
      (NSym.mem_compsOfWeight_iff.mp hγ) hqpos.2.2.2.2.1 hTsgn (Or.inl rfl) hTc
    subst hγ_eq
    have hT_eq : T = permToTHC _ 1 := (thc_self_unique [(1 : ℕ+), 2] ▸ mem_singleton).mp
      ((mem_thcSet_iff _ _ T).mpr ⟨hqpos.2.2.2.2.1, hTc⟩)
    have hS_eq : S = ex3Tab2 := by
      have hcnt (k : ℕ) (hk : k < 3) : S.1.content k = 1 := by
        have hk' : k < (partitionToComp mu).length := by rw [hμ]; exact hk
        have := mem_itFinset.mp hSit ⟨k, hk'⟩; rwa [hμval ⟨k, hk'⟩] at this
      have h00 : S.1 0 0 = 0 := by
        have hpos0 : 0 < #{c ∈ compDiagramList [(1 : ℕ+), 2] | S.1 c.1 c.2 = 0} := by
          rw [← ImmaculateTableau.content_apply, hcnt 0 (by omega)]; omega
        obtain ⟨⟨r, col⟩, hrc⟩ := Finset.card_pos.mp hpos0
        rcases mem_filter.mp hrc with ⟨hcell, hval⟩; dsimp only at hval
        have hr0 : r = 0 := by have := S.1.entry_ge_row hcell; omega
        subst hr0; have hc1 := (mem_compDiagramList.mp hcell).2; dsimp at hc1
        have hcol0 : col = 0 := by omega
        subst hcol0; exact hval
      have h11 : S.1 1 1 = 2 := by
        have hpos2 : 0 < #{c ∈ compDiagramList [(1 : ℕ+), 2] | S.1 c.1 c.2 = 2} := by
          rw [← ImmaculateTableau.content_apply, hcnt 2 (by omega)]; omega
        obtain ⟨⟨r, col⟩, hrc⟩ := Finset.card_pos.mp hpos2
        rcases mem_filter.mp hrc with ⟨hcell, hval⟩; dsimp only at hval
        rcases mem_compDiagramList.mp hcell with ⟨hr, hc⟩
        have hr1 : r = 1 := by
          rcases (show r = 0 ∨ r = 1 by dsimp at hr; omega) with rfl | rfl
          · have : col = 0 := by dsimp at hc; omega
            subst this; omega
          · rfl
        subst hr1
        have h11m : (1, 1) ∈ compDiagramList [(1 : ℕ+), 2] := by decide
        have hle := S.1.row_weak_of_le (show col ≤ 1 by dsimp at hc; omega) h11m
        have hlt : S.1 1 1 < 3 := lt_of_lt_of_eq (S.2 1 1 h11m) (congrArg List.length hμ)
        omega
      have h10 : S.1 1 0 = 1 := by
        have hpos1 : 0 < #{c ∈ compDiagramList [(1 : ℕ+), 2] | S.1 c.1 c.2 = 1} := by
          rw [← ImmaculateTableau.content_apply, hcnt 1 (by omega)]; omega
        obtain ⟨⟨r, col⟩, hrc⟩ := Finset.card_pos.mp hpos1
        rcases mem_filter.mp hrc with ⟨hcell, hval⟩; dsimp only at hval
        rcases mem_compDiagramList.mp hcell with ⟨hr, hc⟩
        rcases (show r = 0 ∨ r = 1 by dsimp at hr; omega) with rfl | rfl
        · have : col = 0 := by dsimp at hc; omega
          subst this; omega
        · rcases (show col = 0 ∨ col = 1 by dsimp at hc; omega) with rfl | rfl <;> omega
      refine Subtype.ext (ImmaculateTableau.ext_apply fun i j ↦ ?_)
      by_cases hij : (i, j) ∈ compDiagramList [(1 : ℕ+), 2]
      · rcases mem_compDiagramList.mp hij with ⟨hi, hj⟩
        rw [ex3Tab2, mkBoundedITFromRows_val']
        rcases (show i = 0 ∨ i = 1 by dsimp at hi; omega) with rfl | rfl
        · have hj0 : j = 0 := by dsimp at hj; omega
          subst hj0; simp [h00]
        · rcases (show j = 0 ∨ j = 1 by dsimp at hj; omega) with rfl | rfl <;> simp [*]
      · exact (S.1.zeros hij).trans (ex3Tab2.1.zeros hij).symm
    subst hT_eq; subst hS_eq; rfl
  have htheta2 : theta part21 mu p₂ = p₃ := by
    rw [theta_of_mem hp₂]
    have hmin : minBadCol ex3Tab2.1 (exists_badCell_of_mem_sdiff hp₂) = 1 :=
      minBadCol_eq_of_spec _ ⟨1, hbad2⟩ fun i j hj hbc ↦ by
        have h1 := one_le_minBadCol ex3Tab2.1 ⟨i, j, hbc⟩
        exact not_isBadCell_of_lt_minBadCol ⟨i, j, hbc⟩ (by omega) hbc
    have hmax : maxBadRow ex3Tab2.1 (exists_badCell_of_mem_sdiff hp₂) = 1 :=
      maxBadRow_eq_of_spec _ (hmin.symm ▸ hbad2) fun i hi hbc ↦ by
        have := (mem_compDiagramList.mp hbc.1).1; dsimp at this; omega
    exact theta_twoRow_eq (a := 1) (hwt := by decide) ex3Tab2 _ hmin hmax
  have hp₃E : p₃ ∈ pairSetSymBig part21 mu :=
    (Finset.mem_sdiff.mp (htheta2 ▸ theta_mem_sdiff hp₂)).1
  have hpsi3D : psiPair p₃ ∈ pairSetSym part21 mu := by
    have hqE := psiPair_mem_pairSetSymBig hp₃E
    have hqsgn := psiPair_sgn_of_mem_pairSetSymBig hne hp₃E
    have hT3δ := (mem_pairSetSymBig.mp hp₃E).1
    have hS3pos (c : Fin (partitionToComp mu).length) : 0 < p₃.2.2.1.content c :=
      (mem_itFinset.mp hS2 c) ▸ (partitionToComp mu)[c].pos
    have hT3c : p₃.2.1.content = [(2 : ℕ+), 1] := by
      rw [TunnelHookCovering.content_def, NSym.flattenIntSeq_def,
        show List.ofFn p₃.2.1.delta = [p₃.2.1.delta 0, p₃.2.1.delta 1] from rfl]
      simp only [p₃.2.1.delta_eq]; decide
    have hk3 : 0 < tailSplitK p₃.2.1 p₃.2.2 := Nat.pos_of_ne_zero fun hk0 ↦ by
      have h := (tailSplitK_eq_zero_iff (T := p₃.2.1) (S := p₃.2.2) hT3δ hS3pos).mp hk0
      rw [hT3c] at h; have := congrArg List.length h; simp [hμ] at this
    have hqpos := psiPair_of_pos (p := p₃) hT3δ hS3pos hk3
    rcases hq : psiPair p₃ with ⟨⟨γ, hγ⟩, T, S⟩
    rw [hq] at hqE hqsgn hqpos; dsimp only at hqE hqsgn hqpos
    have hTsgn : T.sgn = 1 := by
      have h3 : p₃.2.1.sgn = -1 := by
        rw [p₃.2.1.sgn_eq, perm_permToTHC, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
      rw [hqsgn, h3]; rfl
    have hγ_eq : γ = [(2 : ℕ+), 1] := shape3_eq_of_sgn_one
      (NSym.mem_compsOfWeight_iff.mp hγ) hqpos.2.2.2.2.1 hTsgn (Or.inr rfl)
      (hqpos.2.1.trans hT3c)
    subst hγ_eq
    refine mem_pairSetSym.mpr ⟨hqE, fun i j ⟨hij, hi1, hdisj⟩ ↦ ?_⟩
    rcases mem_compDiagramList.mp hij with ⟨hi, hj⟩
    have hi1' : i = 1 := by dsimp at hi; omega
    subst hi1'; have hj0 : j = 0 := by dsimp at hj; omega
    subst hj0; rcases hdisj with hno | hle
    · exact hno (firstCol_mem_compDiagramList (α := [(2 : ℕ+), 1]) (by decide))
    · exact not_lt_of_ge hle (S.1.firstCol_strict (by omega) hij)
  have hrho : rho part21 mu p₁ = psiPair p₃ := by
    rw [rho, ite_eq_right hne,
      Combinatorics.garsiaMilneFinsetInvolution_eq_aux _ _ _ _ _ hp₁
        (pairSetSym_subset_pairSetSymBig part21 mu),
      Combinatorics.garsiaMilneFinsetAux_of_notMem_right _ _ _ _ _
        ((mem_pairSetSym.mp hp₁).1) (by rw [hpsi1]; exact (Finset.mem_sdiff.mp hp₂).2),
      hpsi1, htheta2,
      Combinatorics.garsiaMilneFinsetAux_of_mem_right _ _ _ _ _ hp₃E hpsi3D]
  exact ⟨hp₁, hpsi1, hp₂, htheta2, hpsi3D, hrho, rho_sgn hne hp₁⟩

end Witnesses

end Papers.arxiv_2511_18156
