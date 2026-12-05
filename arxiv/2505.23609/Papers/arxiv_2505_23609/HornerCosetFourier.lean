module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando Bellante, Martin Plávala,
   Alessandro Luongo, "The Generalized Skew Spectrum of Graphs", arXiv:2505.23609 (v1),
   https://arxiv.org/abs/2505.23609. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.RepresentationTheory.Symmetric.SubgroupFourierSparsity
public import Papers.arxiv_2505_23609.Defs
import TauCeti.Combinatorics.Young.Corner
import TauCeti.Combinatorics.Young.StandardTableau.Corner
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Constructive $O(n^3)$ Fast Coset YOR Fourier Transform on $S_n / S_{n-2}$

Implements the constructive two-stage sparse coset Young orthogonal Fourier transform
`hornerCosetFourier` on right-$S_{n-2}$-invariant functions, proves exact agreement with
`Representation.normalizedFourierTransform` (`hornerCosetFourier_eq_normalizedFourierTransform`),
and establishes the explicit $O(n^3)$ arithmetic operation bound `hornerCosetFourierOps_le`
($\le 45 n^3$ for $n \ge 4$), proved under standard Lean axioms.
-/

public section
open scoped BigOperators InnerProductSpace
namespace Papers.arxiv_2505_23609
open Equiv (Perm swap)
open Representation
open TauCeti (StandardYoungTableau)

section FastCosetFourier

private lemma basisFun_sum_repr {κ : Type*} [Fintype κ]
    (x : EuclideanSpace ℂ κ) :
    x = ∑ T : κ, ⟪EuclideanSpace.basisFun κ ℂ T, x⟫_ℂ • EuclideanSpace.basisFun κ ℂ T := by
  classical
  let b := EuclideanSpace.basisFun κ ℂ
  conv_lhs => rw [← b.sum_repr' x]

private def entryCell {n : ℕ} {lam : n.Partition}
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) (k : Fin n) :
    ↥(YoungDiagram.ofPartition lam).cells :=
  T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)

private def lastCell {m : ℕ} {lam : (m + 2).Partition}
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    ↥(YoungDiagram.ofPartition lam).cells :=
  entryCell T (Fin.last (m + 1))

private noncomputable def branchSet {m : ℕ} (lam : (m + 2).Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    Finset (StandardYoungTableau (YoungDiagram.ofPartition lam)) := by
  classical
  exact Finset.univ.filter fun T' ↦ lastCell T' = lastCell T

private noncomputable def rowZeroViolationSet {n : ℕ} (lam : n.Partition) (k : ℕ)
    (hk : k + 1 < n) :
    Finset (StandardYoungTableau (YoungDiagram.ofPartition lam)) := by
  classical
  exact Finset.univ.filter fun T' ↦
    (entryCell T' ⟨k, by omega⟩).1.1 ≠ 0 ∨ (entryCell T' ⟨k + 1, hk⟩).1.1 ≠ 0

private noncomputable def swapColSupport {n : ℕ} (lam : n.Partition) (k : ℕ) (hk : k + 1 < n)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    Finset (StandardYoungTableau (YoungDiagram.ofPartition lam)) := by
  classical
  exact Finset.univ.filter fun T' ↦
    ⟪lam.spechtUnitaryRep (swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)
        (EuclideanSpace.basisFun _ ℂ T),
      EuclideanSpace.basisFun _ ℂ T'⟫_ℂ ≠ 0

private lemma spechtUnitaryRep_swap_succ_eq_self_of_row_zero {n : ℕ} (lam : n.Partition)
    (k : ℕ) (hk : k + 1 < n) (T' : StandardYoungTableau (YoungDiagram.ofPartition lam))
    (hk0 : (entryCell T' ⟨k, by omega⟩).1.1 = 0)
    (hk1 : (entryCell T' ⟨k + 1, hk⟩).1.1 = 0) :
    lam.spechtUnitaryRep (swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)
        (EuclideanSpace.basisFun _ ℂ T') =
      EuclideanSpace.basisFun _ ℂ T' := by
  let D := YoungDiagram.ofPartition lam
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau D) ℂ
  let c₀ := entryCell T' ⟨k, by omega⟩
  let c₁ := entryCell T' ⟨k + 1, hk⟩
  have hTc₀ : (T' c₀).1 = k := congrArg Fin.val (T'.toTableau.apply_symm_apply _)
  have hTc₁ : (T' c₁).1 = k + 1 := congrArg Fin.val (T'.toTableau.apply_symm_apply _)
  have hc₀_mem : (0, c₀.1.2) ∈ D := by rw [← hk0]; exact c₀.2
  have hc₁_mem : (0, c₁.1.2) ∈ D := by rw [← hk1]; exact c₁.2
  have hc₀_eq : c₀ = ⟨(0, c₀.1.2), hc₀_mem⟩ := Subtype.ext (Prod.ext hk0 rfl)
  have hc₁_eq : c₁ = ⟨(0, c₁.1.2), hc₁_mem⟩ := Subtype.ext (Prod.ext hk1 rfl)
  have hlt : c₀.1.2 < c₁.1.2 := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have : c₁ = c₀ := by rw [hc₀_eq, hc₁_eq]; exact Subtype.ext (Prod.ext rfl heq)
      rw [this, hTc₀] at hTc₁; omega
    · have hst : (T' ⟨(0, c₁.1.2), hc₁_mem⟩).1 < (T' ⟨(0, c₀.1.2), hc₀_mem⟩).1 :=
        T'.row_strict hgt hc₀_mem
      rw [← hc₁_eq, ← hc₀_eq, hTc₁, hTc₀] at hst; omega
  have hj1 : c₁.1.2 = c₀.1.2 + 1 := by
    by_contra hne
    have hmid : (0, c₀.1.2 + 1) ∈ D := D.up_left_mem le_rfl (by omega) hc₁_mem
    have hst1 : (T' ⟨(0, c₀.1.2), hc₀_mem⟩).1 < (T' ⟨(0, c₀.1.2 + 1), hmid⟩).1 :=
      T'.row_strict (Nat.lt_succ_self _) hmid
    have hst2 : (T' ⟨(0, c₀.1.2 + 1), hmid⟩).1 < (T' ⟨(0, c₁.1.2), hc₁_mem⟩).1 :=
      T'.row_strict (by omega) hc₁_mem
    rw [← hc₀_eq] at hst1; rw [← hc₁_eq] at hst2; rw [hTc₀] at hst1; rw [hTc₁] at hst2; omega
  have hcont : (YoungDiagram.cellContent c₁.1 : ℂ) -
      (YoungDiagram.cellContent c₀.1 : ℂ) = 1 := by
    have p0 : c₀.1 = (0, c₀.1.2) := Prod.ext hk0 rfl
    have p1 : c₁.1 = (0, c₀.1.2 + 1) := Prod.ext hk1 hj1
    rw [p0, p1]; simp [YoungDiagram.cellContent_def]
  set s := swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩
  set u := lam.spechtUnitaryRep s (bℂ T')
  have hdiag : ⟪u, bℂ T'⟫_ℂ = 1 := by
    have hd := Nat.Partition.spechtUnitaryRep_swap_succ_diag_inner lam k hk T'
    change ⟪u, bℂ T'⟫_ℂ =
      ((YoungDiagram.cellContent c₁.1 : ℂ) - (YoungDiagram.cellContent c₀.1 : ℂ))⁻¹ at hd
    rw [hd, hcont, inv_one]
  have huu : ⟪u, u⟫_ℂ = 1 := by
    rw [Nat.Partition.spechtUnitaryRep_isUnitary,
      (orthonormal_iff_ite.mp bℂ.orthonormal) T' T']; simp
  have hbb : ⟪bℂ T', bℂ T'⟫_ℂ = 1 := by
    rw [(orthonormal_iff_ite.mp bℂ.orthonormal) T' T']; simp
  have hbu : ⟪bℂ T', u⟫_ℂ = 1 := by
    rw [← inner_conj_symm, hdiag, map_one]
  have hdiff : ⟪u - bℂ T', u - bℂ T'⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, huu, hdiag, hbu, hbb]; ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)

private noncomputable def sparseSwapColumn {n : ℕ} (lam : n.Partition) (k : ℕ) (hk : k + 1 < n)
    (T' : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)) :=
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  ∑ T'' ∈ swapColSupport lam k hk T',
    ⟪bℂ T'', lam.spechtUnitaryRep (swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) (bℂ T')⟫_ℂ • bℂ T''

private lemma sparseSwapColumn_eq {n : ℕ} (lam : n.Partition) (k : ℕ) (hk : k + 1 < n)
    (T' : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    sparseSwapColumn lam k hk T' =
      lam.spechtUnitaryRep (swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)
        (EuclideanSpace.basisFun _ ℂ T') := by
  classical
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  set s := swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩
  conv_rhs => rw [basisFun_sum_repr (lam.spechtUnitaryRep s (bℂ T'))]
  rw [sparseSwapColumn, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (· ∈ swapColSupport lam k hk T')]
  have h0 : ∑ T'' ∈ Finset.univ.filter (· ∉ swapColSupport lam k hk T'),
      ⟪bℂ T'', lam.spechtUnitaryRep s (bℂ T')⟫_ℂ • bℂ T'' = 0 := by
    refine Finset.sum_eq_zero fun T'' hT'' ↦ ?_
    have hnot : ¬ (⟪lam.spechtUnitaryRep s (bℂ T'), bℂ T''⟫_ℂ ≠ 0) :=
      fun hc ↦ (Finset.mem_filter.mp hT'').2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    have hconj : ⟪bℂ T'', lam.spechtUnitaryRep s (bℂ T')⟫_ℂ = 0 := by
      rw [← inner_conj_symm, not_not.mp hnot, map_zero]
    rw [hconj, zero_smul]
  have hfilt : Finset.univ.filter (· ∈ swapColSupport lam k hk T') =
      swapColSupport lam k hk T' := by ext x; simp
  rw [h0, add_zero, hfilt]

private noncomputable def sparseSwapMul {n : ℕ} (lam : n.Partition) (k : ℕ) (hk : k + 1 < n)
    (v : EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))) :
    EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)) :=
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  v + ∑ T' ∈ rowZeroViolationSet lam k hk,
    ⟪bℂ T', v⟫_ℂ • (sparseSwapColumn lam k hk T' - bℂ T')

private lemma sparseSwapMul_eq {n : ℕ} (lam : n.Partition) (k : ℕ) (hk : k + 1 < n)
    (v : EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))) :
    sparseSwapMul lam k hk v =
      lam.spechtUnitaryRep (swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) v := by
  classical
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  set s := swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩
  have hv : v = ∑ T', ⟪bℂ T', v⟫_ℂ • bℂ T' := basisFun_sum_repr v
  have hsv : lam.spechtUnitaryRep s v =
      ∑ T', ⟪bℂ T', v⟫_ℂ • lam.spechtUnitaryRep s (bℂ T') := by
    conv_lhs => rw [hv]
    simp [map_sum, map_smul]
  rw [sparseSwapMul, hsv]
  nth_rw 1 [hv]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ rowZeroViolationSet lam k hk)]
  conv_rhs => rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (· ∈ rowZeroViolationSet lam k hk)]
  have hfilt : Finset.univ.filter (· ∈ rowZeroViolationSet lam k hk) =
      rowZeroViolationSet lam k hk := by ext x; simp
  rw [hfilt]
  have hfix : ∑ T' ∈ Finset.univ.filter (· ∉ rowZeroViolationSet lam k hk),
      ⟪bℂ T', v⟫_ℂ • lam.spechtUnitaryRep s (bℂ T') =
      ∑ T' ∈ Finset.univ.filter (· ∉ rowZeroViolationSet lam k hk),
        ⟪bℂ T', v⟫_ℂ • bℂ T' := by
    refine Finset.sum_congr rfl fun T' hT' ↦ ?_
    have hnot := (Finset.mem_filter.mp hT').2
    simp only [rowZeroViolationSet, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, Decidable.not_not] at hnot
    rw [spechtUnitaryRep_swap_succ_eq_self_of_row_zero lam k hk T' hnot.1 hnot.2]
  rw [hfix]
  have hcomb : (∑ T' ∈ rowZeroViolationSet lam k hk, ⟪bℂ T', v⟫_ℂ • bℂ T') +
      ∑ T' ∈ rowZeroViolationSet lam k hk,
        ⟪bℂ T', v⟫_ℂ • (sparseSwapColumn lam k hk T' - bℂ T') =
      ∑ T' ∈ rowZeroViolationSet lam k hk,
        ⟪bℂ T', v⟫_ℂ • lam.spechtUnitaryRep s (bℂ T') := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T' _ ↦ ?_
    rw [← smul_add, add_sub_cancel, sparseSwapColumn_eq]
  rw [add_assoc, add_comm (∑ T' ∈ Finset.univ.filter (· ∉ rowZeroViolationSet lam k hk), _),
    ← add_assoc, hcomb]

private noncomputable def innerBranchVec {m : ℕ} (lam : (m + 2).Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    Fin (m + 1) → EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)) :=
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  Fin.reverseInduction (bℂ T) fun b u ↦
    ∑ T' ∈ branchSet lam T,
      ⟪bℂ T', u⟫_ℂ • sparseSwapColumn lam b.1 (by omega) T'

private lemma finCastSuccHom_swap_succ (m : ℕ) (b : Fin m) :
    Perm.finCastSuccHom (m + 1) (swap b.castSucc b.succ) =
      swap (⟨b.1, by omega⟩ : Fin (m + 2)) ⟨b.1 + 1, by omega⟩ := by
  ext x
  by_cases hx : x = Fin.last (m + 1)
  · subst hx
    rw [Perm.finCastSuccHom_apply_last, Equiv.swap_apply_of_ne_of_ne] <;>
      exact Fin.ext_iff.ne.mpr (by dsimp; have := b.isLt; omega)
  · obtain ⟨y, rfl⟩ := Fin.eq_castSucc_of_ne_last hx
    rw [Perm.finCastSuccHom_apply_castSucc]
    by_cases hy1 : y = b.castSucc
    · subst hy1
      rw [Equiv.swap_apply_left,
        show (⟨b.1, by omega⟩ : Fin (m + 2)) = b.castSucc.castSucc from rfl,
        Equiv.swap_apply_left]; rfl
    · by_cases hy2 : y = b.succ
      · subst hy2
        rw [Equiv.swap_apply_right,
          show (⟨b.1 + 1, by omega⟩ : Fin (m + 2)) = b.succ.castSucc from rfl,
          Equiv.swap_apply_right]; rfl
      · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2, Equiv.swap_apply_of_ne_of_ne]
        · intro h; exact hy1 (Fin.ext (by simpa using congrArg Fin.val h))
        · intro h; exact hy2 (Fin.ext (by simpa using congrArg Fin.val h))

private lemma innerBranchVec_eq {m : ℕ} (lam : (m + 2).Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) (b : Fin (m + 1)) :
    innerBranchVec lam T b =
      lam.spechtUnitaryRep
        (Perm.finCastSuccHom (m + 1) (Perm.lastCycleTransversal m b))
        (EuclideanSpace.basisFun _ ℂ T) := by
  classical
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  induction b using Fin.reverseInduction with
  | last =>
    simp [innerBranchVec, Perm.lastCycleTransversal_last]
  | cast b ih =>
    have hstep : innerBranchVec lam T b.castSucc =
        ∑ T' ∈ branchSet lam T,
          ⟪bℂ T', innerBranchVec lam T b.succ⟫_ℂ •
            sparseSwapColumn lam b.1 (by omega) T' := by
      dsimp only [innerBranchVec]
      rw [Fin.reverseInduction_castSucc]
    rw [hstep, ih]
    set g := Perm.lastCycleTransversal m b.succ
    set u := lam.spechtUnitaryRep (Perm.finCastSuccHom (m + 1) g) (bℂ T)
    have hsupp : ∀ T' ∉ branchSet lam T, ⟪bℂ T', u⟫_ℂ = 0 := fun T' hT' ↦ by
      have hne : lastCell T ≠ lastCell T' := fun heq ↦
        hT' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
      have hz := Nat.Partition.spechtUnitaryRep_finCastSuccHom_inner_eq_zero_of_last_cell_ne
        lam g T T' hne
      rw [← inner_conj_symm, hz, map_zero]
    have hu : u = ∑ T' ∈ branchSet lam T, ⟪bℂ T', u⟫_ℂ • bℂ T' := by
      conv_lhs => rw [basisFun_sum_repr u]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ branchSet lam T)]
      have h0 : ∑ T' ∈ Finset.univ.filter (· ∉ branchSet lam T),
          ⟪bℂ T', u⟫_ℂ • bℂ T' = 0 :=
        Finset.sum_eq_zero fun T' hT' ↦ by
          rw [hsupp T' (Finset.mem_filter.mp hT').2, zero_smul]
      have hfilt : Finset.univ.filter (· ∈ branchSet lam T) = branchSet lam T := by
        ext x; simp
      rw [h0, add_zero, hfilt]
    rw [Perm.lastCycleTransversal_castSucc, map_mul, map_mul, Module.End.mul_eq_comp,
      LinearMap.comp_apply]
    change _ = lam.spechtUnitaryRep
      (Perm.finCastSuccHom (m + 1) (swap b.castSucc b.succ)) u
    rw [finCastSuccHom_swap_succ]
    conv_rhs => rw [hu, map_sum]
    refine Finset.sum_congr rfl fun T' _ ↦ ?_
    rw [map_smul, sparseSwapColumn_eq]

private noncomputable def applyOuterCycle {m : ℕ} (lam : (m + 2).Partition) :
    Fin (m + 2) → EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)) →
      EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)) :=
  Fin.reverseInduction id fun a step v ↦ sparseSwapMul lam a.1 (by omega) (step v)

private lemma applyOuterCycle_eq {m : ℕ} (lam : (m + 2).Partition) (a : Fin (m + 2))
    (v : EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))) :
    applyOuterCycle lam a v =
      lam.spechtUnitaryRep (Perm.lastCycleTransversal (m + 1) a) v := by
  induction a using Fin.reverseInduction with
  | last =>
    simp [applyOuterCycle, Perm.lastCycleTransversal_last]
  | cast a ih =>
    have hstep : applyOuterCycle lam a.castSucc v =
        sparseSwapMul lam a.1 (by omega) (applyOuterCycle lam a.succ v) := by
      dsimp only [applyOuterCycle]
      rw [Fin.reverseInduction_castSucc]
    rw [hstep, ih, sparseSwapMul_eq, Perm.lastCycleTransversal_castSucc, map_mul,
      Module.End.mul_eq_comp, LinearMap.comp_apply]
    rfl

private noncomputable def hornerCosetColumn {m : ℕ} (g : Perm (Fin (m + 2)) → ℂ)
    (lam : (m + 2).Partition) (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)) :=
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  (((m + 2 : ℕ) * (m + 1 : ℕ) : ℂ))⁻¹ •
    ∑ a : Fin (m + 2), applyOuterCycle lam a
      (∑ T' ∈ branchSet lam T,
        (∑ b : Fin (m + 1), g (Perm.twoStepCosetRep m a b) *
          ⟪bℂ T', innerBranchVec lam T b⟫_ℂ) • bℂ T')

/-- Constructive two-stage sparse coset Young orthogonal Fourier transform on $S_{m+2}$:
vanishes on non-active columns and evaluates active columns via $S_{m+1}$-branch inner cycle
recurrence followed by row-$0$-sparse outer cycle updates. -/
noncomputable def hornerCosetFourier {m : ℕ} (g : Perm (Fin (m + 2)) → ℂ)
    (lam : (m + 2).Partition) :
    EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)) →ₗ[ℂ]
      EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)) :=
  (EuclideanSpace.basisFun _ ℂ).toBasis.constr ℂ fun T ↦
    if T.IsTwoLastTrivial then hornerCosetColumn g lam T else 0

private lemma hornerCosetFourier_apply_basisFun {m : ℕ} (g : Perm (Fin (m + 2)) → ℂ)
    (lam : (m + 2).Partition) (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    hornerCosetFourier g lam
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T) =
      if T.IsTwoLastTrivial then hornerCosetColumn g lam T else 0 := by
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  rw [hornerCosetFourier, ← bℂ.coe_toBasis, bℂ.toBasis.constr_basis]

/-- `hornerCosetFourier` vanishes on every non-two-last-trivial basis vector. -/
theorem hornerCosetFourier_apply_basisFun_of_not_isTwoLastTrivial {m : ℕ}
    (g : Perm (Fin (m + 2)) → ℂ) (lam : (m + 2).Partition)
    {T : StandardYoungTableau (YoungDiagram.ofPartition lam)} (hT : ¬ T.IsTwoLastTrivial) :
    hornerCosetFourier g lam
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T) =
      0 := by
  rw [hornerCosetFourier_apply_basisFun, ite_eq_right_iff.mpr fun h ↦ absurd h hT]

open Nat.Partition in
/-- Exact functional correctness of `hornerCosetFourier`: for every right-$S_m$-invariant
$g : S_{m+2} \to \mathbb{C}$ and every partition $\lambda \vdash m + 2$,
`hornerCosetFourier g lam` equals `Representation.normalizedFourierTransform g
lam.spechtUnitaryRep`. -/
theorem hornerCosetFourier_eq_normalizedFourierTransform {m : ℕ} {g : Perm (Fin (m + 2)) → ℂ}
    (hg : IsRightTwoLastInvariant g) (lam : (m + 2).Partition) :
    hornerCosetFourier g lam =
      Representation.normalizedFourierTransform g lam.spechtUnitaryRep := by
  classical
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  let H := Perm.finTwoLastStabilizer (m + 2)
  let ρ := lam.spechtUnitaryRep
  have hg' := isRightTwoLastInvariant_iff.mp hg
  refine bℂ.toBasis.ext fun T ↦ ?_
  rw [bℂ.coe_toBasis, hornerCosetFourier_apply_basisFun]
  by_cases hT : T.IsTwoLastTrivial
  · rw [ite_eq_left_iff.mpr (absurd hT),
      normalizedFourierTransform_eq_coset_sum_comp_subgroupTrivialProjector H hg' ρ,
      LinearMap.smul_apply, LinearMap.sum_apply]
    have hcard : (Fintype.card H : ℂ) / (Fintype.card (Perm (Fin (m + 2))) : ℂ) =
        (((m + 2 : ℕ) * (m + 1 : ℕ) : ℂ))⁻¹ := by
      have hsub := Subgroup.card_mul_index H
      rw [Perm.index_finTwoLastStabilizer (m + 2) (by omega),
        show m + 2 - 1 = m + 1 by omega, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card] at hsub
      have hH0 : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [← hsub, Nat.cast_mul, Nat.cast_mul]
      field_simp [hH0]
    rw [hornerCosetColumn, hcard]; congr 1
    rw [← (Perm.twoStepCosetEquiv m).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [applyOuterCycle_eq]
    have dinner : ∀ b : Fin (m + 1),
        (∑ T' ∈ branchSet lam T,
          (g (Perm.twoStepCosetRep m a b) * ⟪bℂ T', innerBranchVec lam T b⟫_ℂ) • bℂ T') =
        g (Perm.twoStepCosetRep m a b) • innerBranchVec lam T b := fun b ↦ by
      simp_rw [← smul_smul, ← Finset.smul_sum]; congr 1
      conv_rhs => rw [basisFun_sum_repr (innerBranchVec lam T b)]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ branchSet lam T)]
      have h0 : ∑ T' ∈ Finset.univ.filter (· ∉ branchSet lam T),
          ⟪bℂ T', innerBranchVec lam T b⟫_ℂ • bℂ T' = 0 :=
        Finset.sum_eq_zero fun T' hT' ↦ by
          have hne : lastCell T ≠ lastCell T' := fun heq ↦
            (Finset.mem_filter.mp hT').2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
          rw [innerBranchVec_eq, ← inner_conj_symm,
            spechtUnitaryRep_finCastSuccHom_inner_eq_zero_of_last_cell_ne
              lam _ T T' hne,
            map_zero, zero_smul]
      have hfilt : Finset.univ.filter (· ∈ branchSet lam T) = branchSet lam T := by
        ext x; simp
      rw [h0, add_zero, hfilt]
    have hsum_swap : (∑ T' ∈ branchSet lam T,
          (∑ b : Fin (m + 1), g (Perm.twoStepCosetRep m a b) *
            ⟪bℂ T', innerBranchVec lam T b⟫_ℂ) • bℂ T') =
        ∑ b : Fin (m + 1), g (Perm.twoStepCosetRep m a b) • innerBranchVec lam T b := by
      simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ dinner b
    rw [hsum_swap, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    set q := Perm.twoStepCosetEquiv m (a, b)
    set rep := Perm.twoStepCosetRep m a b
    have hq : (q.out : Perm (Fin (m + 2)) ⧸ H) = (rep : Perm (Fin (m + 2)) ⧸ H) := by
      dsimp only [q, rep]
      rw [QuotientGroup.out_eq', Perm.twoStepCosetEquiv_apply]
    have hmem : rep⁻¹ * q.out ∈ H := QuotientGroup.eq.mp hq.symm
    let h₀ : H := ⟨rep⁻¹ * q.out, hmem⟩
    have hout : q.out = rep * h₀.1 := by simp [h₀]
    rw [LinearMap.smul_apply, LinearMap.comp_apply, hout, hg' rep h₀, map_mul,
      Module.End.mul_eq_comp, LinearMap.comp_apply]
    have hfix := LinearMap.congr_fun (rep_comp_subgroupTrivialProjector ρ H h₀) (bℂ T)
    rw [LinearMap.comp_apply] at hfix
    rw [hfix, subgroupTrivialProjector_spechtUnitaryRep_basisFun,
      ite_eq_left_iff.mpr (absurd hT), map_smul, innerBranchVec_eq]
    dsimp only [rep]
    rw [Perm.twoStepCosetRep_def, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hT,
      normalizedFourierTransform_spechtUnitaryRep_apply_eq_zero_of_not_isTwoLastTrivial
        lam g hg' T hT]

private lemma syt_eq_of_eq_on_row_ne_zero {D : YoungDiagram}
    {S₁ S₂ : StandardYoungTableau D}
    (h : ∀ u : ↥D.cells, u.1.1 ≠ 0 → S₁ u = S₂ u) : S₁ = S₂ := by
  have hsymm : ∀ m : ℕ, ∀ hm : m < D.card,
      S₁.toTableau.symm ⟨m, hm⟩ = S₂.toTableau.symm ⟨m, hm⟩ := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      set u₁ := S₁.toTableau.symm ⟨m, hm⟩
      set u₂ := S₂.toTableau.symm ⟨m, hm⟩
      have hS₁u₁ : S₁ u₁ = ⟨m, hm⟩ := S₁.toTableau.apply_symm_apply ⟨m, hm⟩
      have hS₂u₂ : S₂ u₂ = ⟨m, hm⟩ := S₂.toTableau.apply_symm_apply ⟨m, hm⟩
      by_cases hu₁ : u₁.1.1 ≠ 0
      · exact S₂.injective ((h u₁ hu₁).symm.trans (hS₁u₁.trans hS₂u₂.symm))
      · by_cases hu₂ : u₂.1.1 ≠ 0
        · exact S₁.injective (hS₁u₁.trans (hS₂u₂.symm.trans (h u₂ hu₂).symm))
        · push Not at hu₁ hu₂
          have hmem₁ : (0, u₁.1.2) ∈ D := by rw [← hu₁]; exact u₁.2
          have hmem₂ : (0, u₂.1.2) ∈ D := by rw [← hu₂]; exact u₂.2
          have p₁ : u₁ = ⟨(0, u₁.1.2), hmem₁⟩ := Subtype.ext (Prod.ext hu₁ rfl)
          have p₂ : u₂ = ⟨(0, u₂.1.2), hmem₂⟩ := Subtype.ext (Prod.ext hu₂ rfl)
          rcases lt_trichotomy u₁.1.2 u₂.1.2 with hlt | heq | hgt
          · have hst : (S₂ u₁).1 < m := by
              have hr := S₂.row_strict hlt hmem₂
              rwa [← p₁, ← p₂, hS₂u₂] at hr
            have heq_u := ih (S₂ u₁).1 hst (S₂ u₁).isLt
            have hS₂symm : S₂.toTableau.symm ⟨(S₂ u₁).1, (S₂ u₁).isLt⟩ = u₁ :=
              S₂.toTableau.symm_apply_apply u₁
            rw [hS₂symm] at heq_u
            have hm_eq := S₁.toTableau.symm.injective heq_u
            exact absurd (congrArg Fin.val hm_eq) (Nat.ne_of_lt hst)
          · rw [p₁, p₂]; exact Subtype.ext (Prod.ext rfl heq)
          · have hst : (S₁ u₂).1 < m := by
              have hr := S₁.row_strict hgt hmem₁
              rwa [← p₂, ← p₁, hS₁u₁] at hr
            have heq_u := ih (S₁ u₂).1 hst (S₁ u₂).isLt
            have hS₁symm : S₁.toTableau.symm ⟨(S₁ u₂).1, (S₁ u₂).isLt⟩ = u₂ :=
              S₁.toTableau.symm_apply_apply u₂
            rw [hS₁symm] at heq_u
            have hm_eq := S₂.toTableau.symm.injective heq_u.symm
            exact absurd (congrArg Fin.val hm_eq) (Nat.ne_of_lt hst)
  apply DFunLike.ext; intro u
  have h1 := hsymm (S₁ u).1 (S₁ u).isLt
  have hS₁ : S₁.toTableau.symm ⟨(S₁ u).1, (S₁ u).isLt⟩ = u := S₁.toTableau.symm_apply_apply u
  have h2 : S₂.toTableau.symm ⟨(S₁ u).1, (S₁ u).isLt⟩ = u := h1.symm.trans hS₁
  calc S₁ u = ⟨(S₁ u).1, (S₁ u).isLt⟩ := rfl
    _ = S₂ (S₂.toTableau.symm ⟨(S₁ u).1, (S₁ u).isLt⟩) := (S₂.toTableau.apply_symm_apply _).symm
    _ = S₂ u := congrArg S₂ h2

private lemma nonRowZero_val_ge {n : ℕ} {lam : n.Partition}
    {T₀ : StandardYoungTableau (YoungDiagram.ofPartition lam)}
    (hT₀ : T₀.IsTwoLastTrivial) {u : ↥(YoungDiagram.ofPartition lam).cells}
    (hu : u.1.1 ≠ 0) : n - 2 ≤ (T₀ u).1 := by
  by_contra hlt; push Not at hlt
  have hD : (YoungDiagram.ofPartition lam).card = n := YoungDiagram.card_ofPartition lam
  have hrow := (TauCeti.StandardYoungTableau.isTwoLastTrivial_iff T₀).mp hT₀
    ⟨(T₀ u).1, by omega⟩ hlt
  have hsymm : T₀.toTableau.symm (Fin.cast hD.symm ⟨(T₀ u).1, by omega⟩) = u := by
    rw [show Fin.cast hD.symm ⟨(T₀ u).1, by omega⟩ = T₀ u from Fin.ext rfl]
    exact T₀.toTableau.symm_apply_apply u
  rw [hsymm] at hrow; exact hu hrow

private lemma card_branchSet_le_of_isTwoLastTrivial {m : ℕ} (lam : (m + 2).Partition)
    {T : StandardYoungTableau (YoungDiagram.ofPartition lam)} (hT : T.IsTwoLastTrivial) :
    (branchSet lam T).card ≤ m + 1 := by
  classical
  let D := YoungDiagram.ofPartition lam
  have hD : D.card = m + 2 := YoungDiagram.card_ofPartition lam
  let N : Finset ↥D.cells := Finset.univ.filter fun u : ↥D.cells ↦ u.1.1 ≠ 0
  let c := lastCell T
  have hTc : (T c).1 = m + 1 := by
    change (T.toTableau (T.toTableau.symm (Fin.cast hD.symm (Fin.last (m + 1))))).1 = m + 1
    rw [T.toTableau.apply_symm_apply]; simp
  have herase_le : (N.erase c).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
    obtain ⟨hne₁, hm₁⟩ := Finset.mem_erase.mp hu₁
    obtain ⟨hne₂, hm₂⟩ := Finset.mem_erase.mp hu₂
    have hg₁ := nonRowZero_val_ge hT (Finset.mem_filter.mp hm₁).2
    have hg₂ := nonRowZero_val_ge hT (Finset.mem_filter.mp hm₂).2
    have hlt₁ : (T u₁).1 < m + 2 := (T u₁).isLt.trans_eq hD
    have hlt₂ : (T u₂).1 < m + 2 := (T u₂).isLt.trans_eq hD
    have hnc₁ : (T u₁).1 ≠ m + 1 := fun h ↦ hne₁ (T.injective (Fin.ext (h.trans hTc.symm)))
    have hnc₂ : (T u₂).1 ≠ m + 1 := fun h ↦ hne₂ (T.injective (Fin.ext (h.trans hTc.symm)))
    exact T.injective (Fin.ext (by omega))
  have hT'c : ∀ T' ∈ branchSet lam T, T' c = Fin.cast hD.symm (Fin.last (m + 1)) :=
    fun T' hT' ↦ by
      have heq : lastCell T' = c := (Finset.mem_filter.mp hT').2
      rw [← heq]; exact T'.toTableau.apply_symm_apply _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp herase_le with h0 | h1
  · have hle1 : (branchSet lam T).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun T'₁ h₁ T'₂ h₂ ↦ syt_eq_of_eq_on_row_ne_zero fun u hu ↦ ?_
      by_cases huc : u = c
      · subst huc; exact (hT'c T'₁ h₁).trans (hT'c T'₂ h₂).symm
      · have hmem : u ∈ N.erase c :=
          Finset.mem_erase.mpr ⟨huc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
        rw [Finset.card_eq_zero.mp h0] at hmem; simp at hmem
    omega
  · obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp h1
    have hu₀_mem : u₀ ∈ N.erase c := hu₀ ▸ Finset.mem_singleton_self u₀
    have hu₀_ne : u₀ ≠ c := (Finset.mem_erase.mp hu₀_mem).1
    have hlt : ∀ T' ∈ branchSet lam T, (T' u₀).1 < m + 1 := fun T' hT' ↦ by
      have hlt2 : (T' u₀).1 < m + 2 := (T' u₀).isLt.trans_eq hD
      have hne : (T' u₀).1 ≠ m + 1 := fun hv ↦ hu₀_ne (T'.injective (Fin.ext <| by
        have hv2 : (T' c).1 = m + 1 := by rw [hT'c T' hT']; simp
        exact hv.trans hv2.symm))
      omega
    let f : {T' // T' ∈ branchSet lam T} → Fin (m + 1) := fun x ↦ ⟨(x.1 u₀).1, hlt x.1 x.2⟩
    have hinj : Function.Injective f := by
      intro x₁ x₂ hf
      apply Subtype.ext; refine syt_eq_of_eq_on_row_ne_zero fun u hu ↦ ?_
      by_cases huc : u = c
      · subst huc; exact (hT'c x₁.1 x₁.2).trans (hT'c x₂.1 x₂.2).symm
      · have hmem : u ∈ N.erase c :=
          Finset.mem_erase.mpr ⟨huc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
        rw [hu₀, Finset.mem_singleton] at hmem; rw [hmem]
        have hval : (x₁.1 u₀).1 = (x₂.1 u₀).1 := congrArg (Fin.val : Fin (m + 1) → ℕ) hf
        exact Fin.ext hval
    rw [← Fintype.card_coe]; simpa using Fintype.card_le_of_injective f hinj

private lemma card_entry_row_ne_zero_le {n : ℕ} (hn : 4 ≤ n) {lam : n.Partition}
    (hlam : lam ∈ Nat.Partition.twoLastActiveSet n) (j : Fin n) :
    (Finset.univ.filter fun T' : StandardYoungTableau (YoungDiagram.ofPartition lam) ↦
      (entryCell T' j).1.1 ≠ 0).card ≤ n := by
  classical
  obtain ⟨⟨T₀, hT₀⟩⟩ :=
    (Nat.Partition.nonempty_twoLastTrivial_iff_mem_twoLastActiveSet hn lam).mpr hlam
  let D := YoungDiagram.ofPartition lam
  have hD : D.card = n := YoungDiagram.card_ofPartition lam
  let N : Finset ↥D.cells := Finset.univ.filter fun u : ↥D.cells ↦ u.1.1 ≠ 0
  have hN_le : N.card ≤ 2 := by
    let g : {u // u ∈ N} → Fin 2 := fun u ↦
      ⟨(T₀ u.1).1 - (n - 2), by
        have hg := nonRowZero_val_ge hT₀ (Finset.mem_filter.mp u.2).2
        have hlt : (T₀ u.1).1 < n := (T₀ u.1).isLt.trans_eq hD
        omega⟩
    have hinj : Function.Injective g := by
      intro x₁ x₂ hg
      have hg₁ : n - 2 ≤ (T₀ x₁.1).1 := nonRowZero_val_ge hT₀ (Finset.mem_filter.mp x₁.2).2
      have hg₂ : n - 2 ≤ (T₀ x₂.1).1 := nonRowZero_val_ge hT₀ (Finset.mem_filter.mp x₂.2).2
      have hv : (T₀ x₁.1).1 - (n - 2) = (T₀ x₂.1).1 - (n - 2) := congrArg Fin.val hg
      have heq : (T₀ x₁.1).1 = (T₀ x₂.1).1 := by omega
      exact Subtype.ext (T₀.injective (Fin.ext heq))
    rw [← Fintype.card_coe]; simpa using Fintype.card_le_of_injective g hinj
  let V := Finset.univ.filter fun T' : StandardYoungTableau D ↦
    (entryCell T' j).1.1 ≠ 0
  have hN012 : N.card = 0 ∨ N.card = 1 ∨ N.card = 2 := by omega
  rcases hN012 with h0 | h1 | h2
  · have hV0 : V = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun T' hT' ↦ by
      have hm : entryCell T' j ∈ N :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT').2⟩
      rw [Finset.card_eq_zero.mp h0] at hm; simp at hm
    change V.card ≤ n; rw [hV0, Finset.card_empty]; omega
  · obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp h1
    have hV1 : V.card ≤ 1 := Finset.card_le_one.mpr fun T'₁ h₁ T'₂ h₂ ↦ by
      have hm₁ : entryCell T'₁ j = u₀ := Finset.mem_singleton.mp (hu₀ ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h₁).2⟩)
      have hm₂ : entryCell T'₂ j = u₀ := Finset.mem_singleton.mp (hu₀ ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h₂).2⟩)
      refine syt_eq_of_eq_on_row_ne_zero fun u hu ↦ ?_
      have hu_eq : u = u₀ := Finset.mem_singleton.mp
        (hu₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      subst hu_eq
      have hv₁ : T'₁ (entryCell T'₁ j) = Fin.cast hD.symm j := T'₁.toTableau.apply_symm_apply _
      have hv₂ : T'₂ (entryCell T'₂ j) = Fin.cast hD.symm j := T'₂.toTableau.apply_symm_apply _
      rw [hm₁] at hv₁; rw [hm₂] at hv₂; exact hv₁.trans hv₂.symm
    change V.card ≤ n; omega
  · obtain ⟨u_any, hu_any⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
    have h10 : (1, 0) ∈ D := D.up_left_mem
      (Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hu_any).2) (Nat.zero_le _) u_any.2
    let u₀ : ↥D.cells := ⟨(1, 0), h10⟩
    have hu₀N : u₀ ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.one_ne_zero⟩
    have herase1 : (N.erase u₀).card = 1 := by rw [Finset.card_erase_of_mem hu₀N, h2]
    obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp herase1
    have hu₁_mem : u₁ ∈ N.erase u₀ := hu₁_eq ▸ Finset.mem_singleton_self u₁
    have hu₁_ne : u₁ ≠ u₀ := (Finset.mem_erase.mp hu₁_mem).1
    have hu₁_row : 1 ≤ u₁.1.1 :=
      Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp (Finset.mem_erase.mp hu₁_mem).2).2
    have hlt_u : ∀ T' : StandardYoungTableau D, T' u₀ < T' u₁ := fun T' ↦ by
      rcases eq_or_lt_of_le hu₁_row with hr1 | hrgt
      · have hmem1 : (1, u₁.1.2) ∈ D := by rw [hr1]; exact u₁.2
        have hc_pos : 0 < u₁.1.2 := by
          by_contra hc0
          have hc0' : u₁.1.2 = 0 := Nat.eq_zero_of_not_pos hc0
          exact hu₁_ne (Subtype.ext (Prod.ext hr1.symm hc0'))
        have pu₁ : u₁ = ⟨(1, u₁.1.2), hmem1⟩ := Subtype.ext (Prod.ext hr1.symm rfl)
        rw [pu₁]; exact T'.row_strict hc_pos hmem1
      · have hcol0 : (u₁.1.1, 0) ∈ D := D.up_left_mem le_rfl (Nat.zero_le _) u₁.2
        have h1 : T' u₀ < T' ⟨(u₁.1.1, 0), hcol0⟩ := T'.col_strict hrgt hcol0
        rcases Nat.eq_zero_or_pos u₁.1.2 with hc0 | hcpos
        · have pu₁ : u₁ = ⟨(u₁.1.1, 0), hcol0⟩ := Subtype.ext (Prod.ext rfl hc0)
          rwa [pu₁]
        · exact h1.trans (T'.row_strict hcpos u₁.2)
    let j' : Fin D.card := Fin.cast hD.symm j
    have hV_or : ∀ T' ∈ V, T' u₀ = j' ∨ T' u₁ = j' := fun T' hT' ↦ by
      have hm : entryCell T' j ∈ N :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT').2⟩
      have hv : T' (entryCell T' j) = j' := T'.toTableau.apply_symm_apply j'
      by_cases he0 : entryCell T' j = u₀
      · left; rwa [← he0]
      · right
        have he1 : entryCell T' j = u₁ := Finset.mem_singleton.mp
          (hu₁_eq ▸ Finset.mem_erase.mpr ⟨he0, hm⟩)
        rwa [← he1]
    let otherVal : {T' // T' ∈ V} → Fin D.card := fun x ↦
      if x.1 u₀ = j' then x.1 u₁ else x.1 u₀
    have hmin_max : ∀ x : {T' // T' ∈ V},
        x.1 u₀ = min j' (otherVal x) ∧ x.1 u₁ = max j' (otherVal x) := fun x ↦ by
      have hlt := hlt_u x.1
      by_cases h0j : x.1 u₀ = j'
      · have hov : otherVal x = x.1 u₁ := by simp [otherVal, h0j]
        rw [hov, ← h0j]; exact ⟨(min_eq_left hlt.le).symm, (max_eq_right hlt.le).symm⟩
      · have h1j : x.1 u₁ = j' := (hV_or x.1 x.2).resolve_left h0j
        have hov : otherVal x = x.1 u₀ := by simp [otherVal, h0j]
        rw [hov, ← h1j]; exact ⟨(min_eq_right hlt.le).symm, (max_eq_left hlt.le).symm⟩
    have hinj : Function.Injective otherVal := by
      intro x₁ x₂ hov
      apply Subtype.ext; refine syt_eq_of_eq_on_row_ne_zero fun u hu ↦ ?_
      by_cases he0 : u = u₀
      · subst he0; rw [(hmin_max x₁).1, (hmin_max x₂).1, hov]
      · have he1 : u = u₁ := Finset.mem_singleton.mp (hu₁_eq ▸ Finset.mem_erase.mpr
          ⟨he0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩)
        subst he1; rw [(hmin_max x₁).2, (hmin_max x₂).2, hov]
    change V.card ≤ n
    rw [← Fintype.card_coe]
    exact (Fintype.card_le_of_injective otherVal hinj).trans (by rw [Fintype.card_fin, hD])

private lemma card_rowZeroViolationSet_le {n : ℕ} (hn : 4 ≤ n) {lam : n.Partition}
    (hlam : lam ∈ Nat.Partition.twoLastActiveSet n) (k : ℕ) (hk : k + 1 < n) :
    (rowZeroViolationSet lam k hk).card ≤ 2 * n := by
  classical
  let S₀ := Finset.univ.filter fun T' : StandardYoungTableau (YoungDiagram.ofPartition lam) ↦
    (entryCell T' ⟨k, by omega⟩).1.1 ≠ 0
  let S₁ := Finset.univ.filter fun T' : StandardYoungTableau (YoungDiagram.ofPartition lam) ↦
    (entryCell T' ⟨k + 1, hk⟩).1.1 ≠ 0
  have hunion : rowZeroViolationSet lam k hk = S₀ ∪ S₁ := by
    ext T'; simp [rowZeroViolationSet, S₀, S₁]
  rw [hunion]
  refine (Finset.card_union_le S₀ S₁).trans ?_
  have h0 : S₀.card ≤ n := card_entry_row_ne_zero_le hn hlam ⟨k, by omega⟩
  have h1 : S₁.card ≤ n := card_entry_row_ne_zero_le hn hlam ⟨k + 1, hk⟩
  omega

/-- Exact per-column arithmetic operation count of `hornerCosetFourier` on an active tableau
$T$ of $\lambda \vdash m + 2$: sums the inner $S_{m+1}$-branch adjacent-transposition steps,
inner coset linear combinations, row-$0$-sparse outer cycle steps, and outer accumulation. -/
noncomputable def hornerCosetFourierColumnOps {m : ℕ} (lam : (m + 2).Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) : ℕ :=
  (∑ b : Fin m, ∑ T' ∈ branchSet lam T,
      2 * (swapColSupport lam b.1 (by omega) T').card) +
    (m + 2) * (m + 1) * (2 * (branchSet lam T).card) +
    (∑ a : Fin (m + 2), ∑ k ∈ Finset.Ico a.1 (m + 1),
      if hk : k + 1 < m + 2 then
        ∑ T' ∈ rowZeroViolationSet lam k hk, 2 * (swapColSupport lam k hk T').card
      else 0) +
    (m + 2) * Module.finrank ℂ
      (EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)))

/-- Total constructive arithmetic operation count of `hornerCosetFourier` across all active
columns of all active partitions $\lambda \in \Lambda_n$. -/
noncomputable def hornerCosetFourierOps : ℕ → ℕ
  | m + 2 =>
    ∑ lam ∈ Nat.Partition.twoLastActiveSet (m + 2),
      ∑ T : {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial},
        hornerCosetFourierColumnOps lam T.1
  | _ => 0

theorem hornerCosetFourierOps_def (n : ℕ) :
    hornerCosetFourierOps n = match n with
      | m + 2 =>
        ∑ lam ∈ Nat.Partition.twoLastActiveSet (m + 2),
          ∑ T : {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial},
            hornerCosetFourierColumnOps lam T.1
      | _ => 0 := (rfl)

@[simp, grind =]
theorem hornerCosetFourierOps_succ_succ (m : ℕ) :
    hornerCosetFourierOps (m + 2) =
      ∑ lam ∈ Nat.Partition.twoLastActiveSet (m + 2),
        ∑ T : {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial},
          hornerCosetFourierColumnOps lam T.1 := (rfl)

private lemma two_mul_sum_sub_fin : ∀ r : ℕ,
    2 * (∑ a : Fin (r + 1), (r - a.1)) = r * (r + 1)
  | 0 => by simp
  | r + 1 => by
    rw [Fin.sum_univ_succ, mul_add]
    have htail : (∑ x : Fin (r + 1), (r + 1 - (x.succ).1)) =
        ∑ x : Fin (r + 1), (r - x.1) :=
      Finset.sum_congr rfl fun x _ ↦ by simp
    rw [htail, two_mul_sum_sub_fin r]; simp; ring

/-- Constructive $O(n^3)$ operation bound for `hornerCosetFourierOps`: for $n \ge 4$,
evaluating `hornerCosetFourier` across all active representations in $\Lambda_n$ uses at most
$45 n^3$ scalar arithmetic operations. -/
theorem hornerCosetFourierOps_le {n : ℕ} (hn : 4 ≤ n) :
    hornerCosetFourierOps n ≤ 45 * n ^ 3 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  rw [hornerCosetFourierOps_succ_succ]
  set N := m + 2
  have hcol : ∀ lam ∈ Nat.Partition.twoLastActiveSet N,
      ∀ T : {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial},
      hornerCosetFourierColumnOps lam T.1 ≤
        7 * N ^ 3 + N * Module.finrank ℂ
          (EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))) := by
    intro lam hlam T
    have hbr : (branchSet lam T.1).card ≤ m + 1 :=
      card_branchSet_le_of_isTwoLastTrivial lam T.2
    have ht1 : (∑ b : Fin m, ∑ T' ∈ branchSet lam T.1,
        2 * (swapColSupport lam b.1 (by omega) T').card) ≤ N ^ 3 := by
      have hs : (∑ b : Fin m, ∑ T' ∈ branchSet lam T.1,
          2 * (swapColSupport lam b.1 (by omega) T').card) ≤ m * ((m + 1) * 4) := by
        refine (Finset.sum_le_card_nsmul Finset.univ _ ((m + 1) * 4) fun b _ ↦ ?_).trans
          (by simp)
        refine (Finset.sum_le_card_nsmul _ _ 4 fun T' _ ↦ ?_).trans ?_
        · have hc := Nat.Partition.card_support_spechtUnitaryRep_swap_succ_le_two lam b.1
            (by omega) T'
          change (swapColSupport lam b.1 _ T').card ≤ 2 at hc; omega
        · rw [smul_eq_mul]; exact Nat.mul_le_mul_right 4 hbr
      refine hs.trans ?_
      have hid : m * ((m + 1) * 4) + m ^ 3 + 2 * m ^ 2 + 8 * m + 8 = N ^ 3 := by
        dsimp only [N]; ring
      omega
    have ht2 : (m + 2) * (m + 1) * (2 * (branchSet lam T.1).card) ≤ 2 * N ^ 3 := by
      have hle : 2 * (branchSet lam T.1).card ≤ 2 * (m + 1) := by omega
      have hmul := Nat.mul_le_mul_left ((m + 2) * (m + 1)) hle
      have hid : (m + 2) * (m + 1) * (2 * (m + 1)) + 2 * (m + 2) * (2 * m + 3) = 2 * N ^ 3 := by
        dsimp only [N]; ring
      omega
    have ht3 : (∑ a : Fin (m + 2), ∑ k ∈ Finset.Ico a.1 (m + 1),
        if hk : k + 1 < m + 2 then
          ∑ T' ∈ rowZeroViolationSet lam k hk, 2 * (swapColSupport lam k hk T').card
        else 0) ≤ 4 * N ^ 3 := by
      have hk_le : ∀ a : Fin (m + 2), ∀ k ∈ Finset.Ico a.1 (m + 1),
          (if hk : k + 1 < m + 2 then
            ∑ T' ∈ rowZeroViolationSet lam k hk, 2 * (swapColSupport lam k hk T').card
          else 0) ≤ 8 * N := fun a k _ ↦ by
        split_ifs with hk
        · refine (Finset.sum_le_card_nsmul _ _ 4 fun T' _ ↦ ?_).trans ?_
          · have hc := Nat.Partition.card_support_spechtUnitaryRep_swap_succ_le_two lam k hk T'
            change (swapColSupport lam k hk T').card ≤ 2 at hc; omega
          · have hr := card_rowZeroViolationSet_le hn hlam k hk
            rw [smul_eq_mul]; nlinarith
        · exact Nat.zero_le _
      have ha_le : (∑ a : Fin (m + 2), ∑ k ∈ Finset.Ico a.1 (m + 1),
          if hk : k + 1 < m + 2 then
            ∑ T' ∈ rowZeroViolationSet lam k hk, 2 * (swapColSupport lam k hk T').card
          else 0) ≤ ∑ a : Fin (m + 2), (m + 1 - a.1) * (8 * N) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        simpa [Nat.card_Ico] using
          Finset.sum_le_card_nsmul (Finset.Ico a.1 (m + 1)) _ (8 * N) (hk_le a)
      refine ha_le.trans ?_
      rw [← Finset.sum_mul, show 8 * N = 2 * (4 * N) by ring, ← mul_assoc,
        mul_comm _ 2, two_mul_sum_sub_fin (m + 1)]
      have hid : (m + 1) * (m + 1 + 1) * (4 * N) + 4 * N ^ 2 = 4 * N ^ 3 := by
        dsimp only [N]; ring
      omega
    rw [hornerCosetFourierColumnOps]
    change _ + _ + _ + N * _ ≤ _
    omega
  refine (Finset.sum_le_sum fun lam hlam ↦ Finset.sum_le_sum fun T _ ↦ hcol lam hlam T).trans ?_
  simp_rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_add]
  rw [Finset.sum_add_distrib]
  have hsum5 : (∑ lam ∈ Nat.Partition.twoLastActiveSet N,
      Fintype.card {T : StandardYoungTableau (YoungDiagram.ofPartition lam) //
        T.IsTwoLastTrivial} * (7 * N ^ 3)) = 35 * N ^ 3 := by
    rw [← Finset.sum_mul]
    have hfull := Nat.Partition.sum_card_twoLastTrivial hn
    have hrest : (∑ lam : N.Partition,
        Fintype.card {T : StandardYoungTableau (YoungDiagram.ofPartition lam) //
          T.IsTwoLastTrivial}) =
        ∑ lam ∈ Nat.Partition.twoLastActiveSet N,
          Fintype.card {T : StandardYoungTableau (YoungDiagram.ofPartition lam) //
            T.IsTwoLastTrivial} := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun lam _ hnot ↦ ?_
      exact Nat.Partition.card_twoLastTrivial_of_not_mem hn hnot
    rw [← hrest, hfull]; ring
  have hsum_frob : (∑ lam ∈ Nat.Partition.twoLastActiveSet N,
      Fintype.card {T : StandardYoungTableau (YoungDiagram.ofPartition lam) //
        T.IsTwoLastTrivial} *
        (N * Module.finrank ℂ
          (EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))))) ≤
      N ^ 3 := by
    have heq : (∑ lam ∈ Nat.Partition.twoLastActiveSet N,
        Fintype.card {T : StandardYoungTableau (YoungDiagram.ofPartition lam) //
          T.IsTwoLastTrivial} *
          (N * Module.finrank ℂ
            (EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))))) =
        N * ∑ lam : N.Partition,
          Module.finrank ℂ
            (EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))) *
            Fintype.card {T : StandardYoungTableau (YoungDiagram.ofPartition lam) //
              T.IsTwoLastTrivial} := by
      rw [Finset.mul_sum]
      refine (Finset.sum_subset (Finset.subset_univ _) fun lam _ hnot ↦ ?_).trans
        (Finset.sum_congr rfl fun lam _ ↦ by ring) |>.symm |> Eq.symm
      rw [Nat.Partition.card_twoLastTrivial_of_not_mem hn hnot, zero_mul]
    rw [heq, Nat.Partition.sum_finrank_spechtUnitaryRep_mul_card_twoLastTrivial hn]
    have hid : N * (N * (N - 1)) + N ^ 2 = N ^ 3 := by
      dsimp only [N]; rw [show m + 2 - 1 = m + 1 by omega]; ring
    omega
  change _ ≤ 45 * N ^ 3
  omega

end FastCosetFourier
end Papers.arxiv_2505_23609
