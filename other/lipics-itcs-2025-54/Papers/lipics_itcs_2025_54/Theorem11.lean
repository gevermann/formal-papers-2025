module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.MCSP.PartialETH
public import Papers.lipics_itcs_2025_54.LastTriplet
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Structure of oaBPs for `γ_G`: Lemmas 18–19 and Theorem 11

This module proves Section 5 (Theorem 11, Lemmas 18 and 19) of `lipics-itcs-2025-54`:

* **Lemma 18** (`lemma18_blockPreserving`): for any oaBP computing `ilangoGamma G`, the induced
  permutation `κ` from Lemma 12 preserves the two halves `[0, G.1)` and `[G.1, 2 * G.1)`.
* **Lemma 19** (`lemma19_independentSet`): for any oaBP computing `ilangoGamma G` (`2 ≤ G.1`),
  the induced permutation `κ` avoids every conflict edge in `G.2`.
* **Theorem 11** (`theorem11_bpis_iff_oaBP`, `theorem11_bpis_iff_bp_le`): for `2 ≤ G.1`,
  `G ∈ BipartitePermutationIndependentSet` if and only if `ilangoGamma G` is computed by an oaBP
  (equivalently, by a `BranchingProgram` of non-sink size at most `6 * G.1`).
-/

namespace Papers.lipics_itcs_2025_54

open Cslib (BitString)
open Cslib.BranchingPrograms Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.PartialMCSP

public section

section Theorem11

/-- Coordinate equivalence aligning `Fin (3 * (2 * m))` (`xIdx`/`yIdx`/`zIdx`) with `Fin (6 * m)`
(`xVar`/`yVar`/`zVar`). -/
@[expose] def ilangoCoordEquiv (m : ℕ) : Fin (3 * (2 * m)) ≃ Fin (6 * m) :=
  finCongr (by omega)

@[simp] theorem ilangoCoordEquiv_xIdx (m : ℕ) (i : Fin (2 * m)) :
    ilangoCoordEquiv m (xIdx i) = xVar i :=
  Fin.ext rfl

@[simp] theorem ilangoCoordEquiv_yIdx (m : ℕ) (i : Fin (2 * m)) :
    ilangoCoordEquiv m (yIdx i) = yVar i :=
  Fin.ext rfl

@[simp] theorem ilangoCoordEquiv_zIdx (m : ℕ) (i : Fin (2 * m)) :
    ilangoCoordEquiv m (zIdx i) = zVar i :=
  Fin.ext (by dsimp [ilangoCoordEquiv, zVar]; omega)

@[simp] theorem ilangoCoordEquiv_symm_xVar (m : ℕ) (i : Fin (2 * m)) :
    (ilangoCoordEquiv m).symm (xVar i) = xIdx i :=
  (ilangoCoordEquiv m).symm_apply_eq.mpr (ilangoCoordEquiv_xIdx m i).symm

@[simp] theorem ilangoCoordEquiv_symm_yVar (m : ℕ) (i : Fin (2 * m)) :
    (ilangoCoordEquiv m).symm (yVar i) = yIdx i :=
  (ilangoCoordEquiv m).symm_apply_eq.mpr (ilangoCoordEquiv_yIdx m i).symm

@[simp] theorem ilangoCoordEquiv_symm_zVar (m : ℕ) (i : Fin (2 * m)) :
    (ilangoCoordEquiv m).symm (zVar i) = zIdx i :=
  (ilangoCoordEquiv m).symm_apply_eq.mpr (ilangoCoordEquiv_zIdx m i).symm

theorem packXYZ'_comp_ilangoCoordEquiv_symm {m : ℕ} (x y z : BitString (2 * m)) :
    packXYZ' x y z ∘ (ilangoCoordEquiv m).symm = packXYZ x y z := by
  funext v
  have hcases : (∃ i : Fin (2 * m), v = xVar i) ∨
      (∃ i : Fin (2 * m), v = yVar i) ∨ (∃ i : Fin (2 * m), v = zVar i) := by
    by_cases h1 : v.1 < 2 * m
    · exact .inl ⟨⟨v.1, h1⟩, rfl⟩
    · by_cases h2 : v.1 < 4 * m
      · exact .inr (.inl ⟨⟨v.1 - 2 * m, by omega⟩, Fin.ext (by dsimp [yVar]; omega)⟩)
      · exact .inr (.inr ⟨⟨v.1 - 4 * m, by omega⟩, Fin.ext (by dsimp [zVar]; omega)⟩)
  rcases hcases with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · dsimp only [Function.comp_apply]; rw [ilangoCoordEquiv_symm_xVar]
    simp [packXYZ, xVar, i.2]
  · dsimp only [Function.comp_apply]; rw [ilangoCoordEquiv_symm_yVar]
    simp [packXYZ, yVar, show ¬ (2 * m + i.1 < 2 * m) by omega, show 2 * m + i.1 < 4 * m by omega]
  · dsimp only [Function.comp_apply]; rw [ilangoCoordEquiv_symm_zVar]
    simp [packXYZ, zVar, show ¬ (4 * m + i.1 < 2 * m) by omega,
      show ¬ (4 * m + i.1 < 4 * m) by omega]

/-- Renaming a branching program by an injective coordinate map preserves `IsOnceAppearance`. -/
theorem isOnceAppearance_rename_of_injective {ι κ α : Type*} {f : ι → κ}
    (hf : Function.Injective f) {P : BranchingProgram ι α} (hoa : IsOnceAppearance P) :
    IsOnceAppearance (P.rename f) := by
  have hstep : ∀ {M : ℕ} (Q : BranchingProgram.Nodes ι α M) (u : Fin M),
      nodesStepLt (Q.rename f) u = (nodesStepLt Q u).rename f := by
    intro M Q u
    induction Q with
    | empty => exact u.elim0
    | node Q step ih =>
      induction u using Fin.lastCases with
      | last => simp [BranchingProgram.Nodes.rename, nodesStepLt_node_last]
      | cast u' => simp [BranchingProgram.Nodes.rename, nodesStepLt_node_castSucc, ih u']
  intro u v k ⟨nu, hqu⟩ ⟨nv, hqv⟩
  let u' : Fin P.size := u
  let v' : Fin P.size := v
  have hqu' : nodesStepLt (P.nodes.rename f) u' = .branch k nu := hqu
  have hqv' : nodesStepLt (P.nodes.rename f) v' = .branch k nv := hqv
  rw [hstep P.nodes u'] at hqu'
  rw [hstep P.nodes v'] at hqv'
  cases hu : nodesStepLt P.nodes u' with
  | sink _ => rw [hu] at hqu'; cases hqu'
  | branch iu nextu =>
    cases hv : nodesStepLt P.nodes v' with
    | sink _ => rw [hv] at hqv'; cases hqv'
    | branch iv nextv =>
      rw [hu] at hqu'; rw [hv] at hqv'
      dsimp [BranchingProgram.Step.rename] at hqu' hqv'
      have h1 := (BranchingProgram.Step.branch.inj hqu').1
      have h2 := (BranchingProgram.Step.branch.inj hqv').1
      have hiu : iu = iv := hf (h1.trans h2.symm)
      subst hiu
      exact hoa u' v' iu ⟨nextu, hu⟩ ⟨nextv, hv⟩

/-- Any branching program `B` agreeing with `ilangoGamma G` induces a renamed program computing
`gammaPrime (2 * G.1)`. -/
theorem computesGammaPrime_of_agrees_ilangoGamma {G : BipartitePermutationGraph}
    {B : BranchingProgram (Fin (6 * G.1)) Bool}
    (hB : ∀ w b, ilangoGamma G w = some b → B.eval w = b) :
    ComputesGammaPrime (2 * G.1) (B.rename (ilangoCoordEquiv G.1).symm).eval := by
  intro w b hb
  rw [BranchingProgram.eval_rename]
  refine hB (w ∘ (ilangoCoordEquiv G.1).symm) b ?_
  have hw : w = packXYZ' (unpackX' w) (unpackY' w) (unpackZ' w) := (packXYZ'_unpack w).symm
  rw [hw, packXYZ'_comp_ilangoCoordEquiv_symm]
  have hx : unpackX (packXYZ (unpackX' w) (unpackY' w) (unpackZ' w)) = unpackX' w := by
    funext i; simp [unpackX, packXYZ, xVar, i.2]
  have hy : unpackY (packXYZ (unpackX' w) (unpackY' w) (unpackZ' w)) = unpackY' w := by
    funext i
    simp [unpackY, packXYZ, yVar, show ¬ (2 * G.1 + i.1 < 2 * G.1) by omega,
      show 2 * G.1 + i.1 < 4 * G.1 by omega]
  have hz : unpackZ (packXYZ (unpackX' w) (unpackY' w) (unpackZ' w)) = unpackZ' w := by
    funext i
    simp [unpackZ, packXYZ, zVar, show ¬ (4 * G.1 + i.1 < 2 * G.1) by omega,
      show ¬ (4 * G.1 + i.1 < 4 * G.1) by omega]
  unfold ilangoGamma
  rw [gammaPrime_def] at hb
  rw [hx, hy, hz]
  change (if unpackX' w = zeros2n then _ else _) = some b
  have hzeros : (zeros2n : BitString (2 * G.1)) = zerosVec := rfl
  have hones : (ones2n : BitString (2 * G.1)) = onesVec := rfl
  rw [hzeros, hones]
  by_cases h1 : unpackX' w = zerosVec
  · simpa [h1] using hb
  · by_cases h2 : unpackX' w = onesVec
    · simpa [h1, h2] using hb
    · by_cases h3 : unpackZ' w = onesVec
      · simpa [h1, h2, h3] using hb
      · by_cases h4 : unpackZ' w = zerosVec
        · simpa [h1, h2, h3, h4] using hb
        · simp [h1, h2, h3, h4] at hb

/-- Evaluation of `ilangoGamma G` on Clause (5) (`z = 1^n 0^n, y = 0^{2n}`). -/
private theorem ilangoGamma_clause5 (G : BipartitePermutationGraph) (x : BitString (2 * G.1)) :
    ilangoGamma G (packXYZ x zeros2n leftHalfOnes) =
      some (decide (∃ i : Fin (2 * G.1), i.1 < G.1 ∧ x i = true)) := by
  have hx : unpackX (packXYZ x zeros2n leftHalfOnes) = x := by
    funext i; simp [unpackX, packXYZ, xVar, i.2]
  have hy : unpackY (packXYZ x zeros2n leftHalfOnes) = zeros2n := by
    funext i
    simp [unpackY, packXYZ, yVar, show ¬ (2 * G.1 + i.1 < 2 * G.1) by omega,
      show 2 * G.1 + i.1 < 4 * G.1 by omega]
  have hz : unpackZ (packXYZ x zeros2n leftHalfOnes) = leftHalfOnes := by
    funext i
    simp [unpackZ, packXYZ, zVar, show ¬ (4 * G.1 + i.1 < 2 * G.1) by omega,
      show ¬ (4 * G.1 + i.1 < 4 * G.1) by omega]
  unfold ilangoGamma
  rw [hx, hy, hz]
  simp only [and_true, ↓reduceIte]
  split_ifs with hx0 hx1 hz1 hz0
  · simp [hx0, zeros2n]
  · subst hx1; congr 2
    exact propext ⟨fun ⟨i, hi⟩ => ⟨i, by simpa [leftHalfOnes] using hi, rfl⟩,
      fun ⟨i, hi, _⟩ => ⟨i, by simp [leftHalfOnes, hi]⟩⟩
  · congr 2
    exact propext ⟨fun ⟨i, hi⟩ => ⟨i,
        by have := congrFun hz1 i; simpa [leftHalfOnes, ones2n] using this,
        by simpa [zeros2n] using hi⟩,
      fun ⟨i, _, hi⟩ => ⟨i, .inl hi⟩⟩
  · simp only [Option.some.injEq, false_eq_decide_iff, not_exists, not_and]
    intro i hi _; simpa [leftHalfOnes, zeros2n, hi] using congrFun hz0 i
  · rfl

/-- Evaluation of `ilangoGamma G` on Clause (6) (`z = 0^n 1^n, y = 0^{2n}`). -/
private theorem ilangoGamma_clause6 (G : BipartitePermutationGraph) (x : BitString (2 * G.1)) :
    ilangoGamma G (packXYZ x zeros2n rightHalfOnes) =
      some (decide (∃ i : Fin (2 * G.1), G.1 ≤ i.1 ∧ x i = true)) := by
  have hx : unpackX (packXYZ x zeros2n rightHalfOnes) = x := by
    funext i; simp [unpackX, packXYZ, xVar, i.2]
  have hy : unpackY (packXYZ x zeros2n rightHalfOnes) = zeros2n := by
    funext i
    simp [unpackY, packXYZ, yVar, show ¬ (2 * G.1 + i.1 < 2 * G.1) by omega,
      show 2 * G.1 + i.1 < 4 * G.1 by omega]
  have hz : unpackZ (packXYZ x zeros2n rightHalfOnes) = rightHalfOnes := by
    funext i
    simp [unpackZ, packXYZ, zVar, show ¬ (4 * G.1 + i.1 < 2 * G.1) by omega,
      show ¬ (4 * G.1 + i.1 < 4 * G.1) by omega]
  unfold ilangoGamma
  rw [hx, hy, hz]
  simp only [and_true]
  by_cases hleft : rightHalfOnes = leftHalfOnes (n := G.1)
  · rcases Nat.eq_zero_or_pos G.1 with h0 | hpos
    · have hempty : ¬ ∃ i : Fin (2 * G.1), G.1 ≤ i.1 ∧ x i = true := by
        rintro ⟨i, _⟩; exact absurd i.isLt (by omega)
      have h0_eq : 2 * G.1 = 0 := by omega
      have hxs : x = zeros2n := by funext i; exact absurd i.isLt (by omega)
      simp [h0_eq, hxs]
    · exfalso
      have h0 := congrFun hleft ⟨0, by omega⟩
      simp [rightHalfOnes, leftHalfOnes, hpos, Nat.not_le.mpr hpos] at h0
  · simp only [hleft, ↓reduceIte]
    split_ifs with hx0 hx1 hz1 hz0
    · simp [hx0, zeros2n]
    · subst hx1; congr 2
      exact propext ⟨fun ⟨i, hi⟩ => ⟨i, by simpa [rightHalfOnes] using hi, rfl⟩,
        fun ⟨i, hi, _⟩ => ⟨i, by simp [rightHalfOnes, hi]⟩⟩
    · congr 2
      exact propext ⟨fun ⟨i, hi⟩ => ⟨i,
          by have := congrFun hz1 i; simpa [rightHalfOnes, ones2n] using this,
          by simpa [zeros2n] using hi⟩,
        fun ⟨i, _, hi⟩ => ⟨i, .inl hi⟩⟩
    · simp only [Option.some.injEq, false_eq_decide_iff, not_exists, not_and]
      intro i hi _; simpa [rightHalfOnes, zeros2n, hi] using congrFun hz0 i
    · rfl

/-- Evaluation of `ilangoGamma G` on Clause (7) (`2 ≤ G.1`, edge `((j, k), (j', k')) ∈ G.2`). -/
private theorem ilangoGamma_clause7 {G : BipartitePermutationGraph} (hn : 2 ≤ G.1)
    (j j' k k' : Fin G.1) (he : ((j.1, k.1), (j'.1, k'.1)) ∈ G.2) :
    ilangoGamma G (packXYZ (antiUnitPair k k') zeros2n (unitPair j j')) = some true := by
  have hx : unpackX (packXYZ (antiUnitPair k k') zeros2n (unitPair j j')) = antiUnitPair k k' := by
    funext i; simp [unpackX, packXYZ, xVar, i.2]
  have hy : unpackY (packXYZ (antiUnitPair k k') zeros2n (unitPair j j')) = zeros2n := by
    funext i
    simp [unpackY, packXYZ, yVar, show ¬ (2 * G.1 + i.1 < 2 * G.1) by omega,
      show 2 * G.1 + i.1 < 4 * G.1 by omega]
  have hz : unpackZ (packXYZ (antiUnitPair k k') zeros2n (unitPair j j')) = unitPair j j' := by
    funext i
    simp [unpackZ, packXYZ, zVar, show ¬ (4 * G.1 + i.1 < 2 * G.1) by omega,
      show ¬ (4 * G.1 + i.1 < 4 * G.1) by omega]
  unfold ilangoGamma
  rw [hx, hy, hz]
  simp only [and_true, true_and]
  split_ifs with hx0 hx1 hz1 hz0 hzl hzr hedge
  · have := congrFun hx0 ⟨1 - k.1, by omega⟩
    simp only [antiUnitPair, zeros2n, Bool.not_eq_false', decide_eq_true_eq] at this; omega
  · simpa [antiUnitPair, ones2n] using congrFun hx1 ⟨k.1, by omega⟩
  · have := congrFun hz1 ⟨1 - j.1, by omega⟩
    simp only [unitPair, ones2n, decide_eq_true_eq] at this; omega
  · simpa [unitPair, zeros2n] using congrFun hz0 ⟨j.1, by omega⟩
  · simpa [unitPair, leftHalfOnes] using congrFun hzl ⟨G.1 + j'.1, by omega⟩
  · have := congrFun hzr ⟨j.1, by omega⟩
    simp only [unitPair, rightHalfOnes, true_or, decide_true, eq_comm (a := true),
      decide_eq_true_eq] at this; omega
  · rfl
  · exact absurd (decide_eq_true ⟨j, j', k, k', he, rfl, rfl⟩) hedge

private theorem packXYZ'_zeros_eq_self {m : ℕ} :
    packXYZ' (zerosVec : BitString m) zerosVec zerosVec = zerosVec := by
  funext v
  rcases eq_xIdx_or_yIdx_or_zIdx v with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [zerosVec]

/-- **Lemma 18**: For any oaBP `B` computing `ilangoGamma G`, the permutation `D.kappa` from
Lemma 12 is block-preserving (`BipartitePermutationGraph.IsBlockPreserving D.kappa`). -/
theorem lemma18_blockPreserving {G : BipartitePermutationGraph}
    {B : BranchingProgram (Fin (6 * G.1)) Bool} (hoa : IsOnceAppearance B)
    (hB : ∀ w b, ilangoGamma G w = some b → B.eval w = b)
    (D : TripletDecomposition
      (isOnceAppearance_rename_of_injective (ilangoCoordEquiv G.1).symm.injective hoa)
      (computesGammaPrime_of_agrees_ilangoGamma hB)) :
    BipartitePermutationGraph.IsBlockPreserving D.kappa := by
  let B' := B.rename (ilangoCoordEquiv G.1).symm
  have hoa' : IsOnceAppearance B' :=
    isOnceAppearance_rename_of_injective (ilangoCoordEquiv G.1).symm.injective hoa
  have hf' : ComputesGammaPrime (2 * G.1) B'.eval := computesGammaPrime_of_agrees_ilangoGamma hB
  have h0_eval : B'.eval zerosVec = false := hf' zerosVec false (by
    have := gammaPrime_clause4 (n := 2 * G.1) zerosVec zerosVec
    rwa [packXYZ'_zeros_eq_self] at this)
  intro j
  constructor
  · intro hj_lt
    by_contra hge; push Not at hge
    let w : BitString (3 * (2 * G.1)) := packXYZ' (unitVec (D.kappa j)) zerosVec rightHalfOnes
    have hw_true : B'.eval w = true := by
      rw [BranchingProgram.eval_rename, packXYZ'_comp_ilangoCoordEquiv_symm]
      refine hB _ true ?_
      have h5 := ilangoGamma_clause6 G (unitVec (D.kappa j))
      have hz0 : (zerosVec : BitString (2 * G.1)) = zeros2n := rfl
      rw [hz0, h5]
      exact congrArg some (decide_eq_true ⟨D.kappa j, hge, by simp⟩)
    obtain ⟨u, var_u, next_u, hru, hstu, hsink⟩ :=
      exists_last_query_of_eval_true hw_true ⟨zerosVec, h0_eval⟩
    let r : Fin (2 * G.1) := ⟨(posOf B' hoa' hf' var_u).1 / 3, by
      have := (posOf B' hoa' hf' var_u).isLt; omega⟩
    have hin : var_u = xIdx (D.kappa (D.blockOrder r)) ∨
        var_u = yIdx (D.blockOrder r) ∨ var_u = zIdx (D.blockOrder r) := by
      have hmem : var_u ∈ ({ topLabel B' hoa' hf' ⟨3 * r.1, by omega⟩,
          topLabel B' hoa' hf' ⟨3 * r.1 + 1, by omega⟩,
          topLabel B' hoa' hf' ⟨3 * r.1 + 2, by omega⟩ } : Finset (Fin (3 * (2 * G.1)))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hrem : (posOf B' hoa' hf' var_u).1 = 3 * r.1 ∨
            (posOf B' hoa' hf' var_u).1 = 3 * r.1 + 1 ∨
            (posOf B' hoa' hf' var_u).1 = 3 * r.1 + 2 := by dsimp [r]; omega
        rcases hrem with h | h | h
        · left; have hp : posOf B' hoa' hf' var_u = ⟨3 * r.1, by omega⟩ := Fin.ext h
          rw [← hp]; exact (Equiv.apply_symm_apply _ _).symm
        · right; left; have hp : posOf B' hoa' hf' var_u = ⟨3 * r.1 + 1, by omega⟩ := Fin.ext h
          rw [← hp]; exact (Equiv.apply_symm_apply _ _).symm
        · right; right; have hp : posOf B' hoa' hf' var_u = ⟨3 * r.1 + 2, by omega⟩ := Fin.ext h
          rw [← hp]; exact (Equiv.apply_symm_apply _ _).symm
      rw [D.triplet_eq r] at hmem
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
    have h20 := lemma20_last_triplet_at_least_two_ones hoa' hf' D w r u var_u next_u
      hru hstu hsink hin
    dsimp only at h20
    have hwy : w (yIdx (D.blockOrder r)) = false := by simp [w]
    rcases h20 with ⟨_, hy⟩ | ⟨hx, hz⟩ | ⟨hy, _⟩
    · rw [hwy] at hy; cases hy
    · have hEq_k : D.kappa (D.blockOrder r) = D.kappa j := by
        simpa [w] using hx
      have hEq_b : D.blockOrder r = j := D.kappa.injective hEq_k
      rw [hEq_b] at hz
      have hge_j : G.1 ≤ j.1 := by simpa [w, rightHalfOnes] using hz
      omega
    · rw [hwy] at hy; cases hy
  · intro hkj_lt
    by_contra hge; push Not at hge
    let w : BitString (3 * (2 * G.1)) := packXYZ' (unitVec (D.kappa j)) zerosVec leftHalfOnes
    have hw_true : B'.eval w = true := by
      rw [BranchingProgram.eval_rename, packXYZ'_comp_ilangoCoordEquiv_symm]
      refine hB _ true ?_
      have h5 := ilangoGamma_clause5 G (unitVec (D.kappa j))
      have hz0 : (zerosVec : BitString (2 * G.1)) = zeros2n := rfl
      rw [hz0, h5]
      exact congrArg some (decide_eq_true ⟨D.kappa j, hkj_lt, by simp⟩)
    obtain ⟨u, var_u, next_u, hru, hstu, hsink⟩ :=
      exists_last_query_of_eval_true hw_true ⟨zerosVec, h0_eval⟩
    let r : Fin (2 * G.1) := ⟨(posOf B' hoa' hf' var_u).1 / 3, by
      have := (posOf B' hoa' hf' var_u).isLt; omega⟩
    have hin : var_u = xIdx (D.kappa (D.blockOrder r)) ∨
        var_u = yIdx (D.blockOrder r) ∨ var_u = zIdx (D.blockOrder r) := by
      have hmem : var_u ∈ ({ topLabel B' hoa' hf' ⟨3 * r.1, by omega⟩,
          topLabel B' hoa' hf' ⟨3 * r.1 + 1, by omega⟩,
          topLabel B' hoa' hf' ⟨3 * r.1 + 2, by omega⟩ } : Finset (Fin (3 * (2 * G.1)))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hrem : (posOf B' hoa' hf' var_u).1 = 3 * r.1 ∨
            (posOf B' hoa' hf' var_u).1 = 3 * r.1 + 1 ∨
            (posOf B' hoa' hf' var_u).1 = 3 * r.1 + 2 := by dsimp [r]; omega
        rcases hrem with h | h | h
        · left; have hp : posOf B' hoa' hf' var_u = ⟨3 * r.1, by omega⟩ := Fin.ext h
          rw [← hp]; exact (Equiv.apply_symm_apply _ _).symm
        · right; left; have hp : posOf B' hoa' hf' var_u = ⟨3 * r.1 + 1, by omega⟩ := Fin.ext h
          rw [← hp]; exact (Equiv.apply_symm_apply _ _).symm
        · right; right; have hp : posOf B' hoa' hf' var_u = ⟨3 * r.1 + 2, by omega⟩ := Fin.ext h
          rw [← hp]; exact (Equiv.apply_symm_apply _ _).symm
      rw [D.triplet_eq r] at hmem
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
    have h20 := lemma20_last_triplet_at_least_two_ones hoa' hf' D w r u var_u next_u
      hru hstu hsink hin
    dsimp only at h20
    have hwy : w (yIdx (D.blockOrder r)) = false := by simp [w]
    rcases h20 with ⟨_, hy⟩ | ⟨hx, hz⟩ | ⟨hy, _⟩
    · rw [hwy] at hy; cases hy
    · have hEq_k : D.kappa (D.blockOrder r) = D.kappa j := by
        simpa [w] using hx
      have hEq_b : D.blockOrder r = j := D.kappa.injective hEq_k
      rw [hEq_b] at hz
      have hlt_j : j.1 < G.1 := by simpa [w, leftHalfOnes] using hz
      omega
    · rw [hwy] at hy; cases hy

/-- **Lemma 19**: For `2 ≤ G.1` and any oaBP `B` computing `ilangoGamma G`, the permutation
`D.kappa` avoids every conflict edge in `G.2` (so `G.SatisfiesUndirected D.kappa` holds together
with Lemma 18). -/
theorem lemma19_independentSet {G : BipartitePermutationGraph} (hG : 2 ≤ G.1)
    {B : BranchingProgram (Fin (6 * G.1)) Bool} (hoa : IsOnceAppearance B)
    (hB : ∀ w b, ilangoGamma G w = some b → B.eval w = b)
    (D : TripletDecomposition
      (isOnceAppearance_rename_of_injective (ilangoCoordEquiv G.1).symm.injective hoa)
      (computesGammaPrime_of_agrees_ilangoGamma hB)) :
    ∀ e ∈ G.2, ∀ (hu₁ : e.1.1 < G.1) (_hu₂ : e.1.2 < G.1) (hv₁ : e.2.1 < G.1)
      (_hv₂ : e.2.2 < G.1),
      (D.kappa ⟨e.1.1, by omega⟩).1 = e.1.2 →
      (D.kappa ⟨G.1 + e.2.1, by omega⟩).1 ≠ G.1 + e.2.2 := by
  let B' := B.rename (ilangoCoordEquiv G.1).symm
  have hoa' : IsOnceAppearance B' :=
    isOnceAppearance_rename_of_injective (ilangoCoordEquiv G.1).symm.injective hoa
  have hf' : ComputesGammaPrime (2 * G.1) B'.eval := computesGammaPrime_of_agrees_ilangoGamma hB
  have h0_eval : B'.eval zerosVec = false := hf' zerosVec false (by
    have := gammaPrime_clause4 (n := 2 * G.1) zerosVec zerosVec
    rwa [packXYZ'_zeros_eq_self] at this)
  intro e he hu₁ hu₂ hv₁ hv₂ hk1 hk2
  let j : Fin G.1 := ⟨e.1.1, hu₁⟩
  let k : Fin G.1 := ⟨e.1.2, hu₂⟩
  let j' : Fin G.1 := ⟨e.2.1, hv₁⟩
  let k' : Fin G.1 := ⟨e.2.2, hv₂⟩
  let w : BitString (3 * (2 * G.1)) := packXYZ' (antiUnitPair k k') zerosVec (unitPair j j')
  have hw_true : B'.eval w = true := by
    rw [BranchingProgram.eval_rename, packXYZ'_comp_ilangoCoordEquiv_symm]
    refine hB _ true ?_
    have hz0 : (zerosVec : BitString (2 * G.1)) = zeros2n := rfl
    rw [hz0]
    exact ilangoGamma_clause7 hG j j' k k' he
  obtain ⟨u, var_u, next_u, hru, hstu, hsink⟩ :=
    exists_last_query_of_eval_true hw_true ⟨zerosVec, h0_eval⟩
  let r : Fin (2 * G.1) := ⟨(posOf B' hoa' hf' var_u).1 / 3, by
    have := (posOf B' hoa' hf' var_u).isLt; omega⟩
  have hin : var_u = xIdx (D.kappa (D.blockOrder r)) ∨
      var_u = yIdx (D.blockOrder r) ∨ var_u = zIdx (D.blockOrder r) := by
    have hmem : var_u ∈ ({ topLabel B' hoa' hf' ⟨3 * r.1, by omega⟩,
        topLabel B' hoa' hf' ⟨3 * r.1 + 1, by omega⟩,
        topLabel B' hoa' hf' ⟨3 * r.1 + 2, by omega⟩ } : Finset (Fin (3 * (2 * G.1)))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hrem : (posOf B' hoa' hf' var_u).1 = 3 * r.1 ∨
          (posOf B' hoa' hf' var_u).1 = 3 * r.1 + 1 ∨
          (posOf B' hoa' hf' var_u).1 = 3 * r.1 + 2 := by dsimp [r]; omega
      rcases hrem with h | h | h
      · left; have hp : posOf B' hoa' hf' var_u = ⟨3 * r.1, by omega⟩ := Fin.ext h
        rw [← hp]; exact (Equiv.apply_symm_apply _ _).symm
      · right; left; have hp : posOf B' hoa' hf' var_u = ⟨3 * r.1 + 1, by omega⟩ := Fin.ext h
        rw [← hp]; exact (Equiv.apply_symm_apply _ _).symm
      · right; right; have hp : posOf B' hoa' hf' var_u = ⟨3 * r.1 + 2, by omega⟩ := Fin.ext h
        rw [← hp]; exact (Equiv.apply_symm_apply _ _).symm
    rw [D.triplet_eq r] at hmem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have h20 := lemma20_last_triplet_at_least_two_ones hoa' hf' D w r u var_u next_u
    hru hstu hsink hin
  dsimp only at h20
  have hwy : w (yIdx (D.blockOrder r)) = false := by simp [w]
  rcases h20 with ⟨_, hy⟩ | ⟨hx, hz⟩ | ⟨hy, _⟩
  · rw [hwy] at hy; cases hy
  · simp only [w, packXYZ'_zIdx, unitPair, decide_eq_true_eq] at hz
    simp only [w, packXYZ'_xIdx, antiUnitPair, Bool.not_eq_true', decide_eq_false_iff_not,
      not_or] at hx
    rcases hz with hbj | hbj'
    · have hb_eq : D.blockOrder r = ⟨e.1.1, by omega⟩ := Fin.ext hbj
      rw [hb_eq] at hx
      exact hx.1 hk1
    · have hb_eq : D.blockOrder r = ⟨G.1 + e.2.1, by omega⟩ := Fin.ext hbj'
      rw [hb_eq] at hx
      exact hx.2 hk2
  · rw [hwy] at hy; cases hy

/-- Embed a `PosFormula m` into a `LitFormula m` with all positive literals. -/
@[expose] def posToLit {m : ℕ} : PosFormula m → LitFormula m
  | .var i => .lit i true
  | .and L R => .and (posToLit L) (posToLit R)
  | .or L R => .or (posToLit L) (posToLit R)

theorem eval_posToLit {m : ℕ} (F : PosFormula m) (x : BitString m) :
    (posToLit F).eval x = F.eval x := by
  induction F with
  | var i => simp [posToLit, LitFormula.eval]
  | and L R ihL ihR => simp [posToLit, LitFormula.eval, ihL, ihR]
  | or L R ihL ihR => simp [posToLit, LitFormula.eval, ihL, ihR]

theorem toPosFormula_posToLit {m : ℕ} (F : PosFormula m) :
    (posToLit F).toPosFormula = F := by
  induction F with
  | var i => rfl
  | and L R ihL ihR => simp [posToLit, LitFormula.toPosFormula, ihL, ihR]
  | or L R ihL ihR => simp [posToLit, LitFormula.toPosFormula, ihL, ihR]

theorem leafSize_posToLit {m : ℕ} (F : PosFormula m) :
    (posToLit F).leafSize = F.leafSize := by
  rw [← LitFormula.leafSize_toPosFormula, toPosFormula_posToLit]

theorem litIsReadOnce_posToLit {m : ℕ} {F : PosFormula m} (hro : F.IsReadOnce) :
    LitIsReadOnce (posToLit F) := by
  rw [litIsReadOnce_iff, toPosFormula_posToLit]
  exact hro

/-- **Theorem 11**: For any `(2n × 2n)`-BPIS instance `G` with `2 ≤ G.1`,
`G ∈ BipartitePermutationIndependentSet` if and only if `ilangoGamma G` is computed by a
once-appearance branching program (oaBP). -/
theorem theorem11_bpis_iff_oaBP {G : BipartitePermutationGraph} (hG : 2 ≤ G.1) :
    G ∈ BipartitePermutationIndependentSet ↔
      ∃ B : BranchingProgram (Fin (6 * G.1)) Bool,
        IsOnceAppearance B ∧ ∀ w b, ilangoGamma G w = some b → B.eval w = b := by
  constructor
  · intro hmem
    obtain ⟨π, hπ⟩ :=
      (BipartitePermutationIndependentSet.mem_iff_exists_satisfiesUndirected G).mp hmem
    have hpos : 0 < G.1 := by omega
    let F := ilangoPosFormula hpos π
    have hro_F : F.IsReadOnce := by
      rw [PosFormula.isReadOnce_iff_card_leafSupport_eq_leafSize]
      have hleaf : F.leafSize = 6 * G.1 := by
        rw [show F = ilangoPosFormula hpos π from rfl, ilangoPosFormula,
          PosFormula.leafSize_orFin_of_eq (2 * G.1) (by omega) _ 3 (fun _ => rfl)]
        omega
      have hsupp : F.leafSupport = Finset.univ := by
        ext v
        simp only [Finset.mem_univ, iff_true, F, ilangoPosFormula, PosFormula.mem_leafSupport_orFin]
        by_cases h1 : v.1 < 2 * G.1
        · refine ⟨π.symm ⟨v.1, h1⟩, ?_⟩
          simp only [PosFormula.leafSupport, Equiv.apply_symm_apply,
            Finset.mem_union, Finset.mem_singleton]
          exact .inl (.inl (Fin.ext rfl))
        · by_cases h2 : v.1 < 4 * G.1
          · refine ⟨⟨v.1 - 2 * G.1, by omega⟩, ?_⟩
            simp only [PosFormula.leafSupport, Finset.mem_union, Finset.mem_singleton]
            exact .inl (.inr (Fin.ext (by dsimp [yVar]; omega)))
          · refine ⟨⟨v.1 - 4 * G.1, by omega⟩, ?_⟩
            simp only [PosFormula.leafSupport, Finset.mem_union, Finset.mem_singleton]
            exact .inr (Fin.ext (by dsimp [zVar]; omega))
      rw [hsupp, hleaf]; simp
    obtain ⟨B, hoa, _, heval⟩ := proposition6_readOnceFormula_to_oaBP (posToLit F)
      (litIsReadOnce_posToLit hro_F)
    refine ⟨B, hoa, fun w b hwb => ?_⟩
    rw [heval w, eval_posToLit]
    exact agreesWith_ilangoPosFormula_of_satisfiesUndirected hpos hπ w b
      (by rwa [ilangoInstance_partialFunction])
  · rintro ⟨B, hoa, hB⟩
    have hoa' := isOnceAppearance_rename_of_injective (ilangoCoordEquiv G.1).symm.injective hoa
    have hf' := computesGammaPrime_of_agrees_ilangoGamma hB
    obtain ⟨D⟩ := lemma12_triplet_blocks hoa' hf'
    rw [BipartitePermutationIndependentSet.mem_iff_exists_satisfiesUndirected]
    exact ⟨D.kappa, lemma18_blockPreserving hoa hB D, lemma19_independentSet hG hoa hB D⟩

/-- **Theorem 11 (size-threshold form)**: For `2 ≤ G.1`, `G ∈ BipartitePermutationIndependentSet`
if and only if `ilangoGamma G` is computed by a `BranchingProgram` with at most `6 * G.1` non-sink
nodes (equivalently, exactly `6 * G.1` non-sink nodes). -/
theorem theorem11_bpis_iff_bp_le {G : BipartitePermutationGraph} (hG : 2 ≤ G.1) :
    G ∈ BipartitePermutationIndependentSet ↔
      ∃ B : BranchingProgram (Fin (6 * G.1)) Bool,
        nonSinkSize B ≤ 6 * G.1 ∧ ∀ w b, ilangoGamma G w = some b → B.eval w = b := by
  rw [theorem11_bpis_iff_oaBP hG]
  constructor
  · rintro ⟨B, hoa, hB⟩
    exact ⟨B, nonSinkSize_le_of_isOnceAppearance B hoa, hB⟩
  · rintro ⟨B, hsize, hB⟩
    have hf' := computesGammaPrime_of_agrees_ilangoGamma hB
    have hess : ∀ v : Fin (6 * G.1), EssentialAt B.eval v := by
      intro v
      have hess' := gammaPrime_essentialAt (show 0 < 2 * G.1 by omega) hf'
        ((ilangoCoordEquiv G.1).symm v)
      obtain ⟨x, y, hdiff, hne⟩ := hess'
      refine ⟨x ∘ (ilangoCoordEquiv G.1).symm, y ∘ (ilangoCoordEquiv G.1).symm, fun k hk => ?_, ?_⟩
      · exact hdiff ((ilangoCoordEquiv G.1).symm k) fun heq =>
          hk ((ilangoCoordEquiv G.1).symm.injective heq)
      · simpa [BranchingProgram.eval_rename] using hne
    exact ⟨B, (isOnceAppearance_of_nonSinkSize_le_of_forall_essentialAt B hsize hess).1, hB⟩

end Theorem11

end

end Papers.lipics_itcs_2025_54
