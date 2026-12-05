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

public import Papers.arxiv_2512_24982.DepthOneCNOT

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Reduced-Block Toffoli-Depth-1 Controlled CNOT Circuits (for Theorem 8)

This module formalizes the reduced-block variant of Theorem 4 from the proof of Theorem 8
(`thm:depthoptimalapprox`) of `arXiv:2512.24982`: by conjugating into the primary rational
canonical form and applying Theorem 4 only to the `n - c'` non-identity block dimensions,
`c(U_A)` is deterministically implemented with `2 * n - 1` clean ancillas, Toffoli-depth `≤ 1`
(`= 1` when `c' < n`), and Toffoli-count `n - c'`.
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset

/-- **Reduced-block Theorem 4 (used in Theorem 8, `thm:depthoptimalapprox`)**: Given
`A : GL (Fin n) (ZMod 2)` (`n ≥ 1`) and a primary RCF `rcf` of `A` with `c'` degree-1 blocks
(`C_{X+1} = I_1`), `c(U_A)` can be deterministically implemented via measurement-based
uncomputation using `2 * n - 1` clean ancillas, Toffoli-depth at most `1` (and exactly `1`
whenever `c' < n`), and Toffoli-count exactly `n - c'`. -/
theorem controlled_cnot_depth_one_of_rcf {n : ℕ} (A : GL (Fin n) (ZMod 2))
    (rcf : PrimaryRCF A.val) :
    let c' := (Finset.univ.filter fun i : Fin rcf.numBlocks ↦
      (rcf.irred i ^ rcf.exp i).natDegree = 1).card
    ∃ (meas : Fin (n - c') ↪ Fin (2 * n - 1))
      (pre : Circuit ((n + 1) + (2 * n - 1)))
      (corr : (Fin (n - c') → Bool) → Circuit ((n + 1) + (2 * n - 1))),
      Circuit.IsOver cliffordToffoliGateSet pre ∧
      ImplementsWithXMeasurement meas pre corr (controlledUnitary (cnotUnitary A)) ∧
      toffoliDepth pre ≤ 1 ∧
      (c' < n → toffoliDepth pre = 1) ∧
      toffoliCount pre = n - c' := by
  classical
  intro c'
  let r : Fin rcf.numBlocks → ℕ := fun i ↦ (rcf.irred i ^ rcf.exp i).natDegree
  have hr_pos (i : Fin rcf.numBlocks) : 1 ≤ r i := by
    dsimp only [r]
    rw [(rcf.irred_monic i).natDegree_pow]
    have hq1 : 1 ≤ (rcf.irred i).natDegree := by
      by_contra h0
      exact (rcf.irred_irreducible i).not_isUnit
        (Polynomial.eq_one_of_monic_natDegree_zero (rcf.irred_monic i)
          (Nat.eq_zero_of_not_pos h0) ▸ isUnit_one)
    exact Nat.mul_pos (rcf.exp_pos i) hq1
  let blockGL (i : Fin rcf.numBlocks) : GL (Fin (r i)) (ZMod 2) :=
    companionGL (r i) (rcf.irred i ^ rcf.exp i) (hr_pos i) (rcf.coeff_zero_eq_one_of_gl A i)
  have hblk_one (i : Fin rcf.numBlocks) (h1 : r i = 1) : blockGL i = 1 := by
    apply Units.ext; ext a b
    have ha : a.1 = 0 := by omega
    have hb : b.1 = 0 := by omega
    have hneg : -(1 : ZMod 2) = 1 := rfl
    have hab : a = b := Fin.ext (by omega)
    subst hab
    rw [show (blockGL i).val = companionMatrix (r i) (rcf.irred i ^ rcf.exp i) from
      companionGL_val _ _ _ _, companionMatrix_apply]
    simp [h1, ha, rcf.coeff_zero_eq_one_of_gl A i, hneg]
  let k := n - c'
  have hsum_r : ∑ i : Fin rcf.numBlocks, r i = n := rcf.sum_deg
  have hc'_le : c' ≤ n := by
    have hle : c' ≤ ∑ i : Fin rcf.numBlocks, r i := by
      dsimp only [c']
      rw [Finset.card_filter]
      exact Finset.sum_le_sum fun i _ ↦ by
        have hp := hr_pos i; split_ifs <;> omega
    omega
  by_cases hk0 : k = 0
  · -- All blocks have degree 1, so `D = 1` and `A = 1`!
    have hA1 : A = 1 := by
      have hall1 : ∀ i : Fin rcf.numBlocks, r i = 1 := by
        intro i
        by_contra hne
        have hlt : c' < ∑ j : Fin rcf.numBlocks, r j := by
          dsimp only [c']
          rw [Finset.card_filter]
          refine Finset.sum_lt_sum (fun j _ ↦ by have := hr_pos j; split_ifs <;> omega)
            ⟨i, Finset.mem_univ i, ?_⟩
          have hp := hr_pos i
          have hgt : 2 ≤ r i := by omega
          have hne' : (rcf.irred i ^ rcf.exp i).natDegree ≠ 1 := hne
          rw [ite_eq_right hne']
          omega
        omega
      have hD1 : ((List.finRange rcf.numBlocks).map fun i ↦
            blockEmbedGL r rcf.sum_deg i (blockGL i)).prod = 1 := by
        refine List.prod_eq_one fun x hx ↦ ?_
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        rw [hblk_one i (hall1 i)]
        rw [← cnotUnitary_injective.eq_iff, ← place_blockEmb_cnotUnitary, cnotUnitary_one,
          map_one, cnotUnitary_one]
      have hconj : rcf.basisChange * A * rcf.basisChange⁻¹ = 1 := by
        apply Units.ext
        rw [← hD1, prod_blockEmbedGL]
        have hval : (fun k ↦ (blockGL k).val) =
            fun k ↦ companionMatrix (r k) (rcf.irred k ^ rcf.exp k) :=
          funext fun k ↦ companionGL_val _ _ _ _
        rw [hval]
        exact rcf.conj_eq
      calc A = rcf.basisChange⁻¹ * (rcf.basisChange * A * rcf.basisChange⁻¹) * rcf.basisChange := by
            group
        _ = 1 := by rw [hconj]; group
    let meas0 : Fin (n - c') ↪ Fin (2 * n - 1) :=
      ⟨fun i ↦ absurd i.2 (by omega), fun i _ _ ↦ absurd i.2 (by omega)⟩
    refine ⟨meas0, [], fun _ ↦ [], isOver_nil _, ⟨fun _ ↦ isOver_nil _, ?_⟩,
      by simp, fun h ↦ absurd (by omega : k = 0) (by omega),
      by simp; omega⟩
    intro μ z x
    have hpow : ((Real.sqrt 2 : ℂ)⁻¹) ^ (n - c') = 1 := by rw [show n - c' = 0 from hk0, pow_zero]
    have hH : (hadamardLayer (meas0.trans (ancEmb (n + 1) (2 * n - 1)))).matrix = 1 := by
      apply Subtype.ext; ext u v
      rw [hadamardLayer_matrix_apply, OneMemClass.coe_one, Matrix.one_apply, hpow, one_mul]
      have hprod : (∏ j : Fin (n - c'),
          if (u ((meas0.trans (ancEmb (n + 1) (2 * n - 1))) j) &&
            v ((meas0.trans (ancEmb (n + 1) (2 * n - 1))) j)) = true then (-1 : ℂ) else 1) = 1 :=
        Finset.prod_eq_one fun j _ ↦ absurd j.2 (by omega)
      rw [hprod]
      have hiff : (∀ q, (¬∃ j : Fin (n - c'),
          (meas0.trans (ancEmb (n + 1) (2 * n - 1))) j = q) → u q = v q) ↔ u = v :=
        ⟨fun h ↦ funext fun q ↦ h q (fun ⟨j, _⟩ ↦ absurd j.2 (by omega)),
         fun h q _ ↦ congrFun h q⟩
      exact if_congr hiff rfl rfl
    have hP : projBasis (meas0.trans (ancEmb (n + 1) (2 * n - 1))) μ = 1 := by
      ext u v
      rw [← Matrix.mul_one (projBasis _ _), projBasis_mul_apply, Matrix.one_apply]
      have htriv : (fun j : Fin (n - c') ↦ u ((meas0.trans (ancEmb (n + 1) (2 * n - 1))) j)) = μ :=
        funext fun j ↦ absurd j.2 (by omega)
      rw [ite_eq_left htriv, one_mul]
    rw [hpow, one_mul, hH, hP, hA1, cnotUnitary_one, controlledUnitary_one]
    simp only [Circuit.matrix_nil, OneMemClass.coe_one, Matrix.mul_one, Matrix.one_apply]
    have hiff : z = padZero (a := 2 * n - 1) x ↔
        ((∀ j : Fin (2 * n - 1), z (ancEmb (n + 1) (2 * n - 1) j) = false) ∧
          (fun i : Fin (n + 1) ↦ z (mainEmb (n + 1) (2 * n - 1) i)) = x) := by
      constructor
      · intro hz; subst hz; exact ⟨padZero_anc x, funext (padZero_main x)⟩
      · rintro ⟨hanc, hmain⟩; funext q
        by_cases hlt : q.1 < n + 1
        · have hq : q = mainEmb (n + 1) (2 * n - 1) ⟨q.1, hlt⟩ := Fin.ext rfl
          rw [hq, padZero_main]; exact congrFun hmain _
        · have hq : q = ancEmb (n + 1) (2 * n - 1) ⟨q.1 - (n + 1), by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hq, padZero_anc]; exact hanc _
    rw [← ite_and, if_congr hiff rfl rfl]
  · -- Case `k = n - c' ≥ 1`: restrict the block-diagonal `J` to the `k` coordinates in blocks of
    -- degree `≠ 1`, apply `controlled_cnot_depth_one_on_subset`, and conjugate by `S`
    -- (`rcf.basisChange`)!
    have hk1 : 1 ≤ k := by omega
    have hkn : k ≤ n := Nat.sub_le n c'
    -- Partition `Fin n` coordinates into `S_non1` (cardinality `k`) via the RCF block
    -- decomposition.
    let eSig : (Σ i : Fin rcf.numBlocks, Fin (r i)) ≃ Fin n :=
      finSigmaFinEquiv.trans (finCongr rcf.sum_deg)
    let nonOneIdx : Finset (Σ i : Fin rcf.numBlocks, Fin (r i)) :=
      Finset.univ.filter fun p ↦ r p.1 ≠ 1
    have hcard_nonOne : nonOneIdx.card = k := by
      have hsum : nonOneIdx.card = ∑ i : Fin rcf.numBlocks, if r i ≠ 1 then r i else 0 := by
        rw [Finset.card_filter, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : r i ≠ 1 <;> simp [h]
      have hadd : (∑ i : Fin rcf.numBlocks, if r i ≠ 1 then r i else 0) + c' = n := by
        calc (∑ i : Fin rcf.numBlocks, if r i ≠ 1 then r i else 0) + c'
            = ∑ i : Fin rcf.numBlocks,
                ((if r i ≠ 1 then r i else 0) + if r i = 1 then 1 else 0) := by
              simp only [c', Finset.card_filter, ← Finset.sum_add_distrib, r]
          _ = ∑ i : Fin rcf.numBlocks, r i :=
              Finset.sum_congr rfl fun i _ ↦ by by_cases h : r i = 1 <;> simp [h]
          _ = n := rcf.sum_deg
      omega
    let eNonOne : Fin k ≃ {p : Σ i : Fin rcf.numBlocks, Fin (r i) // p ∈ nonOneIdx} :=
      (Fintype.equivFinOfCardEq (by simp [hcard_nonOne])).symm
    let sub : Fin k ↪ Fin n :=
      ⟨fun j ↦ eSig (eNonOne j).1, fun j₁ j₂ h ↦ eNonOne.injective (Subtype.ext (eSig.injective h))⟩
    -- Define the `k × k` block-diagonal matrix `J_red` on `nonOneIdx`.
    let Jfull : Matrix (Fin n) (Fin n) (ZMod 2) :=
      sigmaBlockDiag r rcf.sum_deg (fun i ↦ (blockGL i).val)
    let JfullInv : Matrix (Fin n) (Fin n) (ZMod 2) :=
      sigmaBlockDiag r rcf.sum_deg (fun i ↦ (blockGL i).inv)
    have hJfull_mul : Jfull * JfullInv = 1 ∧ JfullInv * Jfull = 1 := by
      have hmul (M₁ M₂ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (ZMod 2)) :
          sigmaBlockDiag r rcf.sum_deg M₁ * sigmaBlockDiag r rcf.sum_deg M₂ =
            sigmaBlockDiag r rcf.sum_deg (fun i ↦ M₁ i * M₂ i) := by
        ext a b
        obtain ⟨⟨i₁, j₁⟩, rfl⟩ := eSig.surjective a
        obtain ⟨⟨i₂, j₂⟩, rfl⟩ := eSig.surjective b
        rw [Matrix.mul_apply, ← eSig.sum_comp, Fintype.sum_sigma]
        by_cases h12 : i₁ = i₂
        · subst h12
          rw [Finset.sum_eq_single i₁]
          · change ∑ j : Fin (r i₁),
              sigmaBlockDiag r rcf.sum_deg M₁ (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j₁⟩))
                (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j⟩)) *
              sigmaBlockDiag r rcf.sum_deg M₂ (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j⟩))
                (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j₂⟩)) =
              sigmaBlockDiag r rcf.sum_deg (fun i ↦ M₁ i * M₂ i)
                (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j₁⟩))
                (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j₂⟩))
            simp_rw [sigmaBlockDiag_apply_same]; rfl
          · intro i' _ hi'
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            change sigmaBlockDiag _ _ _ (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j₁⟩))
              (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i', j⟩)) * _ = 0
            rw [sigmaBlockDiag_apply_ne _ _ _ hi'.symm, zero_mul]
          · intro hi; exact absurd (Finset.mem_univ i₁) hi
        · change _ = sigmaBlockDiag r rcf.sum_deg (fun i ↦ M₁ i * M₂ i)
              (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j₁⟩))
              (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₂, j₂⟩))
          rw [sigmaBlockDiag_apply_ne _ _ _ h12 j₁ j₂]
          refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hi1 : i₁ = i'
          · subst hi1
            change _ * sigmaBlockDiag _ _ _ (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j⟩))
              (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₂, j₂⟩)) = 0
            rw [sigmaBlockDiag_apply_ne _ _ _ h12, mul_zero]
          · change sigmaBlockDiag _ _ _ (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j₁⟩))
              (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i', j⟩)) * _ = 0
            rw [sigmaBlockDiag_apply_ne _ _ _ hi1, zero_mul]
      have hone :
          sigmaBlockDiag r rcf.sum_deg
            (fun i ↦ (1 : Matrix (Fin (r i)) (Fin (r i)) (ZMod 2))) = 1 := by
        ext a b
        obtain ⟨⟨i₁, j₁⟩, rfl⟩ := eSig.surjective a
        obtain ⟨⟨i₂, j₂⟩, rfl⟩ := eSig.surjective b
        rw [Matrix.one_apply]
        by_cases h12 : i₁ = i₂
        · subst h12
          change sigmaBlockDiag _ _ _ (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j₁⟩))
            (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i₁, j₂⟩)) = _
          rw [sigmaBlockDiag_apply_same, Matrix.one_apply]
          have hiff : j₁ = j₂ ↔ eSig ⟨i₁, j₁⟩ = eSig ⟨i₁, j₂⟩ := by
            rw [eSig.apply_eq_iff_eq, Sigma.mk.inj_iff]; simp
          exact if_congr hiff rfl rfl
        · have hne : eSig ⟨i₁, j₁⟩ ≠ eSig ⟨i₂, j₂⟩ :=
            fun h ↦ h12 (Sigma.mk.inj_iff.mp (eSig.injective h)).1
          rw [ite_eq_right hne]
          exact sigmaBlockDiag_apply_ne _ _ _ h12 j₁ j₂
      constructor
      · rw [hmul]; convert hone using 2; funext i; exact (blockGL i).val_inv
      · rw [hmul]; convert hone using 2; funext i; exact (blockGL i).inv_val
    let JfullGL : GL (Fin n) (ZMod 2) := ⟨Jfull, JfullInv, hJfull_mul.1, hJfull_mul.2⟩
    -- Notice `Jfull` acts as identity outside `sub` and preserves the `sub` subspace!
    have hJfull_off : ∀ q : Fin n, (¬∃ j : Fin k, sub j = q) →
        (∀ q' : Fin n, Jfull q q' = if q = q' then 1 else 0) ∧
        (∀ q' : Fin n, Jfull q' q = if q' = q then 1 else 0) := by
      intro q hq
      obtain ⟨⟨i, t⟩, rfl⟩ := eSig.surjective q
      have hr1 : r i = 1 := by
        by_contra hne
        have hmem : (⟨i, t⟩ : Σ l, Fin (r l)) ∈ nonOneIdx := by simp [nonOneIdx, hne]
        exact hq ⟨eNonOne.symm ⟨⟨i, t⟩, hmem⟩, by
          change eSig (eNonOne (eNonOne.symm ⟨⟨i, t⟩, hmem⟩)).1 = eSig ⟨i, t⟩
          rw [Equiv.apply_symm_apply]⟩
      have hbi : (blockGL i).val = 1 := by rw [hblk_one i hr1]; rfl
      constructor <;> (
        intro q'
        obtain ⟨⟨i', t'⟩, rfl⟩ := eSig.surjective q'
        by_cases hii : i = i'
        · subst hii
          change sigmaBlockDiag _ _ _ (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i, _⟩))
            (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i, _⟩)) = _
          rw [sigmaBlockDiag_apply_same, hbi, Matrix.one_apply]
          have hiff : t = t' ↔ eSig ⟨i, t⟩ = eSig ⟨i, t'⟩ := by
            rw [eSig.apply_eq_iff_eq, Sigma.mk.inj_iff]; simp
          have hiff' : t' = t ↔ eSig ⟨i, t'⟩ = eSig ⟨i, t⟩ := by
            rw [eSig.apply_eq_iff_eq, Sigma.mk.inj_iff]; simp
          first | exact if_congr hiff rfl rfl | exact if_congr hiff' rfl rfl
        · have hne1 : eSig ⟨i, t⟩ ≠ eSig ⟨i', t'⟩ :=
            fun h ↦ hii (Sigma.mk.inj_iff.mp (eSig.injective h)).1
          have hne2 : eSig ⟨i', t'⟩ ≠ eSig ⟨i, t⟩ := hne1.symm
          first
          | (rw [ite_eq_right hne1]; exact sigmaBlockDiag_apply_ne _ _ _ hii t t')
          | (rw [ite_eq_right hne2]; exact sigmaBlockDiag_apply_ne _ _ _ (Ne.symm hii) t' t))
    have hJinv_off : ∀ q : Fin n, (¬∃ j : Fin k, sub j = q) →
        (∀ q' : Fin n, JfullInv q q' = if q = q' then 1 else 0) ∧
        (∀ q' : Fin n, JfullInv q' q = if q' = q then 1 else 0) := by
      intro q hq
      obtain ⟨⟨i, t⟩, rfl⟩ := eSig.surjective q
      have hr1 : r i = 1 := by
        by_contra hne
        have hmem : (⟨i, t⟩ : Σ l, Fin (r l)) ∈ nonOneIdx := by simp [nonOneIdx, hne]
        exact hq ⟨eNonOne.symm ⟨⟨i, t⟩, hmem⟩, by
          change eSig (eNonOne (eNonOne.symm ⟨⟨i, t⟩, hmem⟩)).1 = eSig ⟨i, t⟩
          rw [Equiv.apply_symm_apply]⟩
      have hbi : (blockGL i).inv = 1 := by rw [hblk_one i hr1]; rfl
      constructor <;> (
        intro q'
        obtain ⟨⟨i', t'⟩, rfl⟩ := eSig.surjective q'
        by_cases hii : i = i'
        · subst hii
          change sigmaBlockDiag _ _ _ (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i, _⟩))
            (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨i, _⟩)) = _
          rw [sigmaBlockDiag_apply_same, hbi, Matrix.one_apply]
          have hiff : t = t' ↔ eSig ⟨i, t⟩ = eSig ⟨i, t'⟩ := by
            rw [eSig.apply_eq_iff_eq, Sigma.mk.inj_iff]; simp
          have hiff' : t' = t ↔ eSig ⟨i, t'⟩ = eSig ⟨i, t⟩ := by
            rw [eSig.apply_eq_iff_eq, Sigma.mk.inj_iff]; simp
          first | exact if_congr hiff rfl rfl | exact if_congr hiff' rfl rfl
        · have hne1 : eSig ⟨i, t⟩ ≠ eSig ⟨i', t'⟩ :=
            fun h ↦ hii (Sigma.mk.inj_iff.mp (eSig.injective h)).1
          have hne2 : eSig ⟨i', t'⟩ ≠ eSig ⟨i, t⟩ := hne1.symm
          first
          | (rw [ite_eq_right hne1]; exact sigmaBlockDiag_apply_ne _ _ _ hii t t')
          | (rw [ite_eq_right hne2]; exact sigmaBlockDiag_apply_ne _ _ _ (Ne.symm hii) t' t))
    let B : GL (Fin k) (ZMod 2) :=
      ⟨Matrix.of fun a b ↦ Jfull (sub a) (sub b),
       Matrix.of fun a b ↦ JfullInv (sub a) (sub b),
       by
         ext a b
         rw [Matrix.mul_apply, Matrix.one_apply]
         simp only [Matrix.of_apply]
         have hfull := congrFun (congrFun hJfull_mul.1 (sub a)) (sub b)
         rw [Matrix.mul_apply, Matrix.one_apply] at hfull
         have hsub_sum : ∑ q : Fin n, Jfull (sub a) q * JfullInv q (sub b) =
             ∑ j : Fin k, Jfull (sub a) (sub j) * JfullInv (sub j) (sub b) := by
           rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image sub))]
           · rw [Finset.sum_image (fun x _ y _ h ↦ sub.injective h)]
           · intro q _ hq
             have hnot : ¬∃ j : Fin k, sub j = q := by simpa using hq
             have h1 := (hJfull_off q hnot).2 (sub a)
             have hne : sub a ≠ q := fun h ↦ hnot ⟨a, h⟩
             rw [h1, ite_eq_right hne, zero_mul]
         rw [← hsub_sum, hfull]
         exact if_congr sub.injective.eq_iff rfl rfl,
       by
         ext a b
         rw [Matrix.mul_apply, Matrix.one_apply]
         simp only [Matrix.of_apply]
         have hfull := congrFun (congrFun hJfull_mul.2 (sub a)) (sub b)
         rw [Matrix.mul_apply, Matrix.one_apply] at hfull
         have hsub_sum : ∑ q : Fin n, JfullInv (sub a) q * Jfull q (sub b) =
             ∑ j : Fin k, JfullInv (sub a) (sub j) * Jfull (sub j) (sub b) := by
           rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image sub))]
           · rw [Finset.sum_image (fun x _ y _ h ↦ sub.injective h)]
           · intro q _ hq
             have hnot : ¬∃ j : Fin k, sub j = q := by simpa using hq
             have h1 := (hJinv_off q hnot).2 (sub a)
             have hne : sub a ≠ q := fun h ↦ hnot ⟨a, h⟩
             rw [h1, ite_eq_right hne, zero_mul]
         rw [← hsub_sum, hfull]
         exact if_congr sub.injective.eq_iff rfl rfl⟩
    have hplace_J : place sub (cnotUnitary B) = cnotUnitary JfullGL := by
      apply Subtype.ext; ext y x
      rw [place_apply, cnotUnitary_apply, cnotUnitary_apply]
      have hiff : ((∀ q : Fin n, (¬∃ j : Fin k, sub j = q) → y q = x q) ∧
          vecBoolToZMod2 (y ∘ sub) = B.val *ᵥ vecBoolToZMod2 (x ∘ sub)) ↔
          vecBoolToZMod2 y = Jfull *ᵥ vecBoolToZMod2 x := by
        constructor
        · rintro ⟨hoff, hon⟩
          funext q
          by_cases hq : ∃ j : Fin k, sub j = q
          · obtain ⟨j, rfl⟩ := hq
            have hj := congrFun hon j
            rw [Matrix.mulVec, dotProduct] at hj ⊢
            have hsum : ∑ q' : Fin n, Jfull (sub j) q' * vecBoolToZMod2 x q' =
                ∑ l : Fin k, Jfull (sub j) (sub l) * vecBoolToZMod2 x (sub l) := by
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image sub))]
              · rw [Finset.sum_image (fun u _ v _ h ↦ sub.injective h)]
              · intro q' _ hq'
                have hnot : ¬∃ l : Fin k, sub l = q' := by simpa using hq'
                rw [(hJfull_off q' hnot).2 (sub j),
                  ite_eq_right (fun h ↦ hnot ⟨j, h⟩), zero_mul]
            rw [hsum]; exact hj
          · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single q]
            · rw [(hJfull_off q hq).1 q, ite_eq_left rfl, one_mul]
              exact congrArg boolToZMod2 (hoff q hq)
            · intro q' _ hq'
              rw [(hJfull_off q hq).1 q', ite_eq_right hq'.symm, zero_mul]
            · intro h; exact absurd (Finset.mem_univ q) h
        · intro heq
          refine ⟨fun q hq ↦ ?_, ?_⟩
          · have h1 := congrFun heq q
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single q] at h1
            · rw [(hJfull_off q hq).1 q, ite_eq_left rfl, one_mul] at h1
              exact boolToZMod2.injective h1
            · intro q' _ hq'
              rw [(hJfull_off q hq).1 q', ite_eq_right hq'.symm, zero_mul]
            · intro h; exact absurd (Finset.mem_univ q) h
          · funext j
            have hj := congrFun heq (sub j)
            rw [Matrix.mulVec, dotProduct] at hj ⊢
            have hsum : ∑ q' : Fin n, Jfull (sub j) q' * vecBoolToZMod2 x q' =
                ∑ l : Fin k, Jfull (sub j) (sub l) * vecBoolToZMod2 x (sub l) := by
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image sub))]
              · rw [Finset.sum_image (fun u _ v _ h ↦ sub.injective h)]
              · intro q' _ hq'
                have hnot : ¬∃ l : Fin k, sub l = q' := by simpa using hq'
                rw [(hJfull_off q' hnot).2 (sub j),
                  ite_eq_right (fun h ↦ hnot ⟨j, h⟩), zero_mul]
            change vecBoolToZMod2 (y ∘ sub) j =
              ∑ l : Fin k, Jfull (sub j) (sub l) * vecBoolToZMod2 x (sub l)
            rw [← hsum]; exact hj
      rw [← ite_and, if_congr hiff rfl rfl]
    -- Apply `controlled_cnot_depth_one_on_subset` to `B` and conjugate by `S = rcf.basisChange`.
    obtain ⟨pre₀, corr₀, hpre₀_over, himpl₀, hdep₀, hcnt₀⟩ :=
      controlled_cnot_depth_one_on_subset hk1 hkn sub B
    rw [hplace_J] at himpl₀
    obtain ⟨CS, hCS_over, hCS_mat⟩ := exists_cnotCircuit_of_invertible rcf.basisChange
    obtain ⟨CSinv, hCSinv_over, hCSinv_mat⟩ := exists_cnotCircuit_of_invertible rcf.basisChange⁻¹
    let CS_lift : Circuit (n + 1) := CS.mapWires (targetEmb n)
    let CSinv_lift : Circuit (n + 1) := CSinv.mapWires (targetEmb n)
    have hCS_lift_over : Circuit.IsOver cliffordGateSet CS_lift :=
      isOver_mapWires _ (isOver_mono cnotGateSet_subset_clifford hCS_over)
    have hCSinv_lift_over : Circuit.IsOver cliffordGateSet CSinv_lift :=
      isOver_mapWires _ (isOver_mono cnotGateSet_subset_clifford hCSinv_over)
    have hCSinv_lift_mat : CSinv_lift.matrix = CS_lift.matrix⁻¹ := by
      simp [CS_lift, CSinv_lift, circuit_matrix_mapWires_eq_place, hCS_mat, hCSinv_mat,
        cnotUnitary_inv, map_inv]
    have himpl := implementsWithXMeasurement_conj_clifford himpl₀ CS_lift CSinv_lift
      hCS_lift_over hCSinv_lift_over hCSinv_lift_mat
    have hconj_mat : CS_lift.matrix⁻¹ * controlledUnitary (cnotUnitary JfullGL) * CS_lift.matrix =
        controlledUnitary (cnotUnitary A) := by
      have hA_eq : A = rcf.basisChange⁻¹ * JfullGL * rcf.basisChange := by
        apply Units.ext
        have hval : (fun i ↦ (blockGL i).val) =
            fun i ↦ companionMatrix (r i) (rcf.irred i ^ rcf.exp i) :=
          funext fun i ↦ companionGL_val _ _ _ _
        have hrcf : rcf.basisChange.val * A.val * rcf.basisChange.inv = Jfull := by
          dsimp only [Jfull]; rw [hval]; exact rcf.conj_eq
        change A.val = rcf.basisChange.inv * Jfull * rcf.basisChange.val
        rw [← hrcf, Matrix.mul_assoc, Matrix.mul_assoc, rcf.basisChange.inv_val, Matrix.mul_one,
          ← Matrix.mul_assoc, rcf.basisChange.inv_val, Matrix.one_mul]
      rw [hA_eq, cnotUnitary_mul, cnotUnitary_mul, cnotUnitary_inv,
        show (cnotUnitary rcf.basisChange)⁻¹ * cnotUnitary JfullGL * cnotUnitary rcf.basisChange =
          (cnotUnitary rcf.basisChange)⁻¹ * cnotUnitary JfullGL *
            ((cnotUnitary rcf.basisChange)⁻¹)⁻¹ by simp,
        controlledUnitary_conj]
      simp [CS_lift, circuit_matrix_mapWires_eq_place, hCS_mat, placeTarget_eq_place, map_inv]
    rw [hconj_mat] at himpl
    have hdisj : Disjoint cliffordGateSet toffoliOnlySet := disjoint_clifford_toffoliOnly
    have hCS_dep0 : toffoliDepth (CS_lift.mapWires (mainEmb (n + 1) (2 * n - 1))) = 0 := by
      rw [toffoliDepth_mapWires]
      exact toffoliDepth_eq_zero_of_disjoint hCS_lift_over hdisj
    have hCS_cnt0 : toffoliCount (CS_lift.mapWires (mainEmb (n + 1) (2 * n - 1))) = 0 := by
      rw [toffoliCount_mapWires]
      exact toffoliCount_eq_zero_of_disjoint hCS_lift_over hdisj
    have hdep_eq : toffoliDepth (CS_lift.mapWires (mainEmb (n + 1) (2 * n - 1)) ++ pre₀) = 1 := by
      have hle : toffoliDepth (CS_lift.mapWires (mainEmb (n + 1) (2 * n - 1)) ++ pre₀) ≤ 1 := by
        have h1 := gateDepth_append_le toffoliOnlySet
          (CS_lift.mapWires (mainEmb (n + 1) (2 * n - 1))) pre₀
        have hc0 : gateDepth toffoliOnlySet (CS_lift.mapWires (mainEmb (n + 1) (2 * n - 1))) = 0 :=
          hCS_dep0
        have hp1 : gateDepth toffoliOnlySet pre₀ = 1 := hdep₀
        change gateDepth toffoliOnlySet _ ≤ 1
        omega
      have hge : 1 ≤ toffoliDepth (CS_lift.mapWires (mainEmb (n + 1) (2 * n - 1)) ++ pre₀) := by
        have hsup := gateDepth_le_append_right toffoliOnlySet
          (CS_lift.mapWires (mainEmb (n + 1) (2 * n - 1))) pre₀
        have hp1 : gateDepth toffoliOnlySet pre₀ = 1 := hdep₀
        change 1 ≤ gateDepth toffoliOnlySet _
        omega
      omega
    refine ⟨measAncEmb hkn, CS_lift.mapWires (mainEmb (n + 1) (2 * n - 1)) ++ pre₀,
      fun μ ↦ corr₀ μ ++ CSinv_lift.mapWires (mainEmb (n + 1) (2 * n - 1)),
      isOver_append (isOver_mapWires _ (isOver_mono cliffordGateSet_subset_cliffordToffoli
        hCS_lift_over)) hpre₀_over,
      himpl, by omega, fun _ ↦ hdep_eq, ?_⟩
    rw [toffoliCount_append, hCS_cnt0, hcnt₀, zero_add]

end Papers.arxiv_2512_24982
