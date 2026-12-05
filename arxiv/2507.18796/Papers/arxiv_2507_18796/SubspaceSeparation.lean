module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Ghosh, Sathyawageeswar Subramanian,
   Wei Zhan, "Unconditional Pseudorandomness against Shallow Quantum Circuits",
   arXiv:2507.18796, https://arxiv.org/abs/2507.18796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18796.SubspaceDesign
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Computational-basis separation for random phased subspace states (`thm:qnc0cte`)

This module proves the computational-basis distinguishability half of **Theorem `thm:qnc0cte`**
(`main.tex` L578–586): measuring `d + 1` copies of a `d`-dimensional random phased subspace state
in the computational basis yields total variation distance at least
`1 - 2^{d + 1} / 2^n - d (d + 1) / 2^n = 1 - O(2^d) / 2^n` from `d + 1` copies of an `n`-qubit
Haar random pure state.

## Main definitions

* `Papers.arxiv_2507_18796.compBasisCopyDist`: computational-basis measurement distribution of
  an `m`-copy `n`-qubit density matrix.

## Main results

* `Papers.arxiv_2507_18796.tvDist_compBasis_phasedSubspace_haar_ge`: **Theorem `thm:qnc0cte`**.

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset MeasureTheory
open scoped ComplexOrder MatrixOrder ENNReal BigOperators

/-! ### Theorem `thm:qnc0cte`: Computational-basis separation on `d + 1` copies -/

/-- Computational-basis measurement distribution of an `m`-copy `n`-qubit density matrix `ρ`. -/
noncomputable def compBasisCopyDist {n m : ℕ}
    (ρ : Matrix (Fin m → Fin n → Bool) (Fin m → Fin n → Bool) ℂ)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) : PMF (Fin m → Fin n → Bool) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (ρ x x).re) (by
    have hnn : ∀ x, 0 ≤ (ρ x x).re := fun x => by
      simpa [Cslib.Quantum.POVM.densityProb_basis] using
        Cslib.Quantum.POVM.basis.densityProb_nonneg hρ.posSemidef x
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hnn x)]
    have htr : ∑ x, (ρ x x).re = 1 := by
      have h1 := congrArg Complex.re hρ.trace_eq_one
      simpa [Matrix.trace, diag_apply, Complex.re_sum] using h1
    rw [htr, ENNReal.ofReal_one])

/-- Probability of measuring `x` under `compBasisCopyDist`. -/
theorem compBasisCopyDist_apply_toReal {n m : ℕ}
    (ρ : Matrix (Fin m → Fin n → Bool) (Fin m → Fin n → Bool) ℂ)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (x : Fin m → Fin n → Bool) :
    (compBasisCopyDist ρ hρ x).toReal = (ρ x x).re := by
  simp only [compBasisCopyDist, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (by
    simpa [Cslib.Quantum.POVM.densityProb_basis] using
      Cslib.Quantum.POVM.basis.densityProb_nonneg hρ.posSemidef x)

/-- **Theorem `thm:qnc0cte` (distinguishability half)** (`main.tex` L578–586):
measuring `d + 1` copies of a `d`-dimensional random phased subspace state in the computational
basis yields a distribution whose total variation distance from measuring `d + 1` copies of an
`n`-qubit Haar random pure state is at least `1 - 2^{d + 1} / 2^n - d (d + 1) / 2^n`
(`= 1 - O(2^d) / 2^n`). Combined with `isApproxStateDesign_phasedSubspace`, this gives the full
separation of Theorem `thm:qnc0cte`. -/
theorem tvDist_compBasis_phasedSubspace_haar_ge {n d : ℕ} (hdn : d < n)
    (μf : PMF ((Fin n → Bool) → Bool)) :
    1 - (2 : ℝ) ^ (d + 1) / (2 : ℝ) ^ n - ((d * (d + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n ≤
      tvDist
        (compBasisCopyDist ((phasedSubspaceEnsemble hdn.le μf).moment (d + 1))
          (isDensityMatrix_moment _ (d + 1)))
        (compBasisCopyDist (haarStateMoment n (d + 1))
          (isDensityMatrix_haarStateMoment n (d + 1))) := by
  classical
  have : Nonempty (SubspaceDim n d) := nonempty_subspaceDim hdn.le
  let P := compBasisCopyDist ((phasedSubspaceEnsemble hdn.le μf).moment (d + 1))
    (isDensityMatrix_moment _ (d + 1))
  let Q := compBasisCopyDist (haarStateMoment n (d + 1))
    (isDensityMatrix_haarStateMoment n (d + 1))
  -- Event `E`: the `d + 1` measured bitstrings are linearly dependent over `𝔽₂`.
  let E : Finset (Fin (d + 1) → Fin n → Bool) := Finset.univ.filter fun x =>
    ¬ LinearIndependent (ZMod 2) (fun i : Fin (d + 1) => bitToF2Equiv n (x i))
  -- Lower bound `tvDist P Q ≥ ∑_{x ∈ E} P x - ∑_{x ∈ E} Q x`.
  have htv_event : ∑ x ∈ E, (P x).toReal - ∑ x ∈ E, (Q x).toReal ≤ tvDist P Q := by
    rw [tvDist_eq_half_sum_abs]
    have hsum0 : ∑ x : Fin (d + 1) → Fin n → Bool, ((P x).toReal - (Q x).toReal) = 0 := by
      rw [Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal,
        Cslib.Probability.PMF.sum_toReal, sub_self]
    have hsplit : ∑ x : Fin (d + 1) → Fin n → Bool, ((P x).toReal - (Q x).toReal) =
        ∑ x ∈ E, ((P x).toReal - (Q x).toReal) +
          ∑ x ∈ Eᶜ, ((P x).toReal - (Q x).toReal) := by
      rw [Finset.sum_add_sum_compl]
    have hle1 : ∑ x ∈ E, ((P x).toReal - (Q x).toReal) ≤
        ∑ x ∈ E, |(P x).toReal - (Q x).toReal| :=
      Finset.sum_le_sum fun x _ => le_abs_self _
    have hle2 : -(∑ x ∈ Eᶜ, ((P x).toReal - (Q x).toReal)) ≤
        ∑ x ∈ Eᶜ, |(P x).toReal - (Q x).toReal| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun x _ => neg_le_abs _
    have hsplit_abs : ∑ x : Fin (d + 1) → Fin n → Bool, |(P x).toReal - (Q x).toReal| =
        ∑ x ∈ E, |(P x).toReal - (Q x).toReal| + ∑ x ∈ Eᶜ, |(P x).toReal - (Q x).toReal| := by
      rw [Finset.sum_add_sum_compl]
    have hsubE : ∑ x ∈ E, ((P x).toReal - (Q x).toReal) =
        ∑ x ∈ E, (P x).toReal - ∑ x ∈ E, (Q x).toReal := Finset.sum_sub_distrib _ _
    linarith
  -- Step 1: Under `P`, every outcome with positive probability lies in a `d`-dim subspace `S`,
  -- hence any `d + 1` outcomes are linearly dependent (`∑_{x ∈ E} P x = 1`).
  have hPE : ∑ x ∈ E, (P x).toReal = 1 := by
    have hcompl0 : ∑ x ∈ Eᶜ, (P x).toReal = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hli : LinearIndependent (ZMod 2) (fun i : Fin (d + 1) => bitToF2Equiv n (x i)) := by
        simpa [E, Finset.mem_compl] using hx
      rw [compBasisCopyDist_apply_toReal, phasedSubspaceEnsemble_moment_eq]
      simp_rw [phasedSubspaceMomentFixed_eq]
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        tensorPowMatrix_apply, Cslib.Quantum.pureState_apply]
      have hsum0 : ∑ S : SubspaceDim n d, ∑ f : (Fin n → Bool) → Bool,
          ((μf f).toReal : ℂ) * ∏ i : Fin (d + 1),
            (phasedSubspaceState S f).ofLp (x i) *
              star ((phasedSubspaceState S f).ofLp (x i)) = 0 := by
        refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun f _ => ?_
        have hnotall : ¬ ∀ i : Fin (d + 1), x i ∈ subspaceBitstrings S := by
          intro hall
          have hliS : LinearIndependent (ZMod 2)
              (fun i : Fin (d + 1) => (⟨bitToF2Equiv n (x i),
                (mem_subspaceBitstrings_iff S (x i)).mp (hall i)⟩ : S.1)) := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            have hg' : ∑ i : Fin (d + 1), g i • bitToF2Equiv n (x i) = 0 := by
              have := congrArg Subtype.val hg
              simpa using this
            exact Fintype.linearIndependent_iff.mp hli g hg'
          have hcard := hliS.fintype_card_le_finrank
          rw [Fintype.card_fin, S.2] at hcard
          omega
        push Not at hnotall
        obtain ⟨i0, hi0⟩ := hnotall
        have hprod0 : (∏ i : Fin (d + 1),
            (phasedSubspaceState S f).ofLp (x i) *
              star ((phasedSubspaceState S f).ofLp (x i))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [phasedSubspaceState_apply, hi0])
        rw [hprod0, mul_zero]
      rw [hsum0, mul_zero, Complex.zero_re]
    have htot := Finset.sum_add_sum_compl E (fun x => (P x).toReal)
    rw [Cslib.Probability.PMF.sum_toReal, hcompl0, add_zero] at htot
    exact htot
  -- Step 2: Split `E` into `E_coll` (not injective) and `E_dist` (injective & linearly dependent)
  let E_coll := E.filter fun x => ¬ Function.Injective x
  let E_dist := E.filter fun x => Function.Injective x
  have hQ_split : ∑ x ∈ E, (Q x).toReal =
      ∑ x ∈ E_dist, (Q x).toReal + ∑ x ∈ E_coll, (Q x).toReal :=
    (Finset.sum_filter_add_sum_filter_not E (fun x => Function.Injective x) _).symm
  -- Step 2a: `∑_{x ∈ E_dist} Q x ≤ 2^{d + 1} / 2^n` via uniform symmetry on injective tuples!
  have hQ_dist : ∑ x ∈ E_dist, (Q x).toReal ≤ (2 : ℝ) ^ (d + 1) / (2 : ℝ) ^ n := by
    let allInj := Finset.univ.filter fun x : Fin (d + 1) → Fin n → Bool => Function.Injective x
    have hQ_inj_const : ∀ x ∈ allInj, (Q x).toReal =
        ((Nat.choose (2 ^ n + d) (d + 1) : ℝ) * ((d + 1).factorial : ℝ))⁻¹ := fun x hx => by
      have hinj : Function.Injective x := (Finset.mem_filter.mp hx).2
      rw [compBasisCopyDist_apply_toReal, haarStateMoment_eq_symProj n (d + 1),
        Matrix.smul_apply, smul_eq_mul, symProj_apply]
      have h1 : #(Finset.univ.filter fun σ : Equiv.Perm (Fin (d + 1)) => x ∘ σ = x) = 1 := by
        have hset : (Finset.univ.filter fun σ : Equiv.Perm (Fin (d + 1)) => x ∘ σ = x) = {1} := by
          ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hσ; exact Equiv.ext fun i => hinj (congrFun hσ i)
          · rintro rfl; rfl
        rw [hset, Finset.card_singleton]
      have h2n : 2 ^ n + (d + 1) - 1 = 2 ^ n + d := Nat.add_sub_cancel _ 1
      rw [h1, h2n, Nat.cast_one, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re,
        mul_inv]
    have hsum_allInj_le1 : ∑ x ∈ allInj, (Q x).toReal ≤ 1 := by
      calc
        ∑ x ∈ allInj, (Q x).toReal ≤ ∑ x : Fin (d + 1) → Fin n → Bool, (Q x).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
        _ = 1 := Cslib.Probability.PMF.sum_toReal Q
    have hE_dist_sub : E_dist ⊆ allInj := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    let TopS : SubspaceDim n n := ⟨⊤, by simp⟩
    have hTopBits : subspaceBitstrings TopS = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [card_subspaceBitstrings TopS]; simp)
    have hallInj_card : allInj.card = ∏ j : Fin (d + 1), (2 ^ n - j.val) := by
      have h := card_distinct_tuples_subspace (t := d + 1) TopS
      rw [hTopBits] at h
      simpa [allInj] using h
    have hallInj_pos : (0 : ℝ) < (allInj.card : ℝ) := by
      have hpos : 0 < ∏ j : Fin (d + 1), (2 ^ n - j.val) :=
        Finset.prod_pos fun j _ => by
          have : j.val < 2 ^ n :=
            j.isLt.trans_le ((Nat.succ_le_of_lt hdn).trans Nat.lt_two_pow_self.le)
          omega
      rw [hallInj_card]; exact_mod_cast hpos
    -- Since `Q` is constant `p0` on `allInj` and `allInj.card * p0 ≤ 1`,
    -- `∑_{x ∈ E_dist} Q x = E_dist.card * p0 ≤ E_dist.card / allInj.card`!
    let p0 : ℝ := ((Nat.choose (2 ^ n + d) (d + 1) : ℝ) * ((d + 1).factorial : ℝ))⁻¹
    have hp0_le : p0 ≤ (allInj.card : ℝ)⁻¹ := by
      have h1 : (allInj.card : ℝ) * p0 ≤ 1 := by
        simpa [Finset.sum_const, nsmul_eq_mul, p0] using
          (Finset.sum_congr rfl hQ_inj_const).symm.trans_le hsum_allInj_le1
      rw [← le_div_iff₀' hallInj_pos, one_div] at h1
      exact h1
    have hsum_Edist : ∑ x ∈ E_dist, (Q x).toReal ≤ (E_dist.card : ℝ) / (allInj.card : ℝ) := by
      have h1 : ∑ x ∈ E_dist, (Q x).toReal = (E_dist.card : ℝ) * p0 := by
        rw [Finset.sum_congr rfl fun x hx => hQ_inj_const x (hE_dist_sub hx),
          Finset.sum_const, nsmul_eq_mul]
      rw [h1, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hp0_le (Nat.cast_nonneg _)
    -- Relate `E_dist.card / allInj.card` to `linDep_fraction_subspace_le TopS (d + 1 ≤ n)`!
    have hEdist_ratio : (E_dist.card : ℝ) / (allInj.card : ℝ) ≤
        ((2 : ℝ) ^ (d + 1) - 1) / (2 : ℝ) ^ n := by
      let allInd := allInj.filter fun x =>
        LinearIndependent (ZMod 2) (fun i : Fin (d + 1) => bitToF2Equiv n (x i))
      have hE_eq : E_dist = allInj.filter fun x =>
          ¬ LinearIndependent (ZMod 2) (fun i : Fin (d + 1) => bitToF2Equiv n (x i)) := by
        ext x; simp [E_dist, E, allInj, and_comm]
      have hadd := Finset.card_filter_add_card_filter_not (s := allInj)
        (fun x => LinearIndependent (ZMod 2) (fun i : Fin (d + 1) => bitToF2Equiv n (x i)))
      rw [← hE_eq] at hadd
      have haddR : (allInd.card : ℝ) + (E_dist.card : ℝ) = (allInj.card : ℝ) := by
        exact_mod_cast hadd
      have hInd_eq : allInd.card =
          #(Finset.filter (fun X => IsLinIndepSet X)
            ((subspaceBitstrings TopS).powersetCard (d + 1))) * (d + 1).factorial := by
        rw [card_linIndep_subsets_mul_fact TopS, ← card_linIndep_tuples_subspace TopS, hTopBits]
        congr 1; ext x
        simp only [allInd, allInj, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hli⟩ => ⟨fun _ => trivial, hli⟩,
          fun ⟨_, hli⟩ => ⟨fun i j hij => hli.injective (congrArg (bitToF2Equiv n) hij), hli⟩⟩
      have hallInj_eq : allInj.card = Nat.choose (2 ^ n) (d + 1) * (d + 1).factorial := by
        rw [hallInj_card, mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
          Nat.descFactorial_eq_prod_range, Fin.prod_univ_eq_prod_range]
      have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hfrac_eq : (E_dist.card : ℝ) / (allInj.card : ℝ) =
          1 - (#(Finset.filter (fun X => IsLinIndepSet X)
            ((subspaceBitstrings TopS).powersetCard (d + 1))) : ℝ) /
              (Nat.choose (2 ^ n) (d + 1) : ℝ) := by
        have h1 : (E_dist.card : ℝ) / (allInj.card : ℝ) =
          1 - (allInd.card : ℝ) / (allInj.card : ℝ) := by
          field_simp [hallInj_pos.ne']; linarith
        rw [h1, hInd_eq, hallInj_eq, Nat.cast_mul, Nat.cast_mul,
          mul_div_mul_right _ _ hfac_pos.ne']
      rw [hfrac_eq]
      exact linDep_fraction_subspace_le TopS (Nat.succ_le_of_lt hdn)
    have hsub1 : ((2 : ℝ) ^ (d + 1) - 1) / (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (d + 1) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  -- Step 2b: `∑_{x ∈ E_coll} Q x ≤ d (d + 1) / 2^n` via pairwise union bound +
  -- `collisionProb_haar`!
  have hQ_coll : ∑ x ∈ E_coll, (Q x).toReal ≤ ((d * (d + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    let pairs : Finset (Fin (d + 1) × Fin (d + 1)) :=
      Finset.univ.filter fun p => p.1 < p.2
    have hE_coll_sub : E_coll ⊆ pairs.biUnion (fun p =>
        Finset.univ.filter fun x : Fin (d + 1) → Fin n → Bool => x p.1 = x p.2) := by
      intro x hx
      have hni : ¬ Function.Injective x := (Finset.mem_filter.mp hx).2
      unfold Function.Injective at hni
      push Not at hni
      obtain ⟨i, j, hij, hne⟩ := hni
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩⟩
    have hpair_prob : ∀ p ∈ pairs,
        ∑ x ∈ Finset.univ.filter (fun x : Fin (d + 1) → Fin n → Bool => x p.1 = x p.2),
          (Q x).toReal = 2 / ((2 : ℝ) ^ n + 1) := by
      intro ⟨i, j⟩ hp
      have hij : i < j := (Finset.mem_filter.mp hp).2
      have hij_ne : i ≠ j := hij.ne
      -- Show the marginal of `Q` on coordinates `(i, j)` equals the 2-copy Haar measurement dist!
      -- Specifically, for any `z : Fin n → Bool`,
      -- `∑_{x : x i = z ∧ x j = z} (haarStateMoment n (d + 1) x x).re = (haarStateMoment n 2 (fun _
      -- => z) (fun _ => z)).re`!
      rw [← collisionProb_haar n]
      -- Group the LHS by the common value `z = x i`
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin (d + 1) → Fin n → Bool => x i)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hflt : (Finset.univ.filter (fun x : Fin (d + 1) → Fin n → Bool => x i = x j)).filter
          (fun x => x i = z) =
          Finset.univ.filter (fun x : Fin (d + 1) → Fin n → Bool => x i = z ∧ x j = z) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, rfl⟩; exact ⟨rfl, h1.symm⟩
        · rintro ⟨rfl, h2⟩; exact ⟨h2.symm, rfl⟩
      rw [hflt]
      -- Compute directly via Bochner integral over `haarUnitaryMeasure`!
      have : CompactSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
        isCompact_iff_compactSpace.mp (isCompact_unitaryGroup (Fin n → Bool))
      have : IsProbabilityMeasure (haarUnitaryMeasure (Fin n → Bool)) :=
        isProbabilityMeasure_haarUnitary (Fin n → Bool)
      have hint_d : ∀ x : Fin (d + 1) → Fin n → Bool,
          Integrable (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
            tensorPowMatrix (d + 1) (Cslib.Quantum.pureState (haarState n U)) x x)
            (haarUnitaryMeasure (Fin n → Bool)) := fun x => by
        have hcont : Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
            tensorPowMatrix (d + 1) (Cslib.Quantum.pureState (haarState n U)) x x := by
          simp_rw [tensorPowMatrix_apply, Cslib.Quantum.pureState_apply]
          refine continuous_finsetProd _ fun k _ => ?_
          have hc : ∀ w : Fin n → Bool,
              Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
                (haarState n U).ofLp w := fun w => by
            have heq : (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => (haarState n U).ofLp w) =
                fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
                  (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) w (bitZero n) := by
              funext U; simp [haarState_eq, Matrix.mulVec, dotProduct]
            rw [heq]
            exact ((continuous_apply (bitZero n)).comp
              (continuous_apply (A := fun _ : Fin n → Bool => (Fin n → Bool) → ℂ) w)).comp
              continuous_subtype_val
          exact (hc (x k)).mul (continuous_star.comp (hc (x k)))
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hre_d : ∀ x : Fin (d + 1) → Fin n → Bool,
          (Q x).toReal = ∫ U, (tensorPowMatrix (d + 1)
              (Cslib.Quantum.pureState (haarState n U)) x x).re
            ∂(haarUnitaryMeasure (Fin n → Bool)) := fun x => by
        rw [compBasisCopyDist_apply_toReal, haarStateMoment_apply]
        have h := Complex.reCLM.integral_comp_comm (hint_d x)
        simpa [Complex.reCLM_apply] using h.symm
      have hint_2 : Integrable (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
          tensorPowMatrix 2 (Cslib.Quantum.pureState (haarState n U))
            (fun _ => z) (fun _ => z)) (haarUnitaryMeasure (Fin n → Bool)) := by
        have hcont : Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
            tensorPowMatrix 2 (Cslib.Quantum.pureState (haarState n U))
              (fun _ => z) (fun _ => z) := by
          simp_rw [tensorPowMatrix_apply, Cslib.Quantum.pureState_apply]
          refine continuous_finsetProd _ fun _ _ => ?_
          have hc : Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
              (haarState n U).ofLp z := by
            have heq : (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => (haarState n U).ofLp z) =
                fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
                  (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z (bitZero n) := by
              funext U; simp [haarState_eq, Matrix.mulVec, dotProduct]
            rw [heq]
            exact ((continuous_apply (bitZero n)).comp
              (continuous_apply (A := fun _ : Fin n → Bool => (Fin n → Bool) → ℂ) z)).comp
              continuous_subtype_val
          exact hc.mul (continuous_star.comp hc)
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hre_2 : (haarStateMoment n 2 (fun _ => z) (fun _ => z)).re =
          ∫ U, (tensorPowMatrix 2 (Cslib.Quantum.pureState (haarState n U))
              (fun _ => z) (fun _ => z)).re
            ∂(haarUnitaryMeasure (Fin n → Bool)) := by
        rw [haarStateMoment_apply]
        have h := Complex.reCLM.integral_comp_comm hint_2
        simpa [Complex.reCLM_apply] using h.symm
      have hint_re : ∀ x : Fin (d + 1) → Fin n → Bool,
          Integrable (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
            (tensorPowMatrix (d + 1) (Cslib.Quantum.pureState (haarState n U)) x x).re)
            (haarUnitaryMeasure (Fin n → Bool)) := fun x =>
        Complex.reCLM.integrable_comp (hint_d x)
      simp_rw [hre_d]
      rw [← integral_finsetSum _ fun x _ => hint_re x, hre_2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only
      rw [← Complex.re_sum]
      congr 1
      -- Pointwise for fixed unit vector `ψ = haarState n U`, sum of `∏_k |ψ_{x k}|^2` over
      -- `{x | x i = z ∧ x j = z}` equals `|ψ_z|^4` because `∑_w |ψ_w|^2 = 1`!
      let ψ := haarState n U
      have hnorm1 : ∑ w : Fin n → Bool, Cslib.Quantum.pureState ψ w w = 1 := by
        have htr := (Cslib.Quantum.isDensityMatrix_pureState (norm_haarState n U)).trace_eq_one
        simpa [Matrix.trace, diag_apply] using htr
      let S_ij : Finset (Fin (d + 1)) := {i, j}
      let eSub : {x : Fin (d + 1) → Fin n → Bool // x i = z ∧ x j = z} ≃
          ({k : Fin (d + 1) // k ∉ S_ij} → Fin n → Bool) :=
        { toFun := fun ⟨x, _⟩ k => x k.1
          invFun := fun y =>
            ⟨fun k => if h : k ∈ S_ij then z else y ⟨k, h⟩,
              ⟨by simp [S_ij], by simp [S_ij]⟩⟩
          left_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext; funext k
            by_cases hk : k ∈ S_ij
            · simp only [S_ij, Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl <;> simp [S_ij, hx.1, hx.2]
            · simp [hk]
          right_inv := fun y => by ext ⟨k, hk⟩; simp [hk] }
      have hsum_eq : (∑ x ∈ Finset.univ.filter (fun x : Fin (d + 1) → Fin n → Bool =>
            x i = z ∧ x j = z), tensorPowMatrix (d + 1) (Cslib.Quantum.pureState ψ) x x) =
          ∑ y : {k : Fin (d + 1) // k ∉ S_ij} → Fin n → Bool,
            (Cslib.Quantum.pureState ψ z z * Cslib.Quantum.pureState ψ z z) *
              ∏ k : {k : Fin (d + 1) // k ∉ S_ij}, Cslib.Quantum.pureState ψ (y k) (y k) := by
        refine Finset.sum_bij (fun x hx => eSub ⟨x, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun x₁ hx₁ x₂ hx₂ h => congrArg Subtype.val (eSub.injective h))
          (fun y _ => ⟨(eSub.symm y).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eSub.symm y).2⟩,
            by simp⟩)
          (fun x hx => ?_)
        have hx2 := (Finset.mem_filter.mp hx).2
        rw [tensorPowMatrix_apply, ← Finset.prod_mul_prod_compl S_ij]
        congr 1
        · rw [Finset.prod_pair hij_ne, hx2.1, hx2.2]
        · refine Finset.prod_bij (fun k hk => ⟨k, Finset.mem_compl.mp hk⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun k _ => ⟨k.1, Finset.mem_compl.mpr k.2, Subtype.ext rfl⟩)
            (fun _ _ => rfl)
      have hps := (Fintype.prod_sum (fun (_ : {k : Fin (d + 1) // k ∉ S_ij}) (w : Fin n → Bool) =>
        Cslib.Quantum.pureState ψ w w)).symm
      rw [hsum_eq, ← Finset.mul_sum, hps,
        Finset.prod_eq_one (fun _ _ => hnorm1), mul_one, tensorPowMatrix_apply, Fin.prod_univ_two]
    have hpairs_card : pairs.card * 2 = d * (d + 1) := by
      have htot := Finset.card_filter_add_card_filter_not (s :=
        (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))))
        (fun p => p.1 < p.2)
      -- Simpler: `pairs.card = Nat.choose (d + 1) 2`!
      let eP : {p : Fin (d + 1) × Fin (d + 1) // p.1 < p.2} ≃
          {s : Finset (Fin (d + 1)) // s ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard 2} :=
        { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
            ⟨{i, j}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij.ne⟩⟩
          invFun := fun ⟨s, hs⟩ => by
            have h2 := (Finset.mem_powersetCard.mp hs).2
            have hne : s.Nonempty := Finset.card_pos.mp (by omega)
            exact ⟨(s.min' hne, s.max' hne), by
              have hle : s.min' hne ≤ s.max' hne := Finset.min'_le s _ (Finset.max'_mem s hne)
              refine lt_of_le_of_ne hle ?_
              intro heq
              have hsub : s ⊆ {s.min' hne} := fun a ha => by
                rw [Finset.mem_singleton]
                exact le_antisymm ((Finset.le_max' s a ha).trans heq.symm.le)
                  (Finset.min'_le s a ha)
              have hle1 : s.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
              omega⟩
          left_inv := fun ⟨⟨i, j⟩, hij⟩ => by
            apply Subtype.ext; dsimp only
            have hmin : ({i, j} : Finset (Fin (d + 1))).min' (Finset.insert_nonempty i {j}) =
              i := by
              refine le_antisymm (Finset.min'_le _ i (by simp)) ?_
              refine Finset.le_min' _ _ _ fun a ha => ?_
              rcases Finset.mem_insert.mp ha with rfl | ha'
              · exact le_rfl
              · rw [Finset.mem_singleton.mp ha']; exact hij.le
            have hmax : ({i, j} : Finset (Fin (d + 1))).max' (Finset.insert_nonempty i {j}) =
              j := by
              refine le_antisymm ?_ (Finset.le_max' _ j (by simp))
              refine Finset.max'_le _ _ _ fun a ha => ?_
              rcases Finset.mem_insert.mp ha with rfl | ha'
              · exact hij.le
              · rw [Finset.mem_singleton.mp ha']
            exact Prod.ext hmin hmax
          right_inv := fun ⟨s, hs⟩ => by
            apply Subtype.ext; dsimp only
            have h2 := (Finset.mem_powersetCard.mp hs).2
            have hne : s.Nonempty := Finset.card_pos.mp (by omega)
            have hlt : s.min' hne < s.max' hne := by
              refine lt_of_le_of_ne (Finset.min'_le s _ (Finset.max'_mem s hne)) ?_
              intro heq
              have hsub : s ⊆ {s.min' hne} := fun a ha => by
                rw [Finset.mem_singleton]
                exact le_antisymm ((Finset.le_max' s a ha).trans heq.symm.le)
                  (Finset.min'_le s a ha)
              have hle1 : s.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
              omega
            refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hlt.ne, h2])
            intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · exact Finset.min'_mem s hne
            · rw [Finset.mem_singleton.mp ha']; exact Finset.max'_mem s hne }
      have hcard : pairs.card = Nat.choose (d + 1) 2 := by
        have hc := Fintype.card_congr eP
        simpa [pairs, Fintype.card_subtype] using hc
      rw [hcard, Nat.choose_two_right, Nat.add_sub_cancel]
      have heven : 2 ∣ (d + 1) * d := by
        rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact dvd_mul_of_dvd_right ⟨k, by ring⟩ _
        · exact dvd_mul_of_dvd_left ⟨k + 1, by ring⟩ _
      rw [Nat.div_mul_cancel heven, mul_comm]
    have hbiUnion_le : ∀ (s : Finset (Fin (d + 1) × Fin (d + 1))),
        ∑ x ∈ s.biUnion (fun p =>
            Finset.univ.filter fun x : Fin (d + 1) → Fin n → Bool => x p.1 = x p.2), (Q x).toReal ≤
          ∑ p ∈ s, ∑ x ∈ Finset.univ.filter (fun x : Fin (d + 1) → Fin n → Bool => x p.1 = x p.2),
            (Q x).toReal := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter
          (s₁ := Finset.univ.filter fun x : Fin (d + 1) → Fin n → Bool => x a.1 = x a.2)
          (s₂ := s.biUnion fun p =>
            Finset.univ.filter fun x : Fin (d + 1) → Fin n → Bool => x p.1 = x p.2)
          (f := fun x => (Q x).toReal)
        have hnn : 0 ≤ ∑ x ∈ (Finset.univ.filter fun x : Fin (d + 1) → Fin n → Bool =>
            x a.1 = x a.2) ∩ s.biUnion (fun p =>
              Finset.univ.filter fun x : Fin (d + 1) → Fin n → Bool => x p.1 = x p.2),
            (Q x).toReal :=
          Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
        linarith
    calc
      ∑ x ∈ E_coll, (Q x).toReal
          ≤ ∑ x ∈ pairs.biUnion (fun p =>
              Finset.univ.filter fun x : Fin (d + 1) → Fin n → Bool => x p.1 = x p.2),
              (Q x).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg hE_coll_sub fun _ _ _ => ENNReal.toReal_nonneg
      _ ≤ ∑ p ∈ pairs, ∑ x ∈ Finset.univ.filter (fun x : Fin (d + 1) → Fin n → Bool =>
            x p.1 = x p.2), (Q x).toReal := hbiUnion_le pairs
      _ = (pairs.card : ℝ) * (2 / ((2 : ℝ) ^ n + 1)) := by
        rw [Finset.sum_congr rfl hpair_prob, Finset.sum_const, nsmul_eq_mul]
      _ = ((d * (d + 1) : ℕ) : ℝ) / ((2 : ℝ) ^ n + 1) := by
        have hpR : (pairs.card : ℝ) * 2 = ((d * (d + 1) : ℕ) : ℝ) := by exact_mod_cast hpairs_card
        rw [mul_div_assoc', hpR]
      _ ≤ ((d * (d + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
  linarith

end Papers.arxiv_2507_18796

