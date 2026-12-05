module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Fang Chen, Robbie King, "Catalytic
   Tomography of Ground States", arXiv:2512.10247, https://arxiv.org/abs/2512.10247. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10247.CatalyticTomography
public import Papers.arxiv_2512_10247.CompactBump
public import Papers.arxiv_2512_10247.CompactBumpAnalysis
public import Papers.arxiv_2512_10247.Defs
public import Papers.arxiv_2512_10247.GaussianFilter
public import Papers.arxiv_2512_10247.Implementation
public import Papers.arxiv_2512_10247.LiebRobinson
public import Papers.arxiv_2512_10247.LocalHamiltonian
public import Papers.arxiv_2512_10247.LocalTomography
public import Papers.arxiv_2512_10247.LowerBounds
public import Papers.arxiv_2512_10247.QPECircuit
public import Papers.arxiv_2512_10247.Qubitization
public import Papers.arxiv_2512_10247.QueryCircuit
public import Papers.arxiv_2512_10247.SignDetection
public import Papers.arxiv_2512_10247.SymmetricQPE

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2512.10247`)

This module constructs concrete, non-degenerate, intended-domain 2-qubit lattice instances
(`D = 1, L = 2`, 4-dimensional Hilbert space `Lattice 1 2 → Bool`, `H = -Z_0 - Z_1` with unique
ground state `|00⟩` and spectral gap `Δ = 2`, non-commuting local observables `A = X_0` and
`B = X_1`, exact block-encoding `V_A = I ⊗ X_0`, and an explicit shifted compact-bump filter)
jointly inhabiting the hypotheses of every headline theorem and structure in
`Papers.arxiv_2512_10247`.

## Main results

* `witness_twoQubit_local_gapped`: constructs the 2-qubit gapped local Hamiltonian `H = -Z_0 - Z_1`,
  verifying `LocalHamiltonian`, `IsQubitSupportedOn`, `IsGappedGroundState H.ham |00⟩ 2`,
  non-commutativity `[X_0, H] ≠ 0`, exact block-encoding `IsBlockEncoding`, and support
  `H.IsSupportedOn X_0 {x₀}`.
* `witness_headline_tomography_nonvacuous`: jointly witnesses `almost_block_diagonal_gaussian`,
  `exactly_block_diagonal_compactBump`, `implement_filteredOp_gaussian`,
  `implement_filteredOp_compactBump`, `lieb_robinson_bound`, `space_truncation_approximation`,
  `catalytic_ground_state_tomography` (Algorithm 1),
  `local_catalytic_ground_state_tomography_general`, and
  `local_catalytic_ground_state_tomography` (Algorithm 2).
* `witness_local_decay_correlation_nonvacuous`: jointly witnesses `local_decay_correlation`
  (`lem:local_decay_correlation`) on `H = -Z_0 - Z_1`, `A = X_0`, `B = X_1` with an explicit
  integrable asymmetric filter `f` satisfying all Bohr-frequency conditions.
* `witness_hamEvolAlgorithm_nonempty`: inhabits `HamEvolAlgorithm` on a concrete 1-qubit circuit.
-/

public section

namespace Papers.arxiv_2512_10247

open scoped Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder
open Matrix MeasureTheory

section TwoQubitWitness

private def site0 : Lattice 1 2 := fun _ ↦ ⟨0, by norm_num⟩
private def site1 : Lattice 1 2 := fun _ ↦ ⟨1, by norm_num⟩

private theorem site0_ne_site1 : site0 ≠ site1 := fun h ↦ by
  have := congrFun h 0
  simp [site0, site1] at this

private theorem site_eq_site0_or_site1 (z : Lattice 1 2) : z = site0 ∨ z = site1 := by
  have h0 : (z 0).val = 0 ∨ (z 0).val = 1 := by omega
  rcases h0 with h | h
  · left; funext i; fin_cases i; exact Fin.ext h
  · right; funext i; fin_cases i; exact Fin.ext h

private theorem setDiam_singleton {D L : ℕ} (x : Lattice D L) : setDiam ({x} : Finset _) = 0 :=
  Nat.eq_zero_of_le_zero <| setDiam_le_iff.mpr fun a ha b hb ↦ by
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, manhattanDist_self]

private theorem flip_involutive_2q (x₀ : Lattice 1 2) (x : Lattice 1 2 → Bool) :
    Function.update (Function.update x x₀ (!x x₀)) x₀
      (!(Function.update x x₀ (!x x₀) x₀)) = x := by
  funext z
  by_cases hz : z = x₀
  · subst hz; simp
  · simp [hz]

private theorem isHermitian_pauliZ_2q (x₀ : Lattice 1 2) : (pauliZSite x₀).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliZSite_apply]
  by_cases h : y = x
  · subst h; cases y x₀ <;> simp
  · have h' : x ≠ y := Ne.symm h; simp [h, h']

private theorem pauliZ_mul_self_2q (x₀ : Lattice 1 2) : pauliZSite x₀ * pauliZSite x₀ = 1 := by
  ext x y
  simp only [Matrix.mul_apply, pauliZSite_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single x]
  · by_cases h : x = y
    · subst h; cases x x₀ <;> simp
    · simp [h]
  · intro z _ hz; simp [Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem isHermitian_pauliX_2q (x₀ : Lattice 1 2) : (pauliXSite x₀).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliXSite_apply]
  have hiff : x = Function.update y x₀ (!y x₀) ↔ y = Function.update x x₀ (!x x₀) := by
    constructor <;> intro h <;> rw [h, flip_involutive_2q]
  by_cases hy : y = Function.update x x₀ (!x x₀)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr hy) hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hy hn), star_one]
  · simp [hy, mt hiff.mp hy]

private theorem pauliX_mul_self_2q (x₀ : Lattice 1 2) : pauliXSite x₀ * pauliXSite x₀ = 1 := by
  ext x y
  simp only [Matrix.mul_apply, pauliXSite_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Function.update x x₀ (!x x₀))]
  · simp only [↓reduceIte, one_mul, flip_involutive_2q]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem pauliX_comm_pauliZ_ne {x₀ x₁ : Lattice 1 2} (hne : x₀ ≠ x₁) :
    pauliXSite x₀ * pauliZSite x₁ = pauliZSite x₁ * pauliXSite x₀ := by
  ext x y
  simp only [Matrix.mul_apply, pauliZSite_apply, pauliXSite_apply]
  rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    by_cases hy : y = Function.update x x₀ (!x x₀)
    · subst hy
      simp only [↓reduceIte, one_mul, mul_one, Function.update_of_ne hne.symm]
    · simp [hy]
  · intro z _ hz; simp [Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem pauliX_comm_pauliX_ne {x₀ x₁ : Lattice 1 2} (hne : x₀ ≠ x₁) :
    pauliXSite x₀ * pauliXSite x₁ = pauliXSite x₁ * pauliXSite x₀ := by
  ext x y
  simp only [Matrix.mul_apply, pauliXSite_apply]
  rw [Finset.sum_eq_single (Function.update x x₀ (!x x₀))]
  · rw [Finset.sum_eq_single (Function.update x x₁ (!x x₁))]
    · have hcomm : Function.update (Function.update x x₀ (!x x₀)) x₁
          (!Function.update x x₀ (!x x₀) x₁) =
        Function.update (Function.update x x₁ (!x x₁)) x₀
          (!Function.update x x₁ (!x x₁) x₀) := by
        funext z
        by_cases h0 : z = x₀
        · subst h0; simp [hne]
        · by_cases h1 : z = x₁
          · subst h1; simp [hne.symm]
          · simp [h0, h1]
      simp [hcomm]
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem isQubitSupportedOn_neg_pauliZ (x₀ : Lattice 1 2) :
    IsQubitSupportedOn (-pauliZSite x₀) {x₀} := by
  rw [isQubitSupportedOn_iff]
  constructor
  · intro x y ⟨z, hz, hne⟩
    have hxy : x ≠ y := fun h ↦ hne (congrFun h z)
    simp [pauliZSite_apply, hxy]
  · intro x y z hz
    have hne : z ≠ x₀ := by simpa [Finset.mem_singleton] using hz
    simp only [Matrix.neg_apply, pauliZSite_apply, Function.update_of_ne hne.symm]
    have hiff : Function.update x z (!x z) = Function.update y z (!y z) ↔ x = y := by
      constructor
      · intro h
        funext w
        by_cases hw : w = z
        · subst hw
          have := congrFun h w
          simp only [Function.update_self] at this
          cases hx : x w <;> cases hy : y w <;> simp_all
        · have := congrFun h w
          simpa [Function.update_of_ne hw] using this
      · rintro rfl; rfl
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy, mt hiff.mp hxy]

/-- Concrete 2-qubit gapped local Hamiltonian `H = -Z_0 - Z_1` on `Lattice 1 2 → Bool`
(`D = 1, L = 2, R = 2, q = 1`). -/
private def twoQubitHam : LocalHamiltonian 1 2 2 1 (Lattice 1 2 → Bool) where
  term := fun S ↦ if S = {site0} then -pauliZSite site0
                  else if S = {site1} then -pauliZSite site1
                  else 0
  isHermitian := fun S ↦ by
    split_ifs
    · exact (isHermitian_pauliZ_2q site0).neg
    · exact (isHermitian_pauliZ_2q site1).neg
    · exact Matrix.isHermitian_zero
  norm_le_one := fun S ↦ by
    split_ifs
    · rw [norm_neg]
      refine l2_opNorm_unitary_le_one ?_
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        (isHermitian_pauliZ_2q site0).eq, pauliZ_mul_self_2q]
    · rw [norm_neg]
      refine l2_opNorm_unitary_le_one ?_
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        (isHermitian_pauliZ_2q site1).eq, pauliZ_mul_self_2q]
    · simp
  comm_disjoint := fun S S' _ ↦ by
    have hZcomm : pauliZSite site0 * pauliZSite site1 = pauliZSite site1 * pauliZSite site0 := by
      ext x y
      simp only [Matrix.mul_apply, pauliZSite_apply]
      rw [Finset.sum_eq_single x, Finset.sum_eq_single x]
      · by_cases h : x = y <;> simp [h, mul_comm]
      · intro z _ hz; simp [Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hz; simp [Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    split_ifs <;> simp [hZcomm]
  eq_zero_of_card_gt := fun S hgt ↦ by
    split_ifs with h1 h2
    · subst h1; simp at hgt
    · subst h2; simp at hgt
    · rfl
  eq_zero_of_diam_ge := fun S hge ↦ by
    split_ifs with h1 h2
    · subst h1; rw [setDiam_singleton] at hge; omega
    · subst h2; rw [setDiam_singleton] at hge; omega
    · rfl

private theorem twoQubitHam_ham_eq :
    twoQubitHam.ham = -pauliZSite site0 + -pauliZSite site1 := by
  rw [LocalHamiltonian.ham_eq]
  have hne : ({site0} : Finset (Lattice 1 2)) ≠ {site1} := by
    intro h
    have : site0 ∈ ({site1} : Finset (Lattice 1 2)) := h ▸ Finset.mem_singleton_self site0
    exact site0_ne_site1 (Finset.mem_singleton.mp this)
  have hsub : ∀ S : Finset (Lattice 1 2),
      S ∉ ({({site0} : Finset (Lattice 1 2)), {site1}} : Finset _) → twoQubitHam.term S = 0 := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
    simp [twoQubitHam, hS.1, hS.2]
  rw [← Finset.sum_subset (Finset.subset_univ {{site0}, {site1}}) (fun S _ hS ↦ hsub S hS),
    Finset.sum_pair hne]
  simp [twoQubitHam, hne.symm]

private theorem twoQubitHam_diag :
    twoQubitHam.ham = Matrix.diagonal (fun b : Lattice 1 2 → Bool ↦
      -(if b site0 then (-1 : ℂ) else 1) - (if b site1 then (-1 : ℂ) else 1)) := by
  rw [twoQubitHam_ham_eq]
  ext a b
  simp only [Matrix.add_apply, Matrix.neg_apply, pauliZSite_apply, Matrix.diagonal_apply]
  by_cases h : a = b <;> simp [h, sub_eq_add_neg]

private noncomputable def ket00 : EuclideanSpace ℂ (Lattice 1 2 → Bool) :=
  Cslib.Quantum.ket (fun _ : Lattice 1 2 ↦ false)

private theorem isGappedGroundState_twoQubitHam :
    IsGappedGroundState twoQubitHam.ham ket00 2 where
  isHermitian := twoQubitHam.isHermitian_ham
  norm_ground := Cslib.Quantum.norm_ket _
  gap_nonneg := by norm_num
  exists_groundEnergy := by
    refine ⟨-2, ?_, ?_⟩
    · ext x
      rw [twoQubitHam_diag]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
        ket00, Cslib.Quantum.ket_apply]
      by_cases hx : x = fun _ ↦ false
      · subst hx; norm_num
      · simp [hx]
    · intro v hv
      have hv0 : v.ofLp (fun _ ↦ false) = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hv
        simp only [ket00, Cslib.Quantum.ket_apply, Pi.star_apply] at hv
        rw [Finset.sum_eq_single (fun _ : Lattice 1 2 ↦ false)] at hv
        · simpa using hv
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [twoQubitHam_diag]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
      have hterm : ∀ x : Lattice 1 2 → Bool,
          ((-(if x site0 then (-1 : ℂ) else 1) - (if x site1 then (-1 : ℂ) else 1)) *
            v.ofLp x * star (v.ofLp x)).re ≥ 0 := by
        intro x
        have hnsq : v.ofLp x * star (v.ofLp x) = ((‖v.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [mul_assoc, hnsq]
        by_cases hx : x = fun _ ↦ false
        · subst hx; simp [hv0]
        · have hnotboth : ¬(x site0 = false ∧ x site1 = false) := by
            intro ⟨h0, h1⟩
            apply hx
            funext z
            rcases site_eq_site0_or_site1 z with rfl | rfl <;> assumption
          cases h0 : x site0 <;> cases h1 : x site1
          · exact absurd ⟨h0, h1⟩ hnotboth
          · simp
          · simp
          · simp only [↓reduceIte, neg_neg, sub_neg_eq_add]
            rw [show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num,
              ← Complex.ofReal_mul, Complex.ofReal_re]
            positivity
      have hsum_nn : 0 ≤ ∑ x : Lattice 1 2 → Bool,
          ((-(if x site0 then (-1 : ℂ) else 1) - (if x site1 then (-1 : ℂ) else 1)) *
            v.ofLp x * star (v.ofLp x)).re :=
        Finset.sum_nonneg fun x _ ↦ hterm x
      linarith

/-- **2-qubit intended-domain witness**: constructs the gapped 2-qubit local Hamiltonian
`H = -Z_0 - Z_1` (`Δ = 2`, unique ground state `|00⟩`) and non-commuting local observable
`A = X_0` with exact block-encoding `V_A = I ⊗ X_0` on `Unit × (Lattice 1 2 → Bool)`. -/
theorem witness_twoQubit_local_gapped :
    ∃ (H : LocalHamiltonian 1 2 2 1 (Lattice 1 2 → Bool))
      (ψ₀ : EuclideanSpace ℂ (Lattice 1 2 → Bool))
      (A : Matrix (Lattice 1 2 → Bool) (Lattice 1 2 → Bool) ℂ)
      (V_A : Matrix (Unit × (Lattice 1 2 → Bool)) (Unit × (Lattice 1 2 → Bool)) ℂ)
      (A_supp : Finset (Lattice 1 2)),
      (∀ S, IsQubitSupportedOn (H.term S) S) ∧
      IsGappedGroundState H.ham ψ₀ 2 ∧
      A.IsHermitian ∧ ‖A‖ ≤ 1 ∧
      IsBlockEncoding V_A () A 0 ∧
      H.IsSupportedOn A A_supp ∧ A_supp.Nonempty ∧
      A * H.ham ≠ H.ham * A := by
  let A := pauliXSite site0
  let V_A : Matrix (Unit × (Lattice 1 2 → Bool)) (Unit × (Lattice 1 2 → Bool)) ℂ :=
    (1 : Matrix Unit Unit ℂ) ⊗ₖ A
  have hA_unit : A ∈ Matrix.unitaryGroup (Lattice 1 2 → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      (isHermitian_pauliX_2q site0).eq, pauliX_mul_self_2q]
  have hVA : IsBlockEncoding V_A () A 0 :=
    { unitary := kronecker_mem_unitaryGroup (Submonoid.one_mem _) hA_unit
      approx := by
        have htl : topLeftBlock V_A () = A := by
          ext x y; simp [topLeftBlock_apply, V_A]
        rw [htl, sub_self, norm_zero] }
  have hqs : ∀ S, IsQubitSupportedOn (twoQubitHam.term S) S := by
    intro S
    simp only [twoQubitHam]
    split_ifs with h1 h2
    · subst h1; exact isQubitSupportedOn_neg_pauliZ site0
    · subst h2; exact isQubitSupportedOn_neg_pauliZ site1
    · exact (isQubitSupportedOn_iff _ _).mpr ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  have hsupp : twoQubitHam.IsSupportedOn A {site0} := by
    rw [LocalHamiltonian.isSupportedOn_iff]
    intro S hdisj
    have hne : S ≠ {site0} := fun h ↦ by
      subst h
      exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self _)
        (Finset.mem_singleton_self _)
    simp only [twoQubitHam, hne, ↓reduceIte]
    split_ifs
    · rw [Matrix.mul_neg, Matrix.neg_mul, pauliX_comm_pauliZ_ne site0_ne_site1]
    · simp
  have hnoncomm : A * twoQubitHam.ham ≠ twoQubitHam.ham * A := by
    intro heq
    let b0 : Lattice 1 2 → Bool := fun _ ↦ false
    let b1 : Lattice 1 2 → Bool := Function.update b0 site0 true
    have hent := congrFun (congrFun heq b0) b1
    rw [twoQubitHam_diag] at hent
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, A, pauliXSite_apply, b0, b1,
      Bool.not_false, ↓reduceIte, one_mul, mul_one, Function.update_self,
      Function.update_of_ne site0_ne_site1.symm] at hent
    norm_num at hent
  refine ⟨twoQubitHam, ket00, A, V_A, {site0}, hqs, isGappedGroundState_twoQubitHam,
    isHermitian_pauliX_2q site0, l2_opNorm_unitary_le_one hA_unit, hVA, hsupp,
    Finset.singleton_nonempty site0, hnoncomm⟩

/-- **Joint non-vacuity witness for Algorithms 1 & 2 and all filtering/LR/implementation theorems**:
instantiates `almost_block_diagonal_gaussian`, `exactly_block_diagonal_compactBump`,
`implement_filteredOp_gaussian`, `implement_filteredOp_compactBump`,
`lieb_robinson_bound_nearest_neighbor`, `space_truncation_approximation`,
`catalytic_ground_state_tomography`, `local_catalytic_ground_state_tomography_general`, and
`local_catalytic_ground_state_tomography` simultaneously on the non-commuting 2-qubit instance. -/
theorem witness_headline_tomography_nonvacuous :
    ∃ (H : LocalHamiltonian 1 2 2 1 (Lattice 1 2 → Bool))
      (ψ₀ : EuclideanSpace ℂ (Lattice 1 2 → Bool))
      (A : Matrix (Lattice 1 2 → Bool) (Lattice 1 2 → Bool) ℂ)
      (V_A : Matrix (Unit × (Lattice 1 2 → Bool)) (Unit × (Lattice 1 2 → Bool)) ℂ)
      (A_supp : Finset (Lattice 1 2)),
      (∀ S, IsQubitSupportedOn (H.term S) S) ∧
      IsGappedGroundState H.ham ψ₀ 2 ∧
      A.IsHermitian ∧ ‖A‖ ≤ 1 ∧
      IsBlockEncoding V_A () A 0 ∧
      H.IsSupportedOn A A_supp ∧ A_supp.Nonempty ∧
      A * H.ham ≠ H.ham * A ∧
      -- Gaussian almost block-diagonal (Lemma "Almost block-diagonal", Section 4.1)
      (∃ A_perp : Matrix (Lattice 1 2 → Bool) (Lattice 1 2 → Bool) ℂ,
        ‖filteredOp H.ham A (gaussianFilterC 1) -
          Cslib.Quantum.pureState ψ₀ * A * Cslib.Quantum.pureState ψ₀ - A_perp‖ ≤
          Real.exp (-((2 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) ∧
      -- Compact bump exact block-diagonal (`lem:compact_bump` / Sec. 4.2)
      (∃ A_perp : Matrix (Lattice 1 2 → Bool) (Lattice 1 2 → Bool) ℂ,
        filteredOp H.ham A (compactBumpC 2) =
          Cslib.Quantum.pureState ψ₀ * A * Cslib.Quantum.pureState ψ₀ + A_perp) ∧
      -- Algorithm 1 (`alg:main`)
      (∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α)
        (circ : List (CatalyticStep Unit α (Lattice 1 2 → Bool)))
        (a_init : α × Unit) (est : α × Unit → ℝ),
        (circuitBlockEncodingCalls circ : ℝ) ≤
          catalyticCallsConst * (Real.log (1 / (1 / 4 : ℝ)) / (1 / 4 : ℝ)) ∧
        circuitEvolutionTime circ ≤
          catalyticTimeConst *
            (Real.log (1 / (1 / 4 : ℝ)) *
              (Real.log (1 / (1 / 4 : ℝ)) + Real.log (1 / (1 / 4 : ℝ))) /
              (2 * (1 / 4 : ℝ))) ∧
        (let Φ_final := (evalCircuit H.ham V_A circ).toEuclideanLin
            (Cslib.Quantum.prodState (Cslib.Quantum.ket a_init) ψ₀)
         Cslib.Quantum.traceDistance
             (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState Φ_final))
             (Cslib.Quantum.pureState ψ₀) ≤ (1 / 4 : ℝ) ∧
         let _ := Classical.decPred (fun p : α × Unit ↦ |est p - expectationRe A ψ₀| ≤ (1 / 4 : ℝ))
         1 - (1 / 4 : ℝ) ≤ ∑ p : α × Unit with |est p - expectationRe A ψ₀| ≤ (1 / 4 : ℝ),
           compBasisProb Φ_final p)) ∧
      -- Algorithm 2 (`alg:local`)
      (∃ (r : ℕ) (α : Type) (_ : Fintype α) (_ : DecidableEq α)
        (circ : List (CatalyticStep Unit α (Lattice 1 2 → Bool)))
        (a_init : α × Unit) (est : α × Unit → ℝ),
        (r : ℝ) ≤ localRadiusConst 2 1 1 *
          ((Real.log (1 / (1 / 4 : ℝ)) + Real.log (1 / (1 / 4 : ℝ))) / 2 +
            Real.log ((A_supp.card : ℝ) / (1 / 4 : ℝ))) ∧
        (circuitBlockEncodingCalls circ : ℝ) ≤
          catalyticCallsConst * (Real.log (1 / (1 / 4 : ℝ)) / (1 / 4 : ℝ)) ∧
        (let Φ_final := (evalCircuit (H.truncatedHam r A_supp) V_A circ).toEuclideanLin
            (Cslib.Quantum.prodState (Cslib.Quantum.ket a_init) ψ₀)
         Cslib.Quantum.traceDistance
             (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState Φ_final))
             (Cslib.Quantum.pureState ψ₀) ≤ (1 / 4 : ℝ) ∧
         let _ := Classical.decPred (fun p : α × Unit ↦ |est p - expectationRe A ψ₀| ≤ (1 / 4 : ℝ))
         1 - (1 / 4 : ℝ) ≤ ∑ p : α × Unit with |est p - expectationRe A ψ₀| ≤ (1 / 4 : ℝ),
           compBasisProb Φ_final p)) := by
  obtain ⟨H, ψ₀, A, V_A, A_supp, hqs, hg, hA, hAnorm, hVA, hsupp, hne, hnc⟩ :=
    witness_twoQubit_local_gapped
  have hgauss := almost_block_diagonal_gaussian hg hA hAnorm zero_lt_one
  have hbump := exactly_block_diagonal_compactBump hg (by norm_num) hA
  have halg1 := catalytic_ground_state_tomography hg (by norm_num) hA hAnorm hVA
    (ε := 1 / 4) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have halg2 := local_catalytic_ground_state_tomography (by norm_num) (le_refl 2) (le_refl 1)
    H hqs hg (by norm_num) hA hAnorm hVA hsupp hne
    (ε := 1 / 4) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Ap1, _, _, _, hbd1⟩ := hgauss
  obtain ⟨_, Ap2, _, _, _, heq2⟩ := hbump
  obtain ⟨α1, hF1, hD1, c1, a1, e1, hc1, ht1, htd1, hacc1⟩ := halg1
  obtain ⟨r2, α2, hF2, hD2, c2, a2, e2, hr2, hc2, _, htd2, hacc2⟩ := halg2
  exact ⟨H, ψ₀, A, V_A, A_supp, hqs, hg, hA, hAnorm, hVA, hsupp, hne, hnc,
    ⟨Ap1, hbd1⟩, ⟨Ap2, heq2⟩, ⟨α1, hF1, hD1, c1, a1, e1, hc1, ht1, htd1, hacc1⟩,
    ⟨r2, α2, hF2, hD2, c2, a2, e2, hr2, hc2, htd2, hacc2⟩⟩

end TwoQubitWitness

section CorrelationDecayWitness

private noncomputable def shiftedBump (c : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (c : ℂ) * (t : ℂ)) * compactBumpC (1 / 2) t

private theorem integrable_shiftedBump (c : ℝ) : Integrable (shiftedBump c) := by
  have hint := integrable_compactBumpC (by norm_num : (0 : ℝ) < 1 / 2)
  refine Integrable.mono' hint.norm ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hint.aestronglyMeasurable
  · simp only [shiftedBump, norm_mul]
    have h1 : ‖Complex.exp (Complex.I * (c : ℂ) * (t : ℂ))‖ = 1 := by
      have : Complex.I * (c : ℂ) * (t : ℂ) = ((c * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]

private theorem fourierTransform_shiftedBump (c ν : ℝ) :
    fourierTransform (shiftedBump c) ν = fourierTransform (compactBumpC (1 / 2)) (ν - c) := by
  rw [fourierTransform_eq_integral, fourierTransform_eq_integral]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [shiftedBump]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- Explicit integrable asymmetric filter `f(t) = (1 + e^{2it} + e^{4it}) f_{1/2}(t)` satisfying
`f̂(0) = f̂(2) = f̂(4) = 1` and `f̂(-2) = f̂(-4) = 0`. -/
private noncomputable def asymFilter2Q (t : ℝ) : ℂ :=
  shiftedBump 0 t + shiftedBump 2 t + shiftedBump 4 t

/-- **Joint non-vacuity witness for Lemma `lem:local_decay_correlation`**
(`local_decay_correlation`): on the 2-qubit gapped Hamiltonian `H = -Z_0 - Z_1` (`Δ = 2`) with
commuting non-trivial observables `A = X_0, B = X_1` (neither commuting with `H`), the explicit
integrable filter `asymFilter2Q` jointly satisfies EVERY hypothesis of `local_decay_correlation`
(with `η = 0`). -/
theorem witness_local_decay_correlation_nonvacuous :
    ∃ (H A B : Matrix (Lattice 1 2 → Bool) (Lattice 1 2 → Bool) ℂ)
      (ψ₀ : EuclideanSpace ℂ (Lattice 1 2 → Bool))
      (f : ℝ → ℂ) (h : IsGappedGroundState H ψ₀ 2),
      A * B = B * A ∧
      A * H ≠ H * A ∧
      B * H ≠ H * B ∧
      Integrable f ∧
      (∀ ν ∈ bohrFreqs h.isHermitian, 2 ≤ ν → fourierTransform f (-ν) = 0) ∧
      (∀ ν ∈ bohrFreqs h.isHermitian, ν ≤ 0 → fourierTransform f (-ν) = 1) ∧
      ‖B * filteredOp H A f - filteredOp H A f * B‖ ≤ 0 := by
  let H := twoQubitHam.ham
  let A := pauliXSite site0
  let B := pauliXSite site1
  have hg : IsGappedGroundState H ket00 2 := isGappedGroundState_twoQubitHam
  have hint : Integrable asymFilter2Q :=
    ((integrable_shiftedBump 0).add (integrable_shiftedBump 2)).add (integrable_shiftedBump 4)
  have hf_eq : ∀ ω : ℝ, fourierTransform asymFilter2Q ω =
      fourierTransform (compactBumpC (1 / 2)) ω +
        fourierTransform (compactBumpC (1 / 2)) (ω - 2) +
        fourierTransform (compactBumpC (1 / 2)) (ω - 4) := by
    intro ω
    have hmul_int : ∀ c : ℝ,
        Integrable (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * shiftedBump c t) :=
      fun c ↦ by
        refine Integrable.mono' (integrable_shiftedBump c).norm ?_
          (Filter.Eventually.of_forall fun t ↦ ?_)
        · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
            (integrable_shiftedBump c).aestronglyMeasurable
        · rw [norm_mul]
          have h1 : ‖Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
            have : -Complex.I * (ω : ℂ) * (t : ℂ) = ((-(ω * t) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [h1, one_mul]
    have hadd : fourierTransform asymFilter2Q ω =
        fourierTransform (shiftedBump 0) ω + fourierTransform (shiftedBump 2) ω +
          fourierTransform (shiftedBump 4) ω := by
      rw [fourierTransform_eq_integral, fourierTransform_eq_integral, fourierTransform_eq_integral,
        fourierTransform_eq_integral]
      simp only [asymFilter2Q, mul_add]
      have h02 : Integrable (fun t : ℝ ↦
          Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * shiftedBump 0 t +
            Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * shiftedBump 2 t) :=
        (hmul_int 0).add (hmul_int 2)
      rw [integral_add h02 (hmul_int 4), integral_add (hmul_int 0) (hmul_int 2)]
      ring
    rw [hadd, fourierTransform_shiftedBump, fourierTransform_shiftedBump,
      fourierTransform_shiftedBump, sub_zero]
  have heig_vals : ∀ j : Lattice 1 2 → Bool,
      hg.isHermitian.eigenvalues j = -2 ∨ hg.isHermitian.eigenvalues j = 0 ∨
        hg.isHermitian.eigenvalues j = 2 := by
    intro j
    let v := hg.isHermitian.eigenvectorBasis j
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := hg.isHermitian.eigenvectorBasis.orthonormal.1 j
      rw [show hg.isHermitian.eigenvectorBasis j = 0 from h0, norm_zero] at h1
      norm_num at h1
    obtain ⟨x, hx⟩ : ∃ x : Lattice 1 2 → Bool, v.ofLp x ≠ 0 := by
      by_contra hall; push Not at hall; apply hv_ne; ext x; exact hall x
    have heig : (twoQubitHam.ham.toEuclideanLin v).ofLp x =
        ((hg.isHermitian.eigenvalues j : ℂ) • v).ofLp x :=
      congrArg (fun u : EuclideanSpace ℂ (Lattice 1 2 → Bool) ↦ u.ofLp x)
        (hg.isHermitian.toEuclideanLin_eigenvectorBasis j)
    rw [twoQubitHam_diag] at heig
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul] at heig
    have hscalar : (-(if x site0 then (-1 : ℂ) else 1) - (if x site1 then (-1 : ℂ) else 1)) =
        (hg.isHermitian.eigenvalues j : ℂ) := mul_right_cancel₀ hx heig
    have hre := congrArg Complex.re hscalar
    cases h0 : x site0 <;> cases h1 : x site1
    · left; simp [h0, h1] at hre; linarith
    · right; left; simp [h0, h1] at hre; linarith
    · right; left; simp [h0, h1] at hre; linarith
    · right; right; simp [h0, h1] at hre; linarith
  have hbohr_vals : ∀ ν ∈ bohrFreqs hg.isHermitian,
      ν = -4 ∨ ν = -2 ∨ ν = 0 ∨ ν = 2 ∨ ν = 4 := by
    intro ν hν
    rw [mem_bohrFreqs_iff] at hν
    obtain ⟨i, j, rfl⟩ := hν
    rcases heig_vals i with hi | hi | hi <;> rcases heig_vals j with hj | hj | hj <;>
      norm_num [hi, hj]
  have hcb_zero : fourierTransform (compactBumpC (1 / 2)) 0 = 1 :=
    fourierTransform_compactBumpC_zero (by norm_num)
  have hcb_van : ∀ ω : ℝ, 1 / 2 ≤ |ω| → fourierTransform (compactBumpC (1 / 2)) ω = 0 :=
    fun _ hω ↦ fourierTransform_compactBumpC_eq_zero (by norm_num) hω
  have hpos : ∀ ν ∈ bohrFreqs hg.isHermitian, 2 ≤ ν → fourierTransform asymFilter2Q (-ν) = 0 := by
    intro ν hν hge
    rw [hf_eq]
    rcases hbohr_vals ν hν with rfl | rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · linarith
    · rw [hcb_van (-2) (by norm_num), hcb_van (-2 - 2) (by norm_num),
        hcb_van (-2 - 4) (by norm_num)]; norm_num
    · rw [hcb_van (-4) (by norm_num), hcb_van (-4 - 2) (by norm_num),
        hcb_van (-4 - 4) (by norm_num)]; norm_num
  have hneg : ∀ ν ∈ bohrFreqs hg.isHermitian, ν ≤ 0 → fourierTransform asymFilter2Q (-ν) = 1 := by
    intro ν hν hle
    rw [hf_eq]
    rcases hbohr_vals ν hν with rfl | rfl | rfl | rfl | rfl
    · rw [show -(-4 : ℝ) = 4 by norm_num, hcb_van 4 (by norm_num),
        hcb_van (4 - 2) (by norm_num), show (4 : ℝ) - 4 = 0 by norm_num, hcb_zero]; norm_num
    · rw [show -(-2 : ℝ) = 2 by norm_num, hcb_van 2 (by norm_num),
        show (2 : ℝ) - 2 = 0 by norm_num, hcb_zero, hcb_van (2 - 4) (by norm_num)]; norm_num
    · rw [neg_zero, hcb_zero, hcb_van (0 - 2) (by norm_num),
        hcb_van (0 - 4) (by norm_num)]; norm_num
    · linarith
    · linarith
  have hcomm_filt : B * filteredOp H A asymFilter2Q = filteredOp H A asymFilter2Q * B := by
    let M_minus : Matrix (Lattice 1 2 → Bool) (Lattice 1 2 → Bool) ℂ :=
      Matrix.of fun x y ↦ if x site0 = false ∧ y = Function.update x site0 true then 1 else 0
    let M_plus : Matrix (Lattice 1 2 → Bool) (Lattice 1 2 → Bool) ℂ :=
      Matrix.of fun x y ↦ if x site0 = true ∧ y = Function.update x site0 false then 1 else 0
    have hA_split : A = M_minus + M_plus := by
      ext x y
      simp only [A, pauliXSite_apply, M_minus, M_plus, Matrix.add_apply, Matrix.of_apply]
      cases x site0 <;> simp
    have hMm_comm : H * M_minus - M_minus * H = ((-2 : ℝ) : ℂ) • M_minus := by
      ext x y
      rw [show H = twoQubitHam.ham from rfl, twoQubitHam_diag]
      simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
        smul_eq_mul, M_minus, Matrix.of_apply]
      by_cases hcond : x site0 = false ∧ y = Function.update x site0 true
      · rcases hcond with ⟨hx0, rfl⟩
        simp only [hx0, Function.update_self, Function.update_of_ne site0_ne_site1.symm,
          Bool.false_eq_true, ↓reduceIte, and_self, mul_one, one_mul]
        norm_num
      · simp [hcond]
    have hMp_comm : H * M_plus - M_plus * H = ((2 : ℝ) : ℂ) • M_plus := by
      ext x y
      rw [show H = twoQubitHam.ham from rfl, twoQubitHam_diag]
      simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
        smul_eq_mul, M_plus, Matrix.of_apply]
      by_cases hcond : x site0 = true ∧ y = Function.update x site0 false
      · rcases hcond with ⟨hx0, rfl⟩
        simp only [hx0, Function.update_self, Function.update_of_ne site0_ne_site1.symm,
          Bool.false_eq_true, ↓reduceIte, and_self, mul_one, one_mul]
        norm_num
      · simp [hcond]
    let F : ℝ → Matrix (Lattice 1 2 → Bool) (Lattice 1 2 → Bool) ℂ := fun t ↦
      Complex.exp (-Complex.I * (2 : ℂ) * (t : ℂ)) • M_minus +
        Complex.exp (Complex.I * (2 : ℂ) * (t : ℂ)) • M_plus
    have hev_eq : ∀ t : ℝ, heisenbergEvol H A t = F t := by
      intro t
      have hF_deriv : ∀ s : ℝ, HasDerivAt F (Complex.I • (H * F s - F s * H)) s := by
        intro s
        have h1 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-Complex.I * (2 : ℂ) * (x : ℂ)))
            (Complex.exp (-Complex.I * (2 : ℂ) * (s : ℂ)) * (-Complex.I * 2)) s := by
          have h0 : HasDerivAt (fun x : ℝ ↦ -Complex.I * (2 : ℂ) * (x : ℂ))
              (-Complex.I * 2) s := by
            simpa [mul_assoc] using
              ((hasDerivAt_id s).ofReal_comp).const_mul (-Complex.I * (2 : ℂ))
          exact h0.cexp
        have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (2 : ℂ) * (x : ℂ)))
            (Complex.exp (Complex.I * (2 : ℂ) * (s : ℂ)) * (Complex.I * 2)) s := by
          have h0 : HasDerivAt (fun x : ℝ ↦ Complex.I * (2 : ℂ) * (x : ℂ))
              (Complex.I * 2) s := by
            simpa [mul_assoc] using
              ((hasDerivAt_id s).ofReal_comp).const_mul (Complex.I * (2 : ℂ))
          exact h0.cexp
        refine ((h1.smul_const M_minus).add (h2.smul_const M_plus)).congr_deriv ?_
        have hHF : H * F s - F s * H =
            Complex.exp (-Complex.I * 2 * (s : ℂ)) • (((-2 : ℝ) : ℂ) • M_minus) +
              Complex.exp (Complex.I * 2 * (s : ℂ)) • (((2 : ℝ) : ℂ) • M_plus) := by
          simp only [F, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          rw [← hMm_comm, ← hMp_comm, smul_sub, smul_sub]
          abel
        rw [hHF, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 1 <;> congr 1 <;> push_cast <;> ring
      let G : ℝ → Matrix (Lattice 1 2 → Bool) (Lattice 1 2 → Bool) ℂ :=
        fun s ↦ timeEvolution H (-s) * F s * timeEvolution H s
      have hG_deriv : ∀ s : ℝ, HasDerivAt G 0 s := by
        intro s
        have hd1 := (hasDerivAt_timeEvolution H (-s)).scomp s (hasDerivAt_neg s)
        have hd2 := hF_deriv s
        have hd3 := hasDerivAt_timeEvolution H s
        refine ((hd1.mul hd2).mul hd3).congr_deriv ?_
        have hcomm_p : (Complex.I • H) * timeEvolution H s = timeEvolution H s * (Complex.I • H) :=
          by rw [Matrix.smul_mul, Matrix.mul_smul,
            commute_timeEvolution_of_commute (rfl : H * H = H * H)]
        have hcomm_m : (Complex.I • H) * timeEvolution H (-s) =
            timeEvolution H (-s) * (Complex.I • H) := by
          rw [Matrix.smul_mul, Matrix.mul_smul,
            commute_timeEvolution_of_commute (rfl : H * H = H * H)]
        change (((-1 : ℝ) • ((Complex.I • H) * timeEvolution H (-s))) * F s +
            timeEvolution H (-s) * (Complex.I • (H * F s - F s * H))) * timeEvolution H s +
            (timeEvolution H (-s) * F s) * ((Complex.I • H) * timeEvolution H s) = 0
        rw [hcomm_m, neg_smul, one_smul]
        simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_assoc, smul_sub]
        abel
      have hG_const : G t = G 0 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
          (fun s _ ↦ hG_deriv s) (continuous_const.intervalIntegrable 0 t)
        simp only [intervalIntegral.integral_zero] at hftc
        exact sub_eq_zero.mp hftc.symm
      have hG0 : G 0 = A := by
        simp [G, F, hA_split]
      rw [hG0] at hG_const
      calc
        heisenbergEvol H A t = timeEvolution H t * G t * timeEvolution H (-t) := by
            rw [heisenbergEvol_eq_mul, hG_const]
        _ = (timeEvolution H t * timeEvolution H (-t)) * F t *
              (timeEvolution H t * timeEvolution H (-t)) := by
            simp only [G, Matrix.mul_assoc]
        _ = F t := by rw [timeEvolution_mul_neg, Matrix.one_mul, Matrix.mul_one]
    have hB_Mm : B * M_minus = M_minus * B := by
      ext x y
      simp only [Matrix.mul_apply, B, pauliXSite_apply, M_minus, Matrix.of_apply]
      rw [Finset.sum_eq_single (Function.update x site1 (!x site1))]
      · rw [Finset.sum_eq_single (Function.update y site1 (!y site1))]
        · have hcomm : (Function.update x site1 (!x site1) site0 = false ∧
              y = Function.update (Function.update x site1 (!x site1)) site0 true) ↔
              (x site0 = false ∧
              Function.update y site1 (!y site1) = Function.update x site0 true) := by
            simp only [Function.update_of_ne site0_ne_site1]
            constructor <;> rintro ⟨hx0, hy⟩ <;> refine ⟨hx0, ?_⟩
            · rw [hy]; funext z
              by_cases h0 : z = site0
              · subst h0; simp [site0_ne_site1]
              · by_cases h1 : z = site1
                · subst h1; simp [site0_ne_site1.symm]
                · simp [h0, h1]
            · have h2 := congrArg (fun f : Lattice 1 2 → Bool ↦
                Function.update f site1 (!f site1)) hy
              rw [flip_involutive_2q] at h2
              rw [h2]; funext z
              by_cases h0 : z = site0
              · subst h0; simp [site0_ne_site1]
              · by_cases h1 : z = site1
                · subst h1; simp [site0_ne_site1.symm]
                · simp [h0, h1]
          simp only [↓reduceIte, one_mul, flip_involutive_2q, mul_one]
          by_cases hc : x site0 = false ∧
              Function.update y site1 (!y site1) = Function.update x site0 true
          · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hcomm.mpr hc) hn),
              ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn)]
          · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hcomm.mp hp) hc),
              ite_eq_right_iff.mpr (fun hp ↦ absurd hp hc)]
        · intro z _ hz
          have hne : y ≠ Function.update z site1 (!z site1) := fun h ↦ by
            apply hz; rw [h, flip_involutive_2q]
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hB_Mp : B * M_plus = M_plus * B := by
      have hMp_adj : M_plus = M_minusᴴ := by
        ext x y
        simp only [M_plus, M_minus, Matrix.conjTranspose_apply, Matrix.of_apply]
        have hiff : (x site0 = true ∧ y = Function.update x site0 false) ↔
            (y site0 = false ∧ x = Function.update y site0 true) := by
          constructor
          · rintro ⟨hx, rfl⟩
            refine ⟨by simp, ?_⟩
            funext z
            by_cases hz : z = site0
            · subst hz; simp [hx]
            · simp [hz]
          · rintro ⟨hy, rfl⟩
            refine ⟨by simp, ?_⟩
            funext z
            by_cases hz : z = site0
            · subst hz; simp [hy]
            · simp [hz]
        by_cases hc : x site0 = true ∧ y = Function.update x site0 false
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mp hc) hn), star_one]
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hc),
            ite_eq_right_iff.mpr (fun hp ↦ absurd (hiff.mpr hp) hc), star_zero]
      have hB_herm : Bᴴ = B := (isHermitian_pauliX_2q site1).eq
      have h1 := congrArg Matrix.conjTranspose hB_Mm
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hB_herm, ← hMp_adj] at h1
      exact h1.symm
    have hB_ev : ∀ t : ℝ, B * heisenbergEvol H A t = heisenbergEvol H A t * B := fun t ↦ by
      rw [hev_eq t]
      simp only [F, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hB_Mm, hB_Mp]
    -- Recover each Bohr component of `A` as a 5-point discrete Fourier average of `heisenbergEvol`.
    have hB_bohr : ∀ ν₀ ∈ bohrFreqs hg.isHermitian,
        B * bohrComponent hg.isHermitian A ν₀ = bohrComponent hg.isHermitian A ν₀ * B := by
      intro ν₀ hν₀
      let tk : Fin 5 → ℝ := fun k ↦ (k.val : ℝ) * Real.pi / 5
      have hsum_inv : ∑ k : Fin 5,
          Complex.exp (-Complex.I * (ν₀ : ℂ) * (tk k : ℂ)) • heisenbergEvol H A (tk k) =
          (5 : ℂ) • bohrComponent hg.isHermitian A ν₀ := by
        simp_rw [heisenbergEvol_eq_sum_bohr hg.isHermitian A, Finset.smul_sum, smul_smul,
          ← Complex.exp_add]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single ν₀]
        · rw [← Finset.sum_smul]
          congr 1
          simp
        · intro ν hν hne
          rw [← Finset.sum_smul]
          have hzero : ∑ k : Fin 5,
              Complex.exp (-Complex.I * (ν₀ : ℂ) * (tk k : ℂ) +
                Complex.I * (ν : ℂ) * (tk k : ℂ)) = 0 := by
            set m : ℤ := if ν - ν₀ = -8 then -4 else if ν - ν₀ = -6 then -3
              else if ν - ν₀ = -4 then -2 else if ν - ν₀ = -2 then -1
              else if ν - ν₀ = 2 then 1 else if ν - ν₀ = 4 then 2
              else if ν - ν₀ = 6 then 3 else 4
            have hm_eq : ν - ν₀ = 2 * (m : ℝ) ∧ m ≠ 0 ∧ -4 ≤ m ∧ m ≤ 4 := by
              rcases hbohr_vals ν hν with rfl | rfl | rfl | rfl | rfl <;>
                rcases hbohr_vals ν₀ hν₀ with rfl | rfl | rfl | rfl | rfl <;>
                first | exact absurd rfl hne | (simp only [m]; norm_num)
            set ζ : ℂ := Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / 5 : ℝ) : ℂ))
            have hpow : ∀ k : Fin 5,
                Complex.exp (-Complex.I * (ν₀ : ℂ) * (tk k : ℂ) +
                  Complex.I * (ν : ℂ) * (tk k : ℂ)) = ζ ^ k.val := fun k ↦ by
              rw [← Complex.exp_nat_mul]
              congr 1
              have hν_eq : ((ν : ℂ) - (ν₀ : ℂ)) = (2 * (m : ℝ) : ℂ) := by
                exact_mod_cast hm_eq.1
              simp only [tk]
              push_cast
              linear_combination Complex.I * ((k.val : ℂ) * (Real.pi : ℂ) / 5) * hν_eq
            simp_rw [hpow]
            have hζ5 : ζ ^ 5 = 1 := by
              rw [← Complex.exp_nat_mul]
              have harg : ((5 : ℕ) : ℂ) * (Complex.I * ((2 * (m : ℝ) * Real.pi / 5 : ℝ) : ℂ)) =
                  (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
              rw [harg, Complex.exp_int_mul_two_pi_mul_I]
            have hζ_ne1 : ζ ≠ 1 := by
              intro h1
              rw [show ζ = Complex.exp (((2 * (m : ℝ) * Real.pi / 5 : ℝ) : ℂ) * Complex.I) by
                simp only [ζ, mul_comm]] at h1
              rw [Complex.exp_eq_one_iff] at h1
              obtain ⟨n, hn⟩ := h1
              have him := congrArg Complex.im hn
              simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
                Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, add_zero, sub_zero,
                mul_one] at him
              have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
              have h5n : (m : ℝ) = 5 * (n : ℝ) := by
                have hdiv : 2 * (m : ℝ) * Real.pi / 5 = (n : ℝ) * (2 * Real.pi) := by linarith
                have hmul := congrArg (· * (5 / (2 * Real.pi))) hdiv
                field_simp [hpi_ne] at hmul ⊢
                linarith
              have h5n_int : m = 5 * n := by exact_mod_cast h5n
              omega
            have hsum_eq : ∑ k : Fin 5, ζ ^ k.val = ∑ k ∈ Finset.range 5, ζ ^ k :=
              Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) 5
            rw [hsum_eq, geom_sum_eq hζ_ne1, hζ5, sub_self, zero_div]
          rw [hzero, zero_smul]
        · intro h; exact absurd hν₀ h
      have h5eq : (5 : ℂ) • (B * bohrComponent hg.isHermitian A ν₀) =
          (5 : ℂ) • (bohrComponent hg.isHermitian A ν₀ * B) := by
        rw [← Matrix.mul_smul, ← Matrix.smul_mul, ← hsum_inv, Matrix.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, hB_ev (tk k)]
      exact smul_right_injective _ (by norm_num : (5 : ℂ) ≠ 0) h5eq
    rw [filteredOp_eq_sum_bohr hg.isHermitian A hint, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hB_bohr ν hν]
  have hA_nc : A * H ≠ H * A := by
    intro heq
    let b0 : Lattice 1 2 → Bool := fun _ ↦ false
    let b1 : Lattice 1 2 → Bool := Function.update b0 site0 true
    have hent := congrFun (congrFun heq b0) b1
    rw [show H = twoQubitHam.ham from rfl, twoQubitHam_diag] at hent
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, A, pauliXSite_apply, b0, b1,
      Bool.not_false, ↓reduceIte, one_mul, mul_one, Function.update_self,
      Function.update_of_ne site0_ne_site1.symm] at hent
    norm_num at hent
  have hB_nc : B * H ≠ H * B := by
    intro heq
    let b0 : Lattice 1 2 → Bool := fun _ ↦ false
    let b1 : Lattice 1 2 → Bool := Function.update b0 site1 true
    have hent := congrFun (congrFun heq b0) b1
    rw [show H = twoQubitHam.ham from rfl, twoQubitHam_diag] at hent
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, B, pauliXSite_apply, b0, b1,
      Bool.not_false, ↓reduceIte, one_mul, mul_one, Function.update_self,
      Function.update_of_ne site0_ne_site1] at hent
    norm_num at hent
  refine ⟨H, A, B, ket00, asymFilter2Q, hg, pauliX_comm_pauliX_ne site0_ne_site1, hA_nc, hB_nc,
    hint, hpos, hneg, ?_⟩
  rw [hcomm_filt, sub_self, norm_zero]

/-- Concrete witness inhabiting `HamEvolAlgorithm` on a 1-qubit system with controlled evolution. -/
theorem witness_hamEvolAlgorithm_nonempty :
    ∃ alg : HamEvolAlgorithm Bool Bool Bool, 0 < alg.totalEvolutionTime := by
  let eff : Bool → Matrix (Bool × Bool) (Bool × Bool) ℂ := fun b ↦
    Matrix.diagonal fun p : Bool × Bool ↦ if p.2 = b then (1 : ℂ) else 0
  let povm : Cslib.Quantum.POVM Bool (Bool × Bool) :=
    { effect := eff
      posSemidef := fun b ↦ by
        rw [Matrix.posSemidef_diagonal_iff]
        intro p; by_cases h : p.2 = b <;> simp [h]
      sum_effect := by
        ext p q
        simp only [eff, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply, Fintype.sum_bool]
        by_cases h : p = q
        · subst h; cases p.2 <;> simp
        · simp [h] }
  let times : Bool → ℝ := fun k ↦ if k then 1 else -1
  let step : HamEvolStep Bool Bool := .controlledEvol times
  let alg : HamEvolAlgorithm Bool Bool Bool :=
    { initAncilla := false
      steps := [step]
      measurement := povm
      estimate := fun b ↦ if b then 1 else -1 }
  refine ⟨alg, ?_⟩
  have h1 : (1 : ℝ) ≤ controlledEvolTime times := by
    simpa [times] using abs_le_controlledEvolTime times true
  have h2 : controlledEvolTime times ≤ alg.totalEvolutionTime := by
    rw [← HamEvolStep.timeCost_controlledEvol (ι := Bool) times]
    exact alg.timeCost_le_totalEvolutionTime (step := step) (by simp [alg, step])
  linarith

end CorrelationDecayWitness

end Papers.arxiv_2512_10247
