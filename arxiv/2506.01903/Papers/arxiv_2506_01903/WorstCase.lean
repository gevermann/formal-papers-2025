module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han-Hsuan Lin, Ronald de Wolf, "Getting
   almost all the bits from a quantum random access code", arXiv:2506.01903,
   https://arxiv.org/abs/2506.01903. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01903.Defs
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Topology.Sion
import Papers.arxiv_2506_01903.PGM

/-!
# Worst-Case QRAC Decoding via Sion's Minimax Theorem

This module formalizes Section 4 (`main.tex:551-587`) and basic
implications of Section 7 (`main.tex:795-802`) of Han-Hsuan Lin and Ronald de Wolf,
*Getting almost all the bits from a quantum random access code* (`arXiv:2506.01903`).

## Main results

* `Papers.arxiv_2506_01903.qrac_worst_case_expected_hamming_dist_le`: Theorem 3
  (`\label{th:QRACmostbitsworstcase}`, `main.tex:580-587`), proving via Sion's minimax theorem
  (`Sion.exists_isSaddlePointOn`) that for every `(n, m, p)`-QRAC with `1/2 ≤ p`, there exists a
  POVM `{Q_y}` such that for every input `x ∈ {0, 1}^n`,
  `E_{y ~ Tr(Q_y ρ_x)} [d_H(x, y)] ≤ 2 p (1 - p) n`.
* `Papers.arxiv_2506_01903.qracWorstCaseBitConjecture_implies_worst_case`: Conjecture 1
  implies Theorem 3.
* `Papers.arxiv_2506_01903.qracWorstCaseBitConjecture_one`: Conjecture 1 holds unconditionally
  when `n = 1`.
-/

public section

namespace Papers.arxiv_2506_01903

open Matrix Finset
open Cslib.Quantum
open scoped ComplexOrder MatrixOrder

/-! ### Compactness and convexity of the set of POVMs and probability simplex -/

section POVMSet

/-- The set of all `A`-outcome POVM effect families on `ℂ^ι`. -/
def povmEffectSet (A ι : Type*) [Fintype A] [DecidableEq ι] :
    Set (A → Matrix ι ι ℂ) :=
  {Q | (∀ a, (Q a).PosSemidef) ∧ ∑ a, Q a = 1}

private theorem povmEffectSet_nonempty {A ι : Type*} [Fintype A] [Nonempty A]
    [Finite ι] [DecidableEq ι] :
    (povmEffectSet A ι).Nonempty := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨a0⟩ := ‹Nonempty A›
  exact ⟨(POVM.const a0).effect, (POVM.const a0).posSemidef, (POVM.const a0).sum_effect⟩

private theorem convex_povmEffectSet {A ι : Type*} [Fintype A] [DecidableEq ι] :
    Convex ℝ (povmEffectSet A ι) := by
  intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab
  refine ⟨fun x ↦ ?_, ?_⟩
  · exact (hQ₁.1 x).smul ha |>.add ((hQ₂.1 x).smul hb)
  · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
      hQ₁.2, hQ₂.2, ← add_smul, hab, one_smul]

private theorem isClosed_posSemidef {ι : Type*} [Finite ι] :
    IsClosed {M : Matrix ι ι ℂ | M.PosSemidef} := by
  let _ := Fintype.ofFinite ι
  have heq :
      {M : Matrix ι ι ℂ | M.PosSemidef} =
        (⋂ i, ⋂ j, {M : Matrix ι ι ℂ | star (M j i) = M i j}) ∩
        (⋂ v : ι → ℂ,
          {M : Matrix ι ι ℂ | (star v ⬝ᵥ (M *ᵥ v)).im = 0} ∩
          {M : Matrix ι ι ℂ | 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re}) := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro hM
      refine ⟨fun i j ↦ ?_, fun v ↦ ?_⟩
      · simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.isHermitian.eq i) j
      · have hnn := Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)
        exact ⟨hnn.2.symm, hnn.1⟩
    · rintro ⟨hherm, hquad⟩
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
      · ext i j
        exact hherm i j
      · exact Complex.nonneg_iff.mpr ⟨(hquad v).2, (hquad v).1.symm⟩
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    have hc1 : Continuous fun M : Matrix ι ι ℂ ↦ star (M j i) :=
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    have hc2 : Continuous fun M : Matrix ι ι ℂ ↦ M i j :=
      (continuous_apply j).comp (continuous_apply i)
    exact isClosed_eq hc1 hc2
  · refine isClosed_iInter fun v ↦ ?_
    have hq : Continuous fun M : Matrix ι ι ℂ ↦ star v ⬝ᵥ (M *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact (isClosed_eq (Complex.continuous_im.comp hq) continuous_const).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp hq))

private theorem isClosed_povmEffectSet {A ι : Type*} [Fintype A] [Finite ι] [DecidableEq ι] :
    IsClosed (povmEffectSet A ι) := by
  have heq :
      povmEffectSet A ι =
        (⋂ a : A, (fun Q : A → Matrix ι ι ℂ ↦ Q a) ⁻¹' {M : Matrix ι ι ℂ | M.PosSemidef}) ∩
        {Q : A → Matrix ι ι ℂ | ∑ a, Q a = 1} := by
    ext Q
    simp [povmEffectSet]
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun a ↦ isClosed_posSemidef.preimage (continuous_apply a)
  · exact isClosed_eq (by fun_prop) continuous_const

private theorem norm_entry_le_one_of_posSemidef_le_one {ι : Type*} [Finite ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) (i j : ι) :
    ‖M i j‖ ≤ 1 := by
  let _ := Fintype.ofFinite ι
  have hdiag_le (k : ι) : (M k k).re ≤ 1 := by
    have hnn := (Complex.nonneg_iff.mp (hM1.dotProduct_mulVec_nonneg (Pi.single k (1 : ℂ)))).1
    have hval : star (Pi.single k (1 : ℂ)) ⬝ᵥ ((1 - M) *ᵥ Pi.single k (1 : ℂ)) = 1 - M k k := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval, Complex.sub_re, Complex.one_re] at hnn
    linarith
  by_cases hij : M i j = 0
  · simp [hij]
  · set c : ℂ := M i j / (‖M i j‖ : ℂ)
    have hnorm_pos : (0 : ℝ) < ‖M i j‖ := norm_pos_iff.mpr hij
    have hnorm_c : ‖c‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
    have hmul_c : star c * M i j = (‖M i j‖ : ℂ) := by
      simp only [c, star_div₀, Complex.star_def, Complex.conj_ofReal]
      have h1 : (starRingEnd ℂ) (M i j) * M i j = ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [div_mul_eq_mul_div, h1]
      have hne : (‖M i j‖ : ℂ) ≠ 0 := by exact_mod_cast hnorm_pos.ne'
      push_cast
      field_simp [hne]
    have hji : star (M i j) = M j i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.isHermitian.eq j) i
    have hmul_c' : c * M j i = (‖M i j‖ : ℂ) := by
      have h := congrArg star hmul_c
      rw [star_mul, star_star, hji] at h
      simpa [Complex.star_def, Complex.conj_ofReal, mul_comm] using h
    let v : ι → ℂ := c • Pi.single i (1 : ℂ) - Pi.single j (1 : ℂ)
    have hquad := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)).1
    have hsingle (a b : ι) : Pi.single a (1 : ℂ) ⬝ᵥ (M *ᵥ Pi.single b (1 : ℂ)) = M a b := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hstar_single (a : ι) :
        star (Pi.single a (1 : ℂ) : ι → ℂ) = Pi.single a (1 : ℂ) := by
      funext k; by_cases h : k = a <;> simp [h]
    have hdot :
        star v ⬝ᵥ (M *ᵥ v) =
          (star c * c) * M i i - star c * M i j - c * M j i + M j j := by
      simp only [v, star_sub, star_smul, hstar_single, Matrix.mulVec_sub, Matrix.mulVec_smul,
        dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsingle]
      ring
    have hcc : star c * c = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_c]
      simp
    rw [hdot, hcc, one_mul, hmul_c, hmul_c'] at hquad
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at hquad
    linarith [hdiag_le i, hdiag_le j]

private theorem isCompact_povmEffectSet {A ι : Type*} [Fintype A] [Finite ι] [DecidableEq ι] :
    IsCompact (povmEffectSet A ι) := by
  classical
  let B : Set (A → Matrix ι ι ℂ) :=
    Set.pi Set.univ fun _ : A ↦
      Set.pi Set.univ fun _ : ι ↦
        Set.pi Set.univ fun _ : ι ↦ Metric.closedBall (0 : ℂ) 1
  have hB : IsCompact B :=
    isCompact_univ_pi fun _ ↦
      isCompact_univ_pi fun _ ↦
        isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1
  refine hB.of_isClosed_subset isClosed_povmEffectSet fun Q hQ ↦ ?_
  intro a _ i _ j _
  rw [Metric.mem_closedBall, dist_zero_right]
  have hle1 : (1 - Q a).PosSemidef := by
    have hsum : ∑ b ∈ Finset.univ.erase a, Q b = 1 - Q a := by
      have := Finset.add_sum_erase Finset.univ Q (Finset.mem_univ a)
      rw [hQ.2] at this
      exact eq_sub_of_add_eq' this
    rw [← hsum]
    exact Matrix.posSemidef_sum _ fun b _ ↦ hQ.1 b
  exact norm_entry_le_one_of_posSemidef_le_one (hQ.1 a) hle1 i j

private def probSimplex (X : Type*) [Fintype X] : Set (X → ℝ) :=
  {P | (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1}

private theorem convex_probSimplex {X : Type*} [Fintype X] : Convex ℝ (probSimplex X) := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb hab
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hP₁.1 x)) (mul_nonneg hb (hP₂.1 x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hP₁.2, hP₂.2]
  linarith

private theorem isCompact_probSimplex {X : Type*} [Fintype X] : IsCompact (probSimplex X) := by
  have hcl : IsClosed (probSimplex X) := by
    have heq : probSimplex X =
        (⋂ x : X, {P : X → ℝ | 0 ≤ P x}) ∩ {P : X → ℝ | ∑ x, P x = 1} := by
      ext P; simp [probSimplex]
    rw [heq]
    exact (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hB : IsCompact (Set.pi Set.univ fun _ : X ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hB.of_isClosed_subset hcl fun P hP x _ ↦ ⟨hP.1 x, ?_⟩
  calc
    P x ≤ ∑ y : X, P y := Finset.single_le_sum (fun y _ ↦ hP.1 y) (Finset.mem_univ x)
    _ = 1 := hP.2

end POVMSet

/-! ### Section 4: Theorem 3 (`\label{th:QRACmostbitsworstcase}`, `main.tex:580-587`) -/

section WorstCase

private noncomputable def hammingGamePayoff {n m : ℕ} {p : ℝ} (C : QRAC n m p)
    (Q : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (P : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, P x *
    ∑ y : Fin n → Bool, (Q y * C.encode x).trace.re * (hammingDist x y : ℝ)

/-- **Theorem 3** (`\label{th:QRACmostbitsworstcase}`, `main.tex:580-587`): for any
`(n, m, p)`-QRAC with `1/2 ≤ p`, there exists a POVM `{Q_y}_{y ∈ {0, 1}^n}` such that for every
input `x ∈ {0, 1}^n`, `E_{y ~ Tr(Q_y ρ_x)} [d_H(x, y)] ≤ 2 p (1 - p) n`. -/
theorem qrac_worst_case_expected_hamming_dist_le {n m : ℕ} {p : ℝ} (hp : 1 / 2 ≤ p)
    (C : QRAC n m p) :
    ∃ Q : POVM (Fin n → Bool) (Fin m → Bool),
      ∀ x : Fin n → Bool, expectedHammingDistAt C Q x ≤ 2 * p * (1 - p) * n := by
  let X := povmEffectSet (Fin n → Bool) (Fin m → Bool)
  let Y := probSimplex (Fin n → Bool)
  let f := hammingGamePayoff C
  have hneX : X.Nonempty := povmEffectSet_nonempty
  have hcX : Convex ℝ X := convex_povmEffectSet
  have hkX : IsCompact X := isCompact_povmEffectSet
  have hneY : Y.Nonempty := by
    let x0 : Fin n → Bool := fun _ ↦ false
    refine ⟨Pi.single x0 (1 : ℝ), fun x ↦ ?_, ?_⟩
    · by_cases h : x = x0 <;> simp [h]
    · simp
  have hcY : Convex ℝ Y := convex_probSimplex
  have hkY : IsCompact Y := isCompact_probSimplex
  have hcont_left (P : (Fin n → Bool) → ℝ) : Continuous fun Q ↦ f Q P := by
    simp only [f, hammingGamePayoff, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Complex.re_sum]
    fun_prop
  have hcont_right (Q : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
      Continuous fun P ↦ f Q P := by
    simp only [f, hammingGamePayoff]
    fun_prop
  have hfy : ∀ P ∈ Y, LowerSemicontinuousOn (fun Q ↦ f Q P) X :=
    fun P _ ↦ (hcont_left P).lowerSemicontinuous.lowerSemicontinuousOn X
  have hfx : ∀ Q ∈ X, UpperSemicontinuousOn (fun P ↦ f Q P) Y :=
    fun Q _ ↦ (hcont_right Q).upperSemicontinuous.upperSemicontinuousOn Y
  have hfy' : ∀ P ∈ Y, QuasiconvexOn ℝ X (fun Q ↦ f Q P) := by
    intro P _
    have hconv : ConvexOn ℝ X (fun Q ↦ f Q P) := by
      refine ⟨hcX, fun Q₁ _ Q₂ _ a b _ _ _ ↦ ?_⟩
      change f (a • Q₁ + b • Q₂) P ≤ a • f Q₁ P + b • f Q₂ P
      have hlin : f (a • Q₁ + b • Q₂) P = a * f Q₁ P + b * f Q₂ P := by
        simp only [f, hammingGamePayoff, Pi.add_apply, Pi.smul_apply,
          Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Complex.add_re,
          Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hlin]
      simp [smul_eq_mul]
    exact hconv.quasiconvexOn
  have hfx' : ∀ Q ∈ X, QuasiconcaveOn ℝ Y (fun P ↦ f Q P) := by
    intro Q _
    have hconc : ConcaveOn ℝ Y (fun P ↦ f Q P) := by
      refine ⟨hcY, fun P₁ _ P₂ _ a b _ _ _ ↦ ?_⟩
      change a • f Q P₁ + b • f Q P₂ ≤ f Q (a • P₁ + b • P₂)
      have hlin : f Q (a • P₁ + b • P₂) = a * f Q P₁ + b * f Q P₂ := by
        simp only [f, hammingGamePayoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hlin]
      simp [smul_eq_mul]
    exact hconc.quasiconcaveOn
  obtain ⟨Qstar, hQstar, Pstar, hPstar, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn hneX hcX hkX hfy hfy' hcY hneY hkY hfx hfx'
  let Qopt : POVM (Fin n → Bool) (Fin m → Bool) := ⟨Qstar, hQstar.1, hQstar.2⟩
  -- Convert Pstar ∈ probSimplex into a PMF and apply Theorem 2 (PGM bound).
  let Ppmf : PMF (Fin n → Bool) :=
    PMF.ofFintype (fun x ↦ ENNReal.ofReal (Pstar x)) <| by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hPstar.1 x), hPstar.2, ENNReal.ofReal_one]
  let Qpgm := pgmPOVM Ppmf C.encode C.isDensityMatrix
  have hQpgm_mem : Qpgm.effect ∈ X := ⟨Qpgm.posSemidef, Qpgm.sum_effect⟩
  have hf_pgm : f Qpgm.effect Pstar = expectedHammingDist C Ppmf Qpgm := by
    simp only [f, hammingGamePayoff, expectedHammingDist_eq_sum, expectedHammingDistAt_eq_sum,
      POVM.densityProb]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show (Ppmf x).toReal = Pstar x by
      simp [Ppmf, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hPstar.1 x)]]
  refine ⟨Qopt, fun x ↦ ?_⟩
  let δx : (Fin n → Bool) → ℝ := Pi.single x (1 : ℝ)
  have hδx_mem : δx ∈ Y := by
    refine ⟨fun z ↦ ?_, ?_⟩
    · by_cases h : z = x <;> simp [δx, h]
    · simp [δx]
  have hf_at : expectedHammingDistAt C Qopt x = f Qstar δx := by
    simp only [f, hammingGamePayoff, expectedHammingDistAt_eq_sum, POVM.densityProb, Qopt, δx]
    symm
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hzx
      simp [Pi.single_eq_of_ne hzx]
    · simp
  calc
    expectedHammingDistAt C Qopt x = f Qstar δx := hf_at
    _ ≤ f Qpgm.effect Pstar := hsaddle Qpgm.effect hQpgm_mem δx hδx_mem
    _ = expectedHammingDist C Ppmf Qpgm := hf_pgm
    _ ≤ 2 * p * (1 - p) * n := qrac_pgm_expected_hamming_dist_le hp C Ppmf

/-- Conjecture 1 (`QRACWorstCaseBitConjecture`) implies Theorem 3. -/
theorem qracWorstCaseBitConjecture_implies_worst_case
    (hconj : QRACWorstCaseBitConjecture) {n m : ℕ} {p : ℝ} (hp : 1 / 2 ≤ p)
    (C : QRAC n m p) :
    ∃ Q : POVM (Fin n → Bool) (Fin m → Bool),
      ∀ x : Fin n → Bool, expectedHammingDistAt C Q x ≤ 2 * p * (1 - p) * n := by
  obtain ⟨Q, hQ⟩ := hconj hp C
  refine ⟨Q, fun x ↦ ?_⟩
  rw [expectedHammingDistAt_eq_sum_bit_error]
  calc
    (∑ i : Fin n, ∑ y : Fin n → Bool, if y i ≠ x i then Q.densityProb (C.encode x) y else 0)
        ≤ ∑ _i : Fin n, 2 * p * (1 - p) := Finset.sum_le_sum fun i _ ↦ hQ x i
    _ = 2 * p * (1 - p) * n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Conjecture 1 holds unconditionally for `n = 1` (immediate from Theorem 3, or directly from the
QRAC decoder). -/
theorem qracWorstCaseBitConjecture_one {m : ℕ} {p : ℝ} (hp : 1 / 2 ≤ p) (C : QRAC 1 m p) :
    ∃ Q : POVM (Fin 1 → Bool) (Fin m → Bool),
      ∀ (x : Fin 1 → Bool) (i : Fin 1),
        (∑ y : Fin 1 → Bool, if y i ≠ x i then Q.densityProb (C.encode x) y else 0) ≤
          2 * p * (1 - p) := by
  obtain ⟨Q, hQ⟩ := qrac_worst_case_expected_hamming_dist_le hp C
  refine ⟨Q, fun x i ↦ ?_⟩
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have h1 := hQ x
  rw [expectedHammingDistAt_eq_sum_bit_error, Fin.sum_univ_one] at h1
  simpa using h1

end WorstCase

end Papers.arxiv_2506_01903
