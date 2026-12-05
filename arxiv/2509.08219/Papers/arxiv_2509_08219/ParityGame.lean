module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Jiyoung
   Yun, Ashutosh Rai, Si-Hyeon Lee, Joonwoo Bae, "Enhancing Sum Capacity via Quantum and
   No-Signaling Cooperation Between Transmitters", arXiv:2509.08219v3,
   https://arxiv.org/abs/2509.08219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08219.NonlocalGames

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# $K$-Party Parity Quantum Pseudo-Telepathy Game

The multipartite $K$-party parity game $G_{K\text{-PP}}$ from Section II-C of Nam, Park, Yun,
Rai, Lee, and Bae (`arXiv:2509.08219v3`):

- **$K$-party parity game (`Section II-C`)**: `parityGame K` ($\mathcal{Q}_i = \mathcal{A}_i =
  \{0, 1\}$), $K$-qubit GHZ quantum winning strategy `parityQuantumStrategy K` with
  $p_w^{\mathrm{Q}}(G_{K\text{-PP}}) = 1$, classical maximum winning probability
  $p_w^{\mathrm{C}}(G_{K\text{-PP}}) = \frac{3}{4} + 2^{-(\lceil K/2 \rceil + 1)}$
  (`maxGameWinProb_classical_parityGame`), and `isPseudoTelepathyGame_quantum_parityGame` for all
  $K \ge 3$.

## Main declarations

- `Papers.arxiv_2509_08219.parityGame`,
  `Papers.arxiv_2509_08219.parityQuantumStrategy`,
  `Papers.arxiv_2509_08219.isQuantumCooperation_parityQuantumStrategy`,
  `Papers.arxiv_2509_08219.isWinningStrategy_quantum_parityGame`,
  `Papers.arxiv_2509_08219.maxGameWinProb_quantum_parityGame`,
  `Papers.arxiv_2509_08219.maxGameWinProb_classical_parityGame`,
  `Papers.arxiv_2509_08219.isPseudoTelepathyGame_quantum_parityGame`.

## Source correspondence

In `2608_final.tex` (`arXiv:2509.08219v3`):
- Section II-C ($K$-party parity game $G_{K\text{-PP}}$ for $K \ge 3$ and GHZ quantum winning
  strategy): `parityGame`, `maxGameWinProb_classical_parityGame`,
  `maxGameWinProb_quantum_parityGame`, `isPseudoTelepathyGame_quantum_parityGame`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder ENNReal NNReal Matrix Kronecker
open Finset Function InformationTheory Matrix Set

namespace Papers.arxiv_2509_08219

section ParityGame

/-- The promise-free $K$-party parity game $G_{K\text{-PP}}$ on binary questions and answers
`Fin 2` for `K` parties (`Fin K`): players win unconditionally when $\sum_i q_i$ is odd, and win
when $\sum_i q_i$ is even iff $\sum_i a_i \equiv \frac{1}{2}\sum_i q_i \pmod 2$. -/
def parityGame (K : ℕ) : NonlocalGame (Fin K) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  winningSet :=
    {p | (∑ i : Fin K, (p.1 i).val) % 2 = 1 ∨
      ((∑ i : Fin K, (p.1 i).val) % 2 = 0 ∧
        (∑ i : Fin K, (p.2 i).val) % 2 = ((∑ i : Fin K, (p.1 i).val) / 2) % 2)}

/-- Definitional expansion of `parityGame`. -/
theorem parityGame_def (K : ℕ) :
    parityGame K =
      ⟨{p | (∑ i : Fin K, (p.1 i).val) % 2 = 1 ∨
        ((∑ i : Fin K, (p.1 i).val) % 2 = 0 ∧
          (∑ i : Fin K, (p.2 i).val) % 2 = ((∑ i : Fin K, (p.1 i).val) / 2) % 2)}⟩ := rfl

/-- Membership characterization for `(parityGame K).winningSet`. -/
@[simp, grind =]
theorem mem_winningSet_parityGame_iff {K : ℕ}
    {p : (Fin K → Fin 2) × (Fin K → Fin 2)} :
    p ∈ (parityGame K).winningSet ↔
      (∑ i : Fin K, (p.1 i).val) % 2 = 1 ∨
        ((∑ i : Fin K, (p.1 i).val) % 2 = 0 ∧
          (∑ i : Fin K, (p.2 i).val) % 2 = ((∑ i : Fin K, (p.1 i).val) / 2) % 2) := Iff.rfl

instance (K : ℕ) (p : (Fin K → Fin 2) × (Fin K → Fin 2)) :
    Decidable (p ∈ (parityGame K).winningSet) :=
  inferInstanceAs (Decidable ((∑ i : Fin K, (p.1 i).val) % 2 = 1 ∨
    ((∑ i : Fin K, (p.1 i).val) % 2 = 0 ∧
      (∑ i : Fin K, (p.2 i).val) % 2 = ((∑ i : Fin K, (p.1 i).val) / 2) % 2)))

/-- Amplitude vector of the $K$-qubit GHZ state
$(|0\rangle^{\otimes K} + |1\rangle^{\otimes K}) / \sqrt{2}$. -/
def ghzVec (K : ℕ) : (Fin K → Fin 2) → ℂ :=
  fun σ ↦ if σ = (fun _ ↦ 0) ∨ σ = (fun _ ↦ 1) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

/-- Row vector representation of the $K$-qubit GHZ state. -/
def ghzRow (K : ℕ) : Matrix (Fin 1) (Fin K → Fin 2) ℂ := Matrix.of fun _ σ ↦ ghzVec K σ

/-- Density matrix of the $K$-qubit GHZ state. -/
def ghzDensity (K : ℕ) : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℂ := (ghzRow K)ᴴ * ghzRow K

/-- Rank-1 local projector onto $(|0\rangle + (-1)^{a_i} i^{q_i} |1\rangle) / \sqrt{2}$ for the
$K$-party parity game. -/
def parityLocalProj (q_i a_i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  let φ : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((-1 : ℂ) ^ a_i.val * Complex.I ^ q_i.val)
  let v : Matrix (Fin 1) (Fin 2) ℂ := !![((1 / Real.sqrt 2 : ℝ) : ℂ), φ]
  vᴴ * v

lemma isPOVM_parityLocalProj (q_i : Fin 2) : IsPOVM (parityLocalProj q_i) := by
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hinv2 : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, hsq2]
  have hinv2' : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2 = 2⁻¹ := by
    rw [sq, hinv2]
  refine ⟨fun a_i ↦ Matrix.posSemidef_conjTranspose_mul_self _, ?_⟩
  rw [Fin.sum_univ_two]
  fin_cases q_i <;> ext i j <;> fin_cases i <;> fin_cases j
  all_goals dsimp [parityLocalProj]
  all_goals simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.one_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, star_one, one_mul, mul_one, pow_zero, pow_one,
    one_div, Complex.ofReal_inv, star_inv₀, Complex.star_def,
    Complex.conj_ofReal, star_mul', star_neg, star_one, Complex.conj_I]
  all_goals ring_nf
  all_goals try rw [Complex.I_sq]
  all_goals rw [hinv2']
  all_goals norm_num

lemma ghzDensity_isDensityMatrix {K : ℕ} (hK : 1 ≤ K) :
    (ghzDensity K).IsDensityMatrix := by
  have hne : (fun _ : Fin K ↦ (0 : Fin 2)) ≠ (fun _ : Fin K ↦ (1 : Fin 2)) := by
    intro h
    have h0 := congrFun h ⟨0, hK⟩
    exact absurd h0 (by decide)
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hinv2 : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, hsq2]
  refine Matrix.isDensityMatrix_iff.mpr ⟨Matrix.posSemidef_conjTranspose_mul_self _, ?_⟩
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, ghzDensity, ghzRow, ghzVec, Matrix.mul_apply, Fintype.sum_unique,
    Matrix.conjTranspose_apply, Matrix.of_apply]
  have hterm : ∀ σ : Fin K → Fin 2,
      star (if σ = (fun _ ↦ 0) ∨ σ = (fun _ ↦ 1) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) *
        (if σ = (fun _ ↦ 0) ∨ σ = (fun _ ↦ 1) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) =
      if σ = (fun _ ↦ 0) ∨ σ = (fun _ ↦ 1) then (2 : ℂ)⁻¹ else 0 := fun σ ↦ by
    split_ifs <;> simp [hinv2]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun σ : Fin K → Fin 2 ↦
      σ = (fun _ ↦ 0) ∨ σ = (fun _ ↦ 1)) = {(fun _ ↦ 0), (fun _ ↦ 1)} := by
    ext σ; simp
  rw [hfilt, Finset.sum_pair hne]
  ring

lemma ghzDensity_trace_piKronecker {K : ℕ} (hK : 1 ≤ K) (q a : Fin K → Fin 2) :
    ((Matrix.piKronecker (fun i : Fin K ↦ parityLocalProj (q i) (a i)) *
      ghzDensity K).trace) =
      ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ K *
        (1 + (-1 : ℂ) ^ (∑ i : Fin K, (a i).val) * Complex.I ^ (∑ i : Fin K, (q i).val)) *
        (1 + (-1 : ℂ) ^ (∑ i : Fin K, (a i).val) * (-Complex.I) ^ (∑ i : Fin K, (q i).val)) := by
  have hne : (fun _ : Fin K ↦ (0 : Fin 2)) ≠ (fun _ : Fin K ↦ (1 : Fin 2)) := by
    intro h; exact absurd (congrFun h ⟨0, hK⟩) (by decide)
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hinv2 : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← sq, hsq2]
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let u : Fin K → Fin 2 → ℂ := fun i b ↦
    if b = 0 then 1 else (-1 : ℂ) ^ (a i).val * Complex.I ^ (q i).val
  have hproj_entry : ∀ (i : Fin K) (x y : Fin 2),
      parityLocalProj (q i) (a i) x y = (1 / 2 : ℂ) * star (u i x) * u i y := fun i x y ↦ by
    fin_cases x <;> fin_cases y <;>
      rcases Fin.exists_fin_two.mp ⟨q i, rfl⟩ with hqi | hqi <;>
      rcases Fin.exists_fin_two.mp ⟨a i, rfl⟩ with hai | hai
    all_goals simp [parityLocalProj, u, hqi, hai, Matrix.mul_apply, one_div, Complex.ofReal_inv]
    all_goals ring_nf
    all_goals try rw [Complex.I_sq]
    all_goals try ring_nf
    all_goals rw [hinv2]
    all_goals ring
  have hkron_entry : ∀ σ τ : Fin K → Fin 2,
      Matrix.piKronecker (fun i : Fin K ↦ parityLocalProj (q i) (a i)) σ τ =
        ((1 / 2 : ℝ) : ℂ) ^ K * (∏ i : Fin K, star (u i (σ i))) * (∏ i : Fin K, u i (τ i)) :=
    fun σ τ ↦ by
      rw [Matrix.piKronecker_apply]
      simp_rw [hproj_entry, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      push_cast; ring
  have htr_bra_ket : (Matrix.piKronecker (fun i : Fin K ↦ parityLocalProj (q i) (a i)) *
      ghzDensity K).trace =
      ∑ σ : Fin K → Fin 2, ∑ τ : Fin K → Fin 2,
        Matrix.piKronecker (fun i : Fin K ↦ parityLocalProj (q i) (a i)) σ τ *
          star (ghzVec K τ) * ghzVec K σ := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, ghzDensity, ghzRow, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fintype.sum_unique]
    refine Finset.sum_congr rfl fun τ _ ↦ by ring
  rw [htr_bra_ket]
  have hghz_sum : ∀ f : (Fin K → Fin 2) → ℂ,
      (∑ σ : Fin K → Fin 2, f σ * ghzVec K σ) =
        c * (f (fun _ ↦ 0) + f (fun _ ↦ 1)) := fun f ↦ by
    have hsplit : ∀ σ : Fin K → Fin 2, f σ * ghzVec K σ =
        if σ = (fun _ ↦ 0) ∨ σ = (fun _ ↦ 1) then c * f σ else 0 := fun σ ↦ by
      dsimp [ghzVec, c]; split_ifs <;> ring
    simp_rw [hsplit, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun σ : Fin K → Fin 2 ↦
        σ = (fun _ ↦ 0) ∨ σ = (fun _ ↦ 1)) = {(fun _ ↦ 0), (fun _ ↦ 1)} := by ext σ; simp
    rw [hfilt, Finset.sum_pair hne, mul_add]
  have hstar_sum : ∀ f : (Fin K → Fin 2) → ℂ,
      (∑ σ : Fin K → Fin 2, f σ * star (ghzVec K σ)) =
        c * (f (fun _ ↦ 0) + f (fun _ ↦ 1)) := fun f ↦ by
    have hsplit : ∀ σ : Fin K → Fin 2, f σ * star (ghzVec K σ) =
        if σ = (fun _ ↦ 0) ∨ σ = (fun _ ↦ 1) then c * f σ else 0 := fun σ ↦ by
      dsimp [ghzVec, c]; split_ifs <;> simp; ring
    simp_rw [hsplit, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun σ : Fin K → Fin 2 ↦
        σ = (fun _ ↦ 0) ∨ σ = (fun _ ↦ 1)) = {(fun _ ↦ 0), (fun _ ↦ 1)} := by ext σ; simp
    rw [hfilt, Finset.sum_pair hne, mul_add]
  have hinner : ∀ σ : Fin K → Fin 2,
      (∑ τ : Fin K → Fin 2,
        Matrix.piKronecker (fun i : Fin K ↦ parityLocalProj (q i) (a i)) σ τ *
          star (ghzVec K τ) * ghzVec K σ) =
      c * ((Matrix.piKronecker (fun i : Fin K ↦ parityLocalProj (q i) (a i)) σ (fun _ ↦ 0) +
        Matrix.piKronecker (fun i : Fin K ↦ parityLocalProj (q i) (a i)) σ (fun _ ↦ 1)) *
        ghzVec K σ) := fun σ ↦ by
    have hrearr : ∀ τ : Fin K → Fin 2,
        Matrix.piKronecker (fun i : Fin K ↦ parityLocalProj (q i) (a i)) σ τ *
          star (ghzVec K τ) * ghzVec K σ =
        (Matrix.piKronecker (fun i : Fin K ↦ parityLocalProj (q i) (a i)) σ τ * ghzVec K σ) *
          star (ghzVec K τ) := fun τ ↦ by ring
    simp_rw [hrearr]
    rw [hstar_sum (fun τ ↦
      Matrix.piKronecker (fun i : Fin K ↦ parityLocalProj (q i) (a i)) σ τ * ghzVec K σ)]
    ring
  simp_rw [hinner, ← Finset.mul_sum, hghz_sum]
  rw [hkron_entry (fun _ ↦ 0) (fun _ ↦ 0), hkron_entry (fun _ ↦ 0) (fun _ ↦ 1),
    hkron_entry (fun _ ↦ 1) (fun _ ↦ 0), hkron_entry (fun _ ↦ 1) (fun _ ↦ 1)]
  have hu0 : (∏ i : Fin K, u i 0) = 1 := Finset.prod_eq_one fun i _ ↦ by simp [u]
  have hu1 : (∏ i : Fin K, u i 1) =
      (-1 : ℂ) ^ (∑ i : Fin K, (a i).val) * Complex.I ^ (∑ i : Fin K, (q i).val) := by
    simp [u, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hsu0 : (∏ i : Fin K, star (u i 0)) = 1 := Finset.prod_eq_one fun i _ ↦ by simp [u]
  have hsu1 : (∏ i : Fin K, star (u i 1)) =
      (-1 : ℂ) ^ (∑ i : Fin K, (a i).val) * (-Complex.I) ^ (∑ i : Fin K, (q i).val) := by
    have hsi : ∀ i : Fin K, star (u i 1) =
        (-1 : ℂ) ^ (a i).val * (-Complex.I) ^ (q i).val := fun i ↦ by
      simp [u, mul_comm]
    simp_rw [hsi, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hu0, hu1, hsu0, hsu1]
  have hc2 : c * c = ((1 / 2 : ℝ) : ℂ) := by
    dsimp [c]; simp [← sq, hinv2]
  calc c * (c * ((((1 / 2 : ℝ) : ℂ) ^ K * 1 * 1 +
          ((1 / 2 : ℝ) : ℂ) ^ K * 1 *
            ((-1 : ℂ) ^ (∑ i : Fin K, (a i).val) * Complex.I ^ (∑ i : Fin K, (q i).val))) +
        (((1 / 2 : ℝ) : ℂ) ^ K *
            ((-1 : ℂ) ^ (∑ i : Fin K, (a i).val) * (-Complex.I) ^ (∑ i : Fin K, (q i).val)) * 1 +
          ((1 / 2 : ℝ) : ℂ) ^ K *
            ((-1 : ℂ) ^ (∑ i : Fin K, (a i).val) * (-Complex.I) ^ (∑ i : Fin K, (q i).val)) *
            ((-1 : ℂ) ^ (∑ i : Fin K, (a i).val) * Complex.I ^ (∑ i : Fin K, (q i).val)))))
      = (c * c) * ((1 / 2 : ℝ) : ℂ) ^ K *
          (1 + (-1 : ℂ) ^ (∑ i : Fin K, (a i).val) * Complex.I ^ (∑ i : Fin K, (q i).val)) *
          (1 + (-1 : ℂ) ^ (∑ i : Fin K, (a i).val) * (-Complex.I) ^ (∑ i : Fin K, (q i).val)) := by
        ring
    _ = _ := by rw [hc2]

/-- $K$-qubit GHZ quantum winning strategy for `parityGame K` ($K \ge 1$). -/
def parityQuantumStrategy (K : ℕ) (hK : 1 ≤ K) :
    DiscreteChannel (Fin K → Fin 2) (Fin K → Fin 2) :=
  fun q ↦ PMF.ofFintype
    (fun a ↦ ENNReal.ofReal
      (RCLike.re ((Matrix.piKronecker
        (fun i : Fin K ↦ parityLocalProj (q i) (a i)) * ghzDensity K).trace)))
    (by
      have hnn : ∀ a : Fin K → Fin 2, 0 ≤ RCLike.re ((Matrix.piKronecker
          (fun i : Fin K ↦ parityLocalProj (q i) (a i)) * ghzDensity K).trace) := fun a ↦ by
        rw [ghzDensity_trace_piKronecker hK]
        set z : ℂ := (-1 : ℂ) ^ (∑ i : Fin K, (a i).val) * Complex.I ^ (∑ i : Fin K, (q i).val)
        have hconj : (-1 : ℂ) ^ (∑ i : Fin K, (a i).val) * (-Complex.I) ^ (∑ i : Fin K, (q i).val) =
            star z := by simp [z]
        rw [hconj, mul_assoc, mul_assoc]
        have hnorm : (1 + z) * (1 + star z) = ((Complex.normSq (1 + z) : ℝ) : ℂ) := by
          have hs : 1 + star z = starRingEnd ℂ (1 + z) := by simp
          rw [hs, Complex.mul_conj]
        rw [hnorm]
        have hre : RCLike.re (((1 / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) ^ K *
            ((Complex.normSq (1 + z) : ℝ) : ℂ))) =
            (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ K * Complex.normSq (1 + z)) := by
          norm_cast
        rw [hre]
        exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Complex.normSq_nonneg _))
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hnn a]
      have hsum : (∑ a : Fin K → Fin 2,
          RCLike.re ((Matrix.piKronecker
            (fun i : Fin K ↦ parityLocalProj (q i) (a i)) * ghzDensity K).trace)) = 1 := by
        rw [← map_sum, ← trace_sum, ← Finset.sum_mul]
        have hkron : (∑ a : Fin K → Fin 2,
            Matrix.piKronecker (fun i : Fin K ↦ parityLocalProj (q i) (a i))) = 1 := by
          ext σ τ; rw [Matrix.sum_apply]; simp_rw [Matrix.piKronecker_apply]
          rw [← Fintype.prod_sum (R := ℂ)
            (f := fun i (b : Fin 2) ↦ parityLocalProj (q i) b (σ i) (τ i))]
          have hprod1 : (∏ i : Fin K, ∑ b : Fin 2, parityLocalProj (q i) b (σ i) (τ i)) =
              ∏ i : Fin K, (1 : Matrix (Fin 2) (Fin 2) ℂ) (σ i) (τ i) :=
            Finset.prod_congr rfl fun i _ ↦ by
              rw [← Matrix.sum_apply, (isPOVM_parityLocalProj (q i)).2]
          rw [hprod1]
          by_cases hστ : σ = τ
          · subst hστ; simp
          · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hστ
            simp only [Matrix.one_apply, hστ, ↓reduceIte]
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
        rw [hkron, one_mul, (ghzDensity_isDensityMatrix hK).re_trace]
      rw [hsum, ENNReal.ofReal_one])

/-- `parityQuantumStrategy K hK` is a quantum cooperation. -/
theorem isQuantumCooperation_parityQuantumStrategy {K : ℕ} (hK : 1 ≤ K) :
    IsQuantumCooperation (parityQuantumStrategy K hK) := by
  refine ⟨fun _ ↦ 2, ghzDensity K, fun _ q_i a_i ↦ parityLocalProj q_i a_i,
    ghzDensity_isDensityMatrix hK, fun _ q_i ↦ isPOVM_parityLocalProj q_i, fun q a ↦ ?_⟩
  have hnn : 0 ≤ RCLike.re ((Matrix.piKronecker
      (fun i : Fin K ↦ parityLocalProj (q i) (a i)) * ghzDensity K).trace) := by
    rw [ghzDensity_trace_piKronecker hK]
    set z : ℂ := (-1 : ℂ) ^ (∑ i : Fin K, (a i).val) * Complex.I ^ (∑ i : Fin K, (q i).val)
    have hconj : (-1 : ℂ) ^ (∑ i : Fin K, (a i).val) * (-Complex.I) ^ (∑ i : Fin K, (q i).val) =
        star z := by simp [z]
    rw [hconj, mul_assoc, mul_assoc]
    have hnorm : (1 + z) * (1 + star z) = ((Complex.normSq (1 + z) : ℝ) : ℂ) := by
      have hs : 1 + star z = starRingEnd ℂ (1 + z) := by simp
      rw [hs, Complex.mul_conj]
    rw [hnorm]
    have hre : RCLike.re (((1 / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) ^ K *
        ((Complex.normSq (1 + z) : ℝ) : ℂ))) =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ K * Complex.normSq (1 + z)) := by norm_cast
    rw [hre]
    exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Complex.normSq_nonneg _))
  dsimp [parityQuantumStrategy]
  exact ENNReal.toReal_ofReal hnn

/-- `parityQuantumStrategy K hK` wins `parityGame K` with probability `1`. -/
theorem isWinningStrategy_quantum_parityGame {K : ℕ} (hK : 1 ≤ K) :
    IsWinningStrategy .quantum (parityGame K) (parityQuantumStrategy K hK) := by
  refine ⟨isQuantumCooperation_parityQuantumStrategy hK,
    gameWinProb_eq_one_iff.mpr fun q a hnot ↦ ?_⟩
  rw [mem_winningSet_parityGame_iff] at hnot
  set sq := ∑ i : Fin K, (q i).val
  set sa := ∑ i : Fin K, (a i).val
  have hsq_even : sq % 2 = 0 := by omega
  have hsa_ne : sa % 2 ≠ (sq / 2) % 2 := fun h ↦ hnot (Or.inr ⟨hsq_even, h⟩)
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hsq_even
  have hI : Complex.I ^ sq = (-1 : ℂ) ^ m := by
    rw [hm, pow_mul, Complex.I_sq]
  have hm_div : sq / 2 = m := by omega
  rw [hm_div] at hsa_ne
  have hsign : (-1 : ℂ) ^ sa * (-1 : ℂ) ^ m = -1 := by
    rw [← pow_add]
    have hodd : (sa + m) % 2 = 1 := by omega
    obtain ⟨k, hk⟩ : ∃ k, sa + m = 2 * k + 1 := ⟨(sa + m) / 2, by omega⟩
    rw [hk, pow_add, pow_mul]; norm_num
  have htr : ((Matrix.piKronecker
      (fun i : Fin K ↦ parityLocalProj (q i) (a i)) * ghzDensity K).trace) = 0 := by
    rw [ghzDensity_trace_piKronecker hK]
    change ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ K *
      (1 + (-1 : ℂ) ^ sa * Complex.I ^ sq) * _ = 0
    rw [hI, hsign]
    ring
  dsimp [parityQuantumStrategy]
  rw [htr, Complex.zero_re, ENNReal.ofReal_zero]

/-- The quantum maximum winning probability in `parityGame K` ($K \ge 1$) is `1`. -/
theorem maxGameWinProb_quantum_parityGame {K : ℕ} (hK : 1 ≤ K) :
    maxGameWinProb .quantum (parityGame K) = 1 :=
  (isWinningStrategy_quantum_parityGame hK).maxGameWinProb_eq_one

private lemma abs_re_prod_one_add_sign_I {K : ℕ} (s : Fin K → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    |(∏ i : Fin K, (1 + (s i : ℂ) * Complex.I)).re| ≤ (2 : ℝ) ^ (K - (K + 1) / 2) := by
  let P : ℂ := ∏ i : Fin K, (1 + (s i : ℂ) * Complex.I)
  have hnormSq : Complex.normSq P = (2 : ℝ) ^ K := by
    dsimp [P]
    rw [map_prod Complex.normSq]
    have hterm : ∀ i : Fin K, Complex.normSq (1 + (s i : ℂ) * Complex.I) = 2 := fun i ↦ by
      rcases hs i with h1 | h1 <;> simp [h1, Complex.normSq_apply] <;> norm_num
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hre_sq : P.re ^ 2 ≤ (2 : ℝ) ^ K := by
    rw [← hnormSq, Complex.normSq_apply]
    nlinarith [sq_nonneg P.im]
  rcases Nat.even_or_odd K with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hexp : m + m - (m + m + 1) / 2 = m := by omega
    rw [hexp]
    have h2 : ((2 : ℝ) ^ (m + m)) = ((2 : ℝ) ^ m) ^ 2 := by
      rw [← pow_mul, mul_two]
    rw [h2] at hre_sq
    nlinarith [abs_nonneg P.re, sq_abs P.re, (show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity)]
  · have hexp : 2 * m + 1 - (2 * m + 1 + 1) / 2 = m := by omega
    rw [hexp]
    clear hnormSq hre_sq hexp
    have hP_form : ∃ ε δ : ℤ, (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧
        P = (ε : ℂ) * ((2 : ℂ) ^ m) * (1 + (δ : ℂ) * Complex.I) := by
      induction m with
      | zero =>
        refine ⟨1, s ⟨0, by omega⟩, Or.inl rfl, hs _, ?_⟩
        dsimp [P]; simp [Finset.univ_unique]
      | succ m ih =>
        let s' : Fin (2 * m + 1) → ℤ := fun i ↦ s ⟨i.val, by omega⟩
        obtain ⟨ε, δ, hε, hδ, hP'⟩ := ih s' (fun i ↦ hs _)
        have hsplit : P = (∏ i : Fin (2 * m + 1), (1 + (s' i : ℂ) * Complex.I)) *
            ((1 + (s ⟨2 * m + 1, by omega⟩ : ℂ) * Complex.I) *
              (1 + (s ⟨2 * m + 2, by omega⟩ : ℂ) * Complex.I)) := by
          change (∏ i : Fin ((2 * m + 1) + 1 + 1), (1 + (s i : ℂ) * Complex.I)) = _
          rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_assoc]
          rfl
        have hpair : ∃ η : ℤ, (η = 1 ∨ η = -1) ∧
            ((1 + (s ⟨2 * m + 1, by omega⟩ : ℂ) * Complex.I) *
              (1 + (s ⟨2 * m + 2, by omega⟩ : ℂ) * Complex.I) =
              (2 : ℂ) * (η : ℂ) ∨
            (1 + (s ⟨2 * m + 1, by omega⟩ : ℂ) * Complex.I) *
              (1 + (s ⟨2 * m + 2, by omega⟩ : ℂ) * Complex.I) =
              (2 : ℂ) * (η : ℂ) * Complex.I) := by
          rcases hs ⟨2 * m + 1, by omega⟩ with h1 | h1 <;>
            rcases hs ⟨2 * m + 2, by omega⟩ with h2 | h2
          · refine ⟨1, Or.inl rfl, Or.inr ?_⟩
            simp [h1, h2]; ring_nf; rw [Complex.I_sq]; ring
          · refine ⟨1, Or.inl rfl, Or.inl ?_⟩
            simp [h1, h2]; ring_nf; rw [Complex.I_sq]; ring
          · refine ⟨1, Or.inl rfl, Or.inl ?_⟩
            simp [h1, h2]; ring_nf; rw [Complex.I_sq]; ring
          · refine ⟨-1, Or.inr rfl, Or.inr ?_⟩
            simp [h1, h2]; ring_nf; rw [Complex.I_sq]; ring
        obtain ⟨η, hη, hpair_eq⟩ := hpair
        rcases hpair_eq with hreal | himag
        · refine ⟨ε * η, δ, ?_, hδ, ?_⟩
          · rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> simp
          · rw [hsplit, hP', hreal, pow_succ]; push_cast; ring
        · refine ⟨ε * η * (-δ), -δ, ?_, ?_, ?_⟩
          · rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;>
              rcases hδ with rfl | rfl <;> simp
          · rcases hδ with rfl | rfl <;> simp
          · rw [hsplit, hP', himag, pow_succ]; push_cast
            calc (ε : ℂ) * (2 : ℂ) ^ m * (1 + (δ : ℂ) * Complex.I) *
                    ((2 : ℂ) * (η : ℂ) * Complex.I)
                = (ε : ℂ) * (η : ℂ) * ((2 : ℂ) ^ m * 2) *
                    (Complex.I + (δ : ℂ) * Complex.I ^ 2) := by
                  ring
              _ = (ε : ℂ) * (η : ℂ) * ((2 : ℂ) ^ m * 2) * (-(δ : ℂ) + Complex.I) := by
                  rw [Complex.I_sq]; ring
              _ = (ε : ℂ) * (η : ℂ) * -(δ : ℂ) * ((2 : ℂ) ^ m * 2) *
                    (1 + -(δ : ℂ) * Complex.I) := by
                  rcases hδ with rfl | rfl <;> simp; ring
    obtain ⟨ε, δ, hε, hδ, hP_eq⟩ := hP_form
    have h2m : (2 : ℂ) ^ m = (((2 : ℝ) ^ m : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, Complex.ofReal_ofNat]
    have h2m_re : ((2 : ℂ) ^ m).re = (2 : ℝ) ^ m := by rw [h2m, Complex.ofReal_re]
    have h2m_im : ((2 : ℂ) ^ m).im = 0 := by rw [h2m, Complex.ofReal_im]
    have hre_val : P.re = (ε : ℝ) * (2 : ℝ) ^ m := by
      rw [hP_eq]
      rcases hε with rfl | rfl
      · rcases hδ with rfl | rfl <;> simp [h2m_re, h2m_im]
      · rcases hδ with rfl | rfl <;> simp [h2m_re, h2m_im]
    rw [hre_val, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)]
    rcases hε with rfl | rfl <;> simp

private lemma one_add_I_pow_four_mul (m : ℕ) :
    ((1 + Complex.I) ^ (4 * m) = (-4 : ℂ) ^ m) ∧
    ((1 + Complex.I) ^ (4 * m + 1) = (-4 : ℂ) ^ m * (1 + Complex.I)) ∧
    ((1 + Complex.I) ^ (4 * m + 2) = (-4 : ℂ) ^ m * (2 * Complex.I)) ∧
    ((1 + Complex.I) ^ (4 * m + 3) = (-4 : ℂ) ^ m * (-2 + 2 * Complex.I)) := by
  have h2 : (1 + Complex.I) ^ 2 = 2 * Complex.I := by ring_nf; rw [Complex.I_sq]; ring
  have h3 : (1 + Complex.I) ^ 3 = -2 + 2 * Complex.I := by
    calc (1 + Complex.I) ^ 3 = (1 + Complex.I) ^ 2 * (1 + Complex.I) := by ring
      _ = (2 * Complex.I) * (1 + Complex.I) := by rw [h2]
      _ = 2 * Complex.I + 2 * Complex.I ^ 2 := by ring
      _ = -2 + 2 * Complex.I := by rw [Complex.I_sq]; ring
  have h4 : (1 + Complex.I) ^ 4 = -4 := by
    calc (1 + Complex.I) ^ 4 = ((1 + Complex.I) ^ 2) ^ 2 := by ring
      _ = (2 * Complex.I) ^ 2 := by rw [h2]
      _ = 4 * Complex.I ^ 2 := by ring
      _ = -4 := by rw [Complex.I_sq]; ring
  have h4m : (1 + Complex.I) ^ (4 * m) = (-4 : ℂ) ^ m := by rw [pow_mul, h4]
  refine ⟨h4m, ?_, ?_, ?_⟩
  · rw [pow_add, pow_one, h4m]
  · rw [pow_add, h4m, h2]
  · rw [pow_add, h4m, h3]

/-- Classical maximum winning probability in the $K$-party parity game ($K \ge 1$):
$p_w^{\mathrm{C}}(G_{K\text{-PP}}) = \frac{3}{4} + 2^{-(\lceil K/2 \rceil + 1)}$. -/
theorem maxGameWinProb_classical_parityGame {K : ℕ} (hK : 1 ≤ K) :
    maxGameWinProb .classical (parityGame K) = 3 / 4 + (1 / 2 : ℝ) ^ ((K + 1) / 2 + 1) := by
  have hcardQ : (Fintype.card (Fin K → Fin 2) : ℝ) = (2 : ℝ) ^ K := by
    simp [Fintype.card_pi]
  have hodd_count :
      (Finset.univ.filter fun q : Fin K → Fin 2 ↦ (∑ i : Fin K, (q i).val) % 2 = 1).card =
        2 ^ (K - 1) := by
    let i₀ : Fin K := ⟨0, hK⟩
    let flip : (Fin K → Fin 2) ≃ (Fin K → Fin 2) :=
      { toFun := fun q ↦ Function.update q i₀ (q i₀ + 1)
        invFun := fun q ↦ Function.update q i₀ (q i₀ + 1)
        left_inv := fun q ↦ by
          ext i; by_cases hi : i = i₀
          · subst hi; rcases Fin.exists_fin_two.mp ⟨q i₀, rfl⟩ with h | h <;> simp [h]
          · simp [hi]
        right_inv := fun q ↦ by
          ext i; by_cases hi : i = i₀
          · subst hi; rcases Fin.exists_fin_two.mp ⟨q i₀, rfl⟩ with h | h <;> simp [h]
          · simp [hi] }
    have hflip_parity : ∀ q : Fin K → Fin 2,
        ((∑ i : Fin K, (flip q i).val) % 2 = 1) ↔ ¬((∑ i : Fin K, (q i).val) % 2 = 1) :=
      fun q ↦ by
        have hsum : (∑ i : Fin K, (flip q i).val) + (q i₀).val =
            (∑ i : Fin K, (q i).val) + (q i₀ + 1).val := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ (fun i ↦ (q i).val) (Finset.mem_univ i₀)]
          have herase : (∑ i ∈ Finset.univ.erase i₀, (flip q i).val) =
              ∑ i ∈ Finset.univ.erase i₀, (q i).val :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [flip, Function.update_of_ne (Finset.mem_erase.mp hi).1]
          rw [herase]; dsimp [flip]; simp; omega
        rcases Fin.exists_fin_two.mp ⟨q i₀, rfl⟩ with h0 | h0 <;> simp [h0] at hsum <;> omega
    have hcompl_card :
        (Finset.univ.filter fun q : Fin K → Fin 2 ↦ ¬((∑ i : Fin K, (q i).val) % 2 = 1)).card =
          (Finset.univ.filter fun q : Fin K → Fin 2 ↦ (∑ i : Fin K, (q i).val) % 2 = 1).card := by
      refine Finset.card_bij (fun q _ ↦ flip q) ?_ ?_ ?_
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact (hflip_parity q).mpr hq
      · intro q₁ _ q₂ _ h; exact flip.injective h
      · intro q hq; refine ⟨flip q, ?_, flip.apply_symm_apply q⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact (hflip_parity q).not.mpr (not_not.mpr hq)
    have htot := Finset.card_filter_add_card_filter_not
      (p := fun q : Fin K → Fin 2 ↦ (∑ i : Fin K, (q i).val) % 2 = 1) (s := Finset.univ)
    simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const] at htot
    rw [hcompl_card, ← two_mul] at htot
    have hpow : 2 ^ K = 2 * 2 ^ (K - 1) := by
      conv_lhs => rw [show K = K - 1 + 1 by omega, pow_succ, mul_comm]
    omega
  have heven_count :
      (Finset.univ.filter fun q : Fin K → Fin 2 ↦ (∑ i : Fin K, (q i).val) % 2 = 0).card =
        2 ^ (K - 1) := by
    have htot := Finset.card_filter_add_card_filter_not
      (p := fun q : Fin K → Fin 2 ↦ (∑ i : Fin K, (q i).val) % 2 = 1) (s := Finset.univ)
    have hnot : (Finset.univ.filter fun q : Fin K → Fin 2 ↦ ¬((∑ i : Fin K, (q i).val) % 2 = 1)) =
        (Finset.univ.filter fun q : Fin K → Fin 2 ↦ (∑ i : Fin K, (q i).val) % 2 = 0) := by
      ext q; simp
    simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const] at htot
    rw [hnot, hodd_count] at htot
    have hpow : 2 ^ K = 2 * 2 ^ (K - 1) := by
      conv_lhs => rw [show K = K - 1 + 1 by omega, pow_succ, mul_comm]
    omega
  have hdet_eval : ∀ f : Fin K → Fin 2 → Fin 2,
      gameWinProb (parityGame K) (deterministicStrategy f) =
        3 / 4 + (((-1 : ℝ) ^ (∑ i : Fin K, (f i 0).val) *
          (∏ i : Fin K,
            (1 + ((-1 : ℤ) ^ (if f i 0 = f i 1 then (0 : ℕ) else 1) : ℂ) * Complex.I)).re) /
          (2 : ℝ) ^ (K + 1)) := fun f ↦ by
    let c : ℕ := ∑ i : Fin K, (f i 0).val
    let d : Fin K → ℕ := fun i ↦ if f i 0 = f i 1 then 0 else 1
    let s : Fin K → ℤ := fun i ↦ (-1 : ℤ) ^ d i
    have haff : ∀ q : Fin K → Fin 2,
        (∑ i : Fin K, (f i (q i)).val) % 2 = (c + ∑ i : Fin K, d i * (q i).val) % 2 := fun q ↦ by
      have hterm : ∀ i : Fin K, (f i (q i)).val % 2 = ((f i 0).val + d i * (q i).val) % 2 :=
        fun i ↦ by
          dsimp [d]
          rcases Fin.exists_fin_two.mp ⟨q i, rfl⟩ with hq | hq <;>
            rcases Fin.exists_fin_two.mp ⟨f i 0, rfl⟩ with hf0 | hf0 <;>
            rcases Fin.exists_fin_two.mp ⟨f i 1, rfl⟩ with hf1 | hf1 <;>
            simp [hq, hf0, hf1]
      have hsum_mod : ∀ (S : Finset (Fin K)) (g₁ g₂ : Fin K → ℕ),
          (∀ i ∈ S, g₁ i % 2 = g₂ i % 2) →
          (∑ i ∈ S, g₁ i) % 2 = (∑ i ∈ S, g₂ i) % 2 := fun S g₁ g₂ hg ↦ by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have := hg a (Finset.mem_insert_self a S)
          have hrest := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
          omega
      rw [hsum_mod Finset.univ _ _ fun i _ ↦ hterm i]
      simp only [c, Finset.sum_add_distrib]
    have hchar : ∀ q : Fin K → Fin 2,
        ((if (q, fun i ↦ f i (q i)) ∈ (parityGame K).winningSet then (1 : ℝ) else 0) : ℝ) =
        (if (∑ i : Fin K, (q i).val) % 2 = 1 then (1 : ℝ)
         else (1 + (-1 : ℝ) ^ c *
           (((∏ i : Fin K, (-1 : ℂ) ^ (d i * (q i).val)) *
             Complex.I ^ (∑ i : Fin K, (q i).val)).re)) / 2) := fun q ↦ by
      simp only [mem_winningSet_parityGame_iff]
      set sq := ∑ i : Fin K, (q i).val
      by_cases hodd : sq % 2 = 1
      · simp [hodd]
      · have heven : sq % 2 = 0 := by omega
        obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero heven
        have hm_div : sq / 2 = m := by omega
        simp only [heven, true_and, hm_div, haff q]
        have hI : Complex.I ^ sq = (-1 : ℂ) ^ m := by rw [hm, pow_mul, Complex.I_sq]
        have hprod_d : (∏ i : Fin K, (-1 : ℂ) ^ (d i * (q i).val)) =
            (-1 : ℂ) ^ (∑ i : Fin K, d i * (q i).val) := by rw [Finset.prod_pow_eq_pow_sum]
        rw [hI, hprod_d, ← pow_add]
        have hre : (((-1 : ℂ) ^ ((∑ i : Fin K, d i * (q i).val) + m)).re) =
            (-1 : ℝ) ^ ((∑ i : Fin K, d i * (q i).val) + m) := by norm_cast
        rw [hre, ← pow_add]
        set N := c + ((∑ i : Fin K, d i * (q i).val) + m)
        have hmod_iff : (c + ∑ i : Fin K, d i * (q i).val) % 2 = m % 2 ↔ N % 2 = 0 := by
          dsimp [N]; omega
        by_cases hwin : (c + ∑ i : Fin K, d i * (q i).val) % 2 = m % 2
        · have hNeven : N % 2 = 0 := hmod_iff.mp hwin
          obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hNeven
          simp [hwin, ht, pow_mul]
        · have hNodd : N % 2 = 1 := by
            have hne0 : ¬ N % 2 = 0 := fun h ↦ hwin (hmod_iff.mpr h)
            omega
          obtain ⟨t, ht⟩ : ∃ t, N = 2 * t + 1 := ⟨N / 2, by omega⟩
          simp [hwin, ht, pow_add, pow_mul]
    have hprod_id :
        (∑ q : Fin K → Fin 2,
          if (∑ i : Fin K, (q i).val) % 2 = 0 then
            ((∏ i : Fin K, (-1 : ℂ) ^ (d i * (q i).val)) *
              Complex.I ^ (∑ i : Fin K, (q i).val)).re
          else 0) =
        (∏ i : Fin K, (1 + (s i : ℂ) * Complex.I)).re := by
      have hterm_complex : ∀ q : Fin K → Fin 2,
          (if (∑ i : Fin K, (q i).val) % 2 = 0 then
            ((∏ i : Fin K, (-1 : ℂ) ^ (d i * (q i).val)) *
              Complex.I ^ (∑ i : Fin K, (q i).val)).re
          else 0) =
          (((1 + (-1 : ℂ) ^ (∑ i : Fin K, (q i).val)) / 2) *
            ((∏ i : Fin K, (-1 : ℂ) ^ (d i * (q i).val)) *
              Complex.I ^ (∑ i : Fin K, (q i).val))).re := fun q ↦ by
        set sq := ∑ i : Fin K, (q i).val
        by_cases hev : sq % 2 = 0
        · obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hev
          simp [hm, pow_mul]
        · obtain ⟨m, hm⟩ : ∃ m, sq = 2 * m + 1 := ⟨sq / 2, by omega⟩
          simp [hm, pow_add, pow_mul]
      simp_rw [hterm_complex, ← Complex.re_sum]
      have hsplit_sum :
          (∑ q : Fin K → Fin 2,
            ((1 + (-1 : ℂ) ^ (∑ i : Fin K, (q i).val)) / 2) *
              ((∏ i : Fin K, (-1 : ℂ) ^ (d i * (q i).val)) *
                Complex.I ^ (∑ i : Fin K, (q i).val))) =
          (1 / 2 : ℂ) * (∑ q : Fin K → Fin 2,
            ∏ i : Fin K, ((-1 : ℂ) ^ (d i * (q i).val) * Complex.I ^ (q i).val)) +
          (1 / 2 : ℂ) * (∑ q : Fin K → Fin 2,
            ∏ i : Fin K, ((-1 : ℂ) ^ (q i).val * (-1 : ℂ) ^ (d i * (q i).val) *
              Complex.I ^ (q i).val)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
      rw [hsplit_sum,
        ← Fintype.prod_sum (R := ℂ)
          (f := fun i (x : Fin 2) ↦ (-1 : ℂ) ^ (d i * x.val) * Complex.I ^ x.val),
        ← Fintype.prod_sum (R := ℂ)
          (f := fun i (x : Fin 2) ↦ (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ (d i * x.val) *
            Complex.I ^ x.val)]
      have hf1 : (∏ i : Fin K, ∑ x : Fin 2,
          (-1 : ℂ) ^ (d i * x.val) * Complex.I ^ x.val) =
          ∏ i : Fin K, (1 + (s i : ℂ) * Complex.I) :=
        Finset.prod_congr rfl fun i _ ↦ by
          dsimp [s]; rw [Fin.sum_univ_two]; simp
      have hf2 : (∏ i : Fin K, ∑ x : Fin 2,
          (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ (d i * x.val) * Complex.I ^ x.val) =
          star (∏ i : Fin K, (1 + (s i : ℂ) * Complex.I)) := by
        change _ = starRingEnd ℂ (∏ i : Fin K, (1 + (s i : ℂ) * Complex.I))
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp [s]; rw [Fin.sum_univ_two]; simp
      rw [hf1, hf2, ← mul_add]
      set Z := ∏ i : Fin K, (1 + (s i : ℂ) * Complex.I)
      have hZ : Z + star Z = ((2 * Z.re : ℝ) : ℂ) := by
        change Z + starRingEnd ℂ Z = _
        rw [Complex.add_conj]
      rw [hZ]; push_cast; simp
    rw [gameWinProb_deterministicStrategy, hcardQ]
    simp_rw [hchar]
    rw [Finset.sum_ite, Finset.sum_const, hodd_count, nsmul_eq_mul, mul_one]
    have hfilt_eq :
        (Finset.univ.filter fun q : Fin K → Fin 2 ↦ ¬(∑ i : Fin K, (q i).val) % 2 = 1) =
        (Finset.univ.filter fun q : Fin K → Fin 2 ↦ (∑ i : Fin K, (q i).val) % 2 = 0) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt_eq]
    have heven_sum :
        (∑ q ∈ Finset.univ.filter (fun q : Fin K → Fin 2 ↦ (∑ i : Fin K, (q i).val) % 2 = 0),
          (1 + (-1 : ℝ) ^ c *
            (((∏ i : Fin K, (-1 : ℂ) ^ (d i * (q i).val)) *
              Complex.I ^ (∑ i : Fin K, (q i).val)).re)) / 2) =
        ((2 : ℝ) ^ (K - 1) + (-1 : ℝ) ^ c *
          (∏ i : Fin K, (1 + (s i : ℂ) * Complex.I)).re) / 2 := by
      simp_rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, heven_count,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      congr 1; congr 1
      · norm_cast
      · congr 1; rw [Finset.sum_filter, hprod_id]
    rw [heven_sum]
    have hpowK : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
      conv_lhs => rw [show K = K - 1 + 1 by omega, pow_succ, mul_comm]
    have hpowK1 : (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K := by rw [pow_succ, mul_comm]
    rw [hpowK1, hpowK]
    have hodd_real : ((2 ^ (K - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (K - 1) := by norm_cast
    rw [hodd_real]
    dsimp [s, d, c]
    set R := (∏ i : Fin K, (1 + ((-1 : ℤ) ^ (if f i 0 = f i 1 then (0 : ℕ) else 1) : ℂ) *
      Complex.I)).re
    field_simp
    ring_nf
    simp [R]
  have hexp_eq : (2 : ℝ) ^ (K - (K + 1) / 2) / (2 : ℝ) ^ (K + 1) =
      (1 / 2 : ℝ) ^ ((K + 1) / 2 + 1) := by
    have hle : (K + 1) / 2 ≤ K := by omega
    have hadd : (K - (K + 1) / 2) + ((K + 1) / 2 + 1) = K + 1 := by omega
    rw [one_div, inv_pow, div_eq_iff (by positivity), mul_comm,
      ← div_eq_iff (by positivity), div_eq_mul_inv, inv_inv, ← pow_add, hadd]
  refine le_antisymm (maxGameWinProb_classical_le_iff.mpr fun f ↦ ?_) ?_
  · let s : Fin K → ℤ := fun i ↦ (-1 : ℤ) ^ (if f i 0 = f i 1 then (0 : ℕ) else 1)
    have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i ↦ by dsimp [s]; split_ifs <;> simp
    have hs_eq : ∀ i, (((-1 : ℤ) : ℂ) ^ (if f i 0 = f i 1 then (0 : ℕ) else 1)) = (s i : ℂ) :=
      fun i ↦ by dsimp [s]; push_cast; rfl
    rw [hdet_eval f, add_le_add_iff_left, ← hexp_eq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp_rw [hs_eq]
    calc (-1 : ℝ) ^ (∑ i : Fin K, (f i 0).val) *
            (∏ i : Fin K, (1 + (s i : ℂ) * Complex.I)).re
        ≤ |(-1 : ℝ) ^ (∑ i : Fin K, (f i 0).val) *
            (∏ i : Fin K, (1 + (s i : ℂ) * Complex.I)).re| := le_abs_self _
      _ = |(∏ i : Fin K, (1 + (s i : ℂ) * Complex.I)).re| := by simp [abs_mul]
      _ ≤ (2 : ℝ) ^ (K - (K + 1) / 2) := abs_re_prod_one_add_sign_I s hs
  · have hex_att : ∃ f : Fin K → Fin 2 → Fin 2,
        gameWinProb (parityGame K) (deterministicStrategy f) =
          3 / 4 + (1 / 2 : ℝ) ^ ((K + 1) / 2 + 1) := by
      let i₀ : Fin K := ⟨0, hK⟩
      have hmod : K % 4 = 0 ∨ K % 4 = 1 ∨ K % 4 = 2 ∨ K % 4 = 3 := by omega
      obtain ⟨h0, h1, h2, h3⟩ := one_add_I_pow_four_mul (K / 4)
      have hre_neg4 : ∀ m : ℕ, (((-4 : ℂ) ^ m).re) = (-4 : ℝ) ^ m := fun _ ↦ by norm_cast
      have hcast_neg4 : ∀ m : ℕ, (-4 : ℂ) ^ m = (((-4 : ℝ) ^ m : ℝ) : ℂ) := fun _ ↦ by norm_cast
      have htest_pair : ∀ (g : Fin K → Fin 2 → Fin 2),
          (∀ i, g i 0 = 0) →
          |(∏ i : Fin K,
            (1 + ((-1 : ℤ) ^ (if g i 0 = g i 1 then (0 : ℕ) else 1) : ℂ) * Complex.I)).re| =
            (2 : ℝ) ^ (K - (K + 1) / 2) →
          ∃ f : Fin K → Fin 2 → Fin 2,
            gameWinProb (parityGame K) (deterministicStrategy f) =
              3 / 4 + (1 / 2 : ℝ) ^ ((K + 1) / 2 + 1) := fun g hg0 habs ↦ by
        set R := (∏ i : Fin K,
          (1 + ((-1 : ℤ) ^ (if g i 0 = g i 1 then (0 : ℕ) else 1) : ℂ) * Complex.I)).re
        rcases le_or_gt 0 R with hR0 | hR0
        · refine ⟨g, ?_⟩
          rw [hdet_eval g]
          have hc0 : (∑ i : Fin K, (g i 0).val) = 0 := by simp [hg0]
          rw [hc0, pow_zero, one_mul]
          rw [abs_of_nonneg hR0] at habs
          dsimp [R] at habs
          rw [habs, hexp_eq]
        · let g' : Fin K → Fin 2 → Fin 2 := fun i q_i ↦ if i = i₀ then g i q_i + 1 else g i q_i
          refine ⟨g', ?_⟩
          have hd_same : ∀ i, (if g' i 0 = g' i 1 then (0 : ℕ) else 1) =
              (if g i 0 = g i 1 then (0 : ℕ) else 1) := fun i ↦ by
            by_cases hi : i = i₀
            · simp only [g', hi, ↓reduceIte]
              rcases Fin.exists_fin_two.mp ⟨g i₀ 0, rfl⟩ with h0' | h0' <;>
                rcases Fin.exists_fin_two.mp ⟨g i₀ 1, rfl⟩ with h1' | h1' <;>
                rw [h0', h1'] <;> decide
            · simp [g', hi]
          have hc1 : (∑ i : Fin K, (g' i 0).val) = 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            have herase : (∑ i ∈ Finset.univ.erase i₀, (g' i 0).val) = 0 :=
              Finset.sum_eq_zero fun i hi ↦ by
                simp [g', (Finset.mem_erase.mp hi).1, hg0]
            rw [herase, add_zero]; simp [g', hg0]
          rw [hdet_eval g']
          simp_rw [hd_same]
          rw [hc1, pow_one, neg_one_mul]
          have hnegR : -R = (2 : ℝ) ^ (K - (K + 1) / 2) := by
            rw [← abs_of_neg hR0]; exact habs
          dsimp [R] at hnegR
          rw [hnegR, hexp_eq]
      rcases hmod with hm | hm | hm | hm
      · refine htest_pair (fun _ _ ↦ 0) (fun _ ↦ rfl) ?_
        have hn : K = 4 * (K / 4) := by omega
        have hexp : K - (K + 1) / 2 = 2 * (K / 4) := by omega
        simp only [↓reduceIte, pow_zero, one_mul, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        conv_lhs => rw [hn, h0]
        rw [hexp, hre_neg4, abs_pow, show |(-4 : ℝ)| = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      · refine htest_pair (fun _ _ ↦ 0) (fun _ ↦ rfl) ?_
        have hn : K = 4 * (K / 4) + 1 := by omega
        have hexp : K - (K + 1) / 2 = 2 * (K / 4) := by omega
        simp only [↓reduceIte, pow_zero, one_mul, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        conv_lhs => rw [hn, h1, hcast_neg4]
        have hre1 : ((((-4 : ℝ) ^ (K / 4) : ℝ) : ℂ) * (1 + Complex.I)).re = (-4 : ℝ) ^ (K / 4) := by
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.one_re, Complex.I_re]; ring
        rw [hre1, hexp, abs_pow, show |(-4 : ℝ)| = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      · refine htest_pair (fun i q_i ↦ if i = i₀ then q_i else 0)
          (fun i ↦ by split_ifs <;> rfl) ?_
        have hn : K = 4 * (K / 4) + 2 := by omega
        have hexp : K - (K + 1) / 2 = 2 * (K / 4) + 1 := by omega
        have hprod_split : (∏ i : Fin K,
            (1 + ((-1 : ℤ) ^ (if (if i = i₀ then (0 : Fin 2) else 0) =
              (if i = i₀ then (1 : Fin 2) else 0) then (0 : ℕ) else 1) : ℂ) * Complex.I)) =
            (1 - Complex.I) * (1 + Complex.I) ^ (K - 1) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
          congr 1
          · simp; ring
          · have herase : (∏ i ∈ Finset.univ.erase i₀,
                (1 + ((-1 : ℤ) ^ (if (if i = i₀ then (0 : Fin 2) else 0) =
                  (if i = i₀ then (1 : Fin 2) else 0) then (0 : ℕ) else 1) : ℂ) * Complex.I)) =
                ∏ _i ∈ Finset.univ.erase i₀, (1 + Complex.I) :=
              Finset.prod_congr rfl fun i hi ↦ by
                simp [(Finset.mem_erase.mp hi).1]
            rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_univ, Fintype.card_fin]
        have hk1 : K - 1 = 4 * (K / 4) + 1 := by omega
        rw [hprod_split, hk1, h1]
        have hval : (1 - Complex.I) * ((-4 : ℂ) ^ (K / 4) * (1 + Complex.I)) =
            ((-4 : ℝ) ^ (K / 4) * 2 : ℝ) := by
          rw [hcast_neg4]
          calc (1 - Complex.I) * (((-4 : ℝ) ^ (K / 4) : ℝ) * (1 + Complex.I))
              = (((-4 : ℝ) ^ (K / 4) : ℝ) : ℂ) * (1 - Complex.I ^ 2) := by ring
            _ = (((-4 : ℝ) ^ (K / 4) : ℝ) : ℂ) * 2 := by rw [Complex.I_sq]; ring
            _ = _ := by push_cast; ring
        rw [hval, Complex.ofReal_re, abs_mul, abs_pow,
          show |(-4 : ℝ)| = (2 : ℝ) ^ 2 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          ← pow_mul, ← pow_succ, hexp]
      · refine htest_pair (fun _ _ ↦ 0) (fun _ ↦ rfl) ?_
        have hn : K = 4 * (K / 4) + 3 := by omega
        have hexp : K - (K + 1) / 2 = 2 * (K / 4) + 1 := by omega
        simp only [↓reduceIte, pow_zero, one_mul, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        conv_lhs => rw [hn, h3, hcast_neg4]
        have hre3 : ((((-4 : ℝ) ^ (K / 4) : ℝ) : ℂ) * (-2 + 2 * Complex.I)).re =
            (-4 : ℝ) ^ (K / 4) * (-2) := by
          have hneg2 : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
          have hpos2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
          rw [hneg2, hpos2]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
        rw [hre3, hexp, abs_mul, abs_pow, show |(-4 : ℝ)| = (2 : ℝ) ^ 2 by norm_num,
          show |(-2 : ℝ)| = 2 by norm_num, ← pow_mul, ← pow_succ]
    obtain ⟨f, hf⟩ := hex_att
    rw [← hf]
    exact le_maxGameWinProb (isClassicalCooperation_of_deterministic f)

/-- For every $K \ge 3$, the $K$-party parity game `parityGame K` is a `.quantum`-pseudo-telepathy
game. -/
theorem isPseudoTelepathyGame_quantum_parityGame {K : ℕ} (hK : 3 ≤ K) :
    IsPseudoTelepathyGame .quantum (parityGame K) := by
  have hK1 : 1 ≤ K := by omega
  rw [isPseudoTelepathyGame_iff, maxGameWinProb_classical_parityGame hK1]
  refine ⟨⟨parityQuantumStrategy K hK1, isWinningStrategy_quantum_parityGame hK1⟩, ?_⟩
  have hexp : 3 ≤ (K + 1) / 2 + 1 := by omega
  have hpow : (1 / 2 : ℝ) ^ ((K + 1) / 2 + 1) ≤ (1 / 2 : ℝ) ^ 3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
  linarith

end ParityGame

end Papers.arxiv_2509_08219

end
