module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Bohac, "Bias-Class Discrimination
   of Universal QRAM Boolean Memories", arXiv:2512.17503, https://arxiv.org/abs/2512.17503.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2512_17503.Model
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Bias Classes and Induced Single-Copy Ensemble States

Formalization of Section 3 of *Bias-Class Discrimination of Universal QRAM Boolean Memories*
(`arXiv:2512.17503` by Leonardo Bohac).

## Main definitions

* `Papers.arxiv_2512_17503.bias` and `Papers.arxiv_2512_17503.phaseBias`: Boolean function
  bias `p(f) = |f⁻¹(1)| / N` and phase-bias `μ(f) = (1 / N) ∑_a (-1)^{f(a)} = 1 - 2 p(f)`
  (Definition in Section 3.1).
* `Papers.arxiv_2512_17503.exactWeightClass`: exact-weight bias class `ℱ(m)` of Hamming weight
  `m` (Definition in Section 3.1).
* `Papers.arxiv_2512_17503.plusProj` and `Papers.arxiv_2512_17503.perpProj`: orthogonal
  projectors `|+⟩⟨+|` and `Π_⊥ = I - |+⟩⟨+|`.
* `Papers.arxiv_2512_17503.ensembleState`: uniform single-copy ensemble state
  `ρ_p = E_{f ∼ ℱ(m)}[|ψ_f⟩⟨ψ_f|]` (Section 3.2).
* `Papers.arxiv_2512_17503.lambdaPlus`, `Papers.arxiv_2512_17503.lambdaPerp`,
  `Papers.arxiv_2512_17503.kerPlus`: eigenvalues `λ_+ = μ²`, `λ_⊥ = (1 - μ²) / (N - 1)` and the
  orthogonal complement subspace `ker(⟨+|)`.

## Main results

* `Papers.arxiv_2512_17503.card_exactWeightClass`: `|ℱ(m)| = Nat.choose N m`.
* `Papers.arxiv_2512_17503.ensembleState_compl_weight`: complement symmetry
  `ρ_{1-p} = ρ_p` (Remark in Section 3.1).
* `Papers.arxiv_2512_17503.ensembleState_perm_invariant` and
  `Papers.arxiv_2512_17503.exists_eq_smul_one_add_smul_plusProj_of_perm_invariant`:
  permutation invariance and Schur-lemma characterization of `S_N`-commuting operators on `ℂ^N`.
* `Papers.arxiv_2512_17503.ensembleState_eq_two_eigenspace`: closed form
  `ρ_p = μ² |+⟩⟨+| + ((1 - μ²) / (N - 1)) Π_⊥` (Theorem `thm:ensemble-state`, Eq. `eq:rho-p`).
* `Papers.arxiv_2512_17503.ensembleState_mulVec_plusState`,
  `Papers.arxiv_2512_17503.ensembleState_mulVec_of_mem_kerPlus`,
  `Papers.arxiv_2512_17503.ensembleState_charpoly`, and
  `Papers.arxiv_2512_17503.ensembleState_commute`: two-eigenspace spectral structure and
  pairwise commutativity of `ρ_p` (Corollary `cor:eigenstructure`).
-/

public section

namespace Papers.arxiv_2512_17503

open Matrix Cslib.Quantum Polynomial
open scoped ComplexOrder

section BiasAndWeightClass

variable {α : Type*}

/-- Bias `p(f) = |f⁻¹(1)| / N` of a Boolean function `f : α → Bool`
(Definition in Section 3.1). -/
noncomputable def bias [Fintype α] (f : α → Bool) : ℝ :=
  ((Finset.univ.filter fun a : α ↦ f a = true).card : ℝ) / (Fintype.card α : ℝ)

/-- Phase-bias `μ(f) = (1 / N) ∑_a (-1)^{f(a)}` of a Boolean function `f : α → Bool`
(Definition in Section 3.1). -/
noncomputable def phaseBias [Fintype α] (f : α → Bool) : ℝ :=
  (∑ a : α, if f a then (-1 : ℝ) else 1) / (Fintype.card α : ℝ)

/-- `μ(f) = 1 - 2 p(f)` for every Boolean function `f : α → Bool` on a nonempty domain. -/
theorem phaseBias_eq_one_sub_two_mul_bias [Fintype α] [Nonempty α] (f : α → Bool) :
    phaseBias f = 1 - 2 * bias f := by
  have hN : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold phaseBias bias
  have hsum :
      (∑ a : α, if f a then (-1 : ℝ) else 1) =
        (Fintype.card α : ℝ) - 2 * ((Finset.univ.filter fun a : α ↦ f a = true).card : ℝ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α)
      (fun a : α ↦ f a = true) (fun a : α ↦ if f a then (-1 : ℝ) else 1)
    have h1 : (∑ a ∈ Finset.univ.filter (fun a : α ↦ f a = true),
        if f a then (-1 : ℝ) else 1) =
        -((Finset.univ.filter fun a : α ↦ f a = true).card : ℝ) := by
      calc
        _ = ∑ _a ∈ Finset.univ.filter (fun a : α ↦ f a = true), (-1 : ℝ) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          simp [(Finset.mem_filter.mp ha).2]
        _ = -((Finset.univ.filter fun a : α ↦ f a = true).card : ℝ) := by
          simp
    have h2 : (∑ a ∈ Finset.univ.filter (fun a : α ↦ ¬f a = true),
        if f a then (-1 : ℝ) else 1) =
        ((Finset.univ.filter fun a : α ↦ ¬f a = true).card : ℝ) := by
      calc
        _ = ∑ _a ∈ Finset.univ.filter (fun a : α ↦ ¬f a = true), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          simp [(Finset.mem_filter.mp ha).2]
        _ = ((Finset.univ.filter fun a : α ↦ ¬f a = true).card : ℝ) := by
          simp
    have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (fun a : α ↦ f a = true)
    have hcardR :
        ((Finset.univ.filter fun a : α ↦ f a = true).card : ℝ) +
          ((Finset.univ.filter fun a : α ↦ ¬f a = true).card : ℝ) = (Fintype.card α : ℝ) := by
      exact_mod_cast hcard
    linarith
  rw [hsum]
  field_simp [hN]

theorem bias_nonneg [Fintype α] (f : α → Bool) : 0 ≤ bias f := by
  unfold bias
  positivity

theorem bias_le_one [Fintype α] (f : α → Bool) : bias f ≤ 1 := by
  unfold bias
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact_mod_cast Finset.card_le_univ _

theorem phaseBias_mem_Icc [Fintype α] [Nonempty α] (f : α → Bool) :
    phaseBias f ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [phaseBias_eq_one_sub_two_mul_bias]
  constructor <;> linarith [bias_nonneg f, bias_le_one f]

theorem phaseBias_sq_mem_Icc [Fintype α] [Nonempty α] (f : α → Bool) :
    (phaseBias f) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h := phaseBias_mem_Icc f
  refine ⟨sq_nonneg _, ?_⟩
  nlinarith [h.1, h.2]

/-- Overlap `⟨+ | ψ_f⟩ = μ(f)` (Section 3.2 and Theorem `thm:multi-query`(a)). -/
theorem inner_plusState_addressState [Fintype α] (f : α → Bool) :
    inner ℂ (plusState α) (addressState f) = (phaseBias f : ℂ) := by
  rw [PiLp.inner_apply]
  unfold phaseBias
  rw [Complex.ofReal_div, Complex.ofReal_sum, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [plusState_apply, addressState_apply, RCLike.inner_apply,
    Complex.conj_inv, Complex.conj_ofReal]
  have hsq : (((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹) = ((Fintype.card α : ℝ) : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hsign : boolSign (f a) = ((if f a then (-1 : ℝ) else 1 : ℝ) : ℂ) := by
    cases f a
    · simp [boolSign_false]
    · simp [boolSign_true]
  rw [← hsign]
  calc
    (((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹ * boolSign (f a)) *
        ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹
      = (((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹) *
          boolSign (f a) := by ring
    _ = ((Fintype.card α : ℝ) : ℂ)⁻¹ * boolSign (f a) := by rw [hsq]

/-- Complementing `f` sends `μ(f)` to `-μ(f)`. -/
theorem phaseBias_compl [Fintype α] (f : α → Bool) :
    phaseBias (fun a ↦ !f a) = -phaseBias f := by
  unfold phaseBias
  rw [← neg_div, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  cases h : f a <;> simp [h]

/-- Exact-weight bias class `ℱ(m) = { f : α → Bool | |f⁻¹(1)| = m }`
(Definition in Section 3.1). -/
def exactWeightClass (α : Type*) [Fintype α] [DecidableEq α] (m : ℕ) : Finset (α → Bool) :=
  Finset.univ.filter fun f : α → Bool ↦ (Finset.univ.filter fun a : α ↦ f a = true).card = m

theorem mem_exactWeightClass [Fintype α] [DecidableEq α] {m : ℕ} {f : α → Bool} :
    f ∈ exactWeightClass α m ↔ (Finset.univ.filter fun a : α ↦ f a = true).card = m := by
  simp [exactWeightClass]

/-- Cardinality `|ℱ(m)| = Nat.choose N m` (Definition in Section 3.1). -/
theorem card_exactWeightClass (α : Type*) [Fintype α] [DecidableEq α] (m : ℕ) :
    (exactWeightClass α m).card = (Fintype.card α).choose m := by
  have hbij : (exactWeightClass α m).card =
      ((Finset.univ : Finset α).powersetCard m).card := by
    refine Finset.card_bij (fun f _ ↦ Finset.univ.filter fun a : α ↦ f a = true) ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, mem_exactWeightClass.mp hf⟩
    · intro f₁ _ f₂ _ hEq
      funext a
      have ha : a ∈ Finset.univ.filter (fun x : α ↦ f₁ x = true) ↔
          a ∈ Finset.univ.filter (fun x : α ↦ f₂ x = true) := by
        rw [hEq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      cases h1 : f₁ a <;> cases h2 : f₂ a <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun a ↦ decide (a ∈ s), ?_, ?_⟩
      · rw [mem_exactWeightClass]
        have hflt : Finset.univ.filter (fun a : α ↦ decide (a ∈ s) = true) = s := by
          ext a
          simp
        rw [hflt]
        exact hs.2
      · ext a
        simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ]

theorem exactWeightClass_nonempty [Fintype α] [DecidableEq α] {m : ℕ} (hm : m ≤ Fintype.card α) :
    (exactWeightClass α m).Nonempty := by
  rw [← Finset.card_pos, card_exactWeightClass]
  exact Nat.choose_pos hm

/-- Class bias `p = m / N` for exact-weight class `ℱ(m)`. -/
noncomputable def classBias (N m : ℕ) : ℝ :=
  (m : ℝ) / (N : ℝ)

/-- Class phase-bias `μ = 1 - 2p = 1 - 2 m / N` for exact-weight class `ℱ(m)`. -/
noncomputable def classPhaseBias (N m : ℕ) : ℝ :=
  1 - 2 * classBias N m

/-- Eigenvalue `λ_+ = μ²` on `span{|+⟩}` (Corollary `cor:eigenstructure`). -/
noncomputable def lambdaPlus (N m : ℕ) : ℝ :=
  (classPhaseBias N m) ^ 2

/-- Eigenvalue `λ_⊥ = (1 - μ²) / (N - 1)` on `ker(⟨+|)` (Corollary `cor:eigenstructure`). -/
noncomputable def lambdaPerp (N m : ℕ) : ℝ :=
  (1 - lambdaPlus N m) / ((N : ℝ) - 1)

theorem classBias_eq (N m : ℕ) : classBias N m = (m : ℝ) / (N : ℝ) := by rfl

theorem classPhaseBias_eq (N m : ℕ) : classPhaseBias N m = 1 - 2 * classBias N m := by rfl

theorem lambdaPlus_eq_sq (N m : ℕ) : lambdaPlus N m = (classPhaseBias N m) ^ 2 := by rfl

theorem lambdaPlus_eq_formula (N m : ℕ) :
    lambdaPlus N m = (1 - 2 * ((m : ℝ) / (N : ℝ))) ^ 2 := by rfl

theorem lambdaPlus_zero (N : ℕ) : lambdaPlus N 0 = 1 := by
  unfold lambdaPlus classPhaseBias classBias
  norm_num

theorem lambdaPlus_half_of_even {N : ℕ} (hN : 2 ≤ N) (heven : Even N) :
    lambdaPlus N (N / 2) = 0 := by
  obtain ⟨k, hk⟩ := heven
  have hdiv : (N / 2 : ℕ) = k := by omega
  have hNcast : (N : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : N = 2 * k)
  have hk0 : (k : ℝ) ≠ 0 := by
    have : 0 < k := by omega
    exact_mod_cast this.ne'
  unfold lambdaPlus classPhaseBias classBias
  rw [hdiv, hNcast]
  field_simp [hk0]
  ring

theorem lambdaPerp_sub_lambdaPerp (N m₀ m₁ : ℕ) :
    lambdaPerp N m₀ - lambdaPerp N m₁ =
      -((lambdaPlus N m₀ - lambdaPlus N m₁) / ((N : ℝ) - 1)) := by
  unfold lambdaPerp
  ring

theorem bias_of_mem_exactWeightClass [Fintype α] [DecidableEq α] {m : ℕ} {f : α → Bool}
    (hf : f ∈ exactWeightClass α m) :
    bias f = classBias (Fintype.card α) m := by
  unfold bias classBias
  rw [mem_exactWeightClass.mp hf]

theorem phaseBias_of_mem_exactWeightClass [Fintype α] [DecidableEq α] [Nonempty α]
    {m : ℕ} {f : α → Bool} (hf : f ∈ exactWeightClass α m) :
    phaseBias f = classPhaseBias (Fintype.card α) m := by
  rw [phaseBias_eq_one_sub_two_mul_bias, bias_of_mem_exactWeightClass hf, classPhaseBias]

theorem classPhaseBias_compl {N m : ℕ} (hN : 0 < N) (hm : m ≤ N) :
    classPhaseBias N (N - m) = -classPhaseBias N m := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold classPhaseBias classBias
  rw [Nat.cast_sub hm]
  field_simp [hN0]
  ring

theorem lambdaPlus_compl {N m : ℕ} (hN : 0 < N) (hm : m ≤ N) :
    lambdaPlus N (N - m) = lambdaPlus N m := by
  unfold lambdaPlus
  rw [classPhaseBias_compl hN hm, neg_sq]

theorem lambdaPlus_nonneg (N m : ℕ) : 0 ≤ lambdaPlus N m :=
  sq_nonneg _

theorem lambdaPlus_le_one {N m : ℕ} (hN : 0 < N) (hm : m ≤ N) :
    lambdaPlus N m ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h0 : 0 ≤ classBias N m := by unfold classBias; positivity
  have h1 : classBias N m ≤ 1 := by
    unfold classBias
    rw [div_le_one hNpos]
    exact_mod_cast hm
  unfold lambdaPlus classPhaseBias
  nlinarith

theorem lambdaPerp_nonneg {N m : ℕ} (hN : 2 ≤ N) (hm : m ≤ N) :
    0 ≤ lambdaPerp N m := by
  have hden : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hle := lambdaPlus_le_one (by omega : 0 < N) hm
  unfold lambdaPerp
  exact div_nonneg (by linarith) hden.le

end BiasAndWeightClass

section ProjectionsAndEnsemble

variable {α : Type*}

/-- Rank-one projector `|+⟩⟨+|` on the address register. -/
noncomputable def plusProj (α : Type*) [Fintype α] : Matrix α α ℂ :=
  pureState (plusState α)

/-- Complementary projector `Π_⊥ = I - |+⟩⟨+|` onto `ker(⟨+|)`. -/
noncomputable def perpProj (α : Type*) [Fintype α] [DecidableEq α] : Matrix α α ℂ :=
  1 - plusProj α

theorem plusProj_eq_pureState [Fintype α] : plusProj α = pureState (plusState α) := by rfl

theorem perpProj_eq_one_sub_plusProj [Fintype α] [DecidableEq α] :
    perpProj α = 1 - plusProj α := by rfl

theorem plusProj_add_perpProj [Fintype α] [DecidableEq α] :
    plusProj α + perpProj α = 1 := by
  unfold perpProj
  exact add_sub_cancel _ _

theorem perpProj_add_plusProj [Fintype α] [DecidableEq α] :
    perpProj α + plusProj α = 1 := by
  unfold perpProj
  exact sub_add_cancel _ _

theorem plusProj_apply [Fintype α] (a b : α) :
    plusProj α a b = ((Fintype.card α : ℝ) : ℂ)⁻¹ := by
  simp only [plusProj, pureState_apply, plusState_apply, Complex.star_def,
    Complex.conj_inv, Complex.conj_ofReal]
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]

theorem plusProj_posSemidef [Fintype α] : (plusProj α).PosSemidef :=
  posSemidef_pureState (plusState α)

theorem plusProj_isHermitian [Fintype α] : (plusProj α).IsHermitian :=
  (plusProj_posSemidef (α := α)).isHermitian

theorem plusProj_mul_self [Fintype α] [Nonempty α] :
    plusProj α * plusProj α = plusProj α :=
  pureState_mul_self_of_norm_eq_one (plusState α) norm_plusState

theorem trace_plusProj [Fintype α] [Nonempty α] : (plusProj α).trace = 1 := by
  rw [plusProj, trace_pureState, norm_plusState, one_pow, Complex.ofReal_one]

theorem perpProj_isHermitian [Fintype α] [DecidableEq α] : (perpProj α).IsHermitian :=
  isHermitian_one.sub plusProj_isHermitian

theorem perpProj_mul_self [Fintype α] [DecidableEq α] [Nonempty α] :
    perpProj α * perpProj α = perpProj α := by
  unfold perpProj
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, plusProj_mul_self]
  abel

theorem perpProj_posSemidef [Fintype α] [DecidableEq α] :
    (perpProj α).PosSemidef := by
  by_cases hne : Nonempty α
  · have h : perpProj α = (perpProj α)ᴴ * perpProj α := by
      rw [perpProj_isHermitian.eq, perpProj_mul_self]
    rw [h]
    exact posSemidef_conjTranspose_mul_self _
  · have hempty : IsEmpty α := not_nonempty_iff.mp hne
    have h0 : perpProj α = 0 := by ext a b; exact (hempty.false a).elim
    rw [h0]
    exact Matrix.PosSemidef.zero

theorem plusProj_mul_perpProj [Fintype α] [DecidableEq α] [Nonempty α] :
    plusProj α * perpProj α = 0 := by
  unfold perpProj
  rw [mul_sub, Matrix.mul_one, plusProj_mul_self, sub_self]

theorem perpProj_mul_plusProj [Fintype α] [DecidableEq α] [Nonempty α] :
    perpProj α * plusProj α = 0 := by
  unfold perpProj
  rw [sub_mul, Matrix.one_mul, plusProj_mul_self, sub_self]

theorem trace_perpProj [Fintype α] [DecidableEq α] [Nonempty α] :
    (perpProj α).trace = (Fintype.card α : ℂ) - 1 := by
  rw [perpProj, trace_sub, trace_one, trace_plusProj]

theorem plusProj_mulVec_plusState [Fintype α] [Nonempty α] :
    plusProj α *ᵥ (plusState α).ofLp = (plusState α).ofLp := by
  funext a
  simp only [mulVec, dotProduct, plusProj_apply, plusState_apply, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  calc
    (Fintype.card α : ℂ) * (((Fintype.card α : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹)
      = ((Fintype.card α : ℂ) * ((Fintype.card α : ℝ) : ℂ)⁻¹) *
          ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹ := by ring
    _ = ((Real.sqrt (Fintype.card α) : ℝ) : ℂ)⁻¹ := by simp

theorem perpProj_mulVec_plusState [Fintype α] [DecidableEq α] [Nonempty α] :
    perpProj α *ᵥ (plusState α).ofLp = 0 := by
  rw [perpProj, sub_mulVec, one_mulVec, plusProj_mulVec_plusState, sub_self]

/-- Induced single-copy ensemble state `ρ_p = E_{f ∼ ℱ(m)}[|ψ_f⟩⟨ψ_f|]` for exact-weight class
`ℱ(m)` with uniform prior (Section 3.2). -/
noncomputable def ensembleState (α : Type*) [Fintype α] [DecidableEq α] (m : ℕ) : Matrix α α ℂ :=
  (((exactWeightClass α m).card : ℝ) : ℂ)⁻¹ •
    ∑ f ∈ exactWeightClass α m, pureState (addressState f)

/-- `ρ_p` is a valid density matrix whenever `α` is nonempty and `m ≤ |α|`. -/
theorem isDensityMatrix_ensembleState [Fintype α] [DecidableEq α] [Nonempty α] {m : ℕ}
    (hm : m ≤ Fintype.card α) :
    IsDensityMatrix (ensembleState α m) := by
  have hpos : (0 : ℝ) < ((exactWeightClass α m).card : ℝ) := by
    rw [card_exactWeightClass]
    exact Nat.cast_pos.mpr (Nat.choose_pos hm)
  refine ⟨?_, ?_⟩
  · unfold ensembleState
    have hsum : (∑ f ∈ exactWeightClass α m, pureState (addressState f)).PosSemidef := by
      induction (exactWeightClass α m) using Finset.cons_induction with
      | empty => simpa using Matrix.PosSemidef.zero
      | cons f s hfs ih =>
        rw [Finset.sum_cons]
        exact (posSemidef_pureState _).add ih
    have hsmul : (((exactWeightClass α m).card : ℝ) : ℂ)⁻¹ •
        (∑ f ∈ exactWeightClass α m, pureState (addressState f)) =
        ((exactWeightClass α m).card : ℝ)⁻¹ •
        (∑ f ∈ exactWeightClass α m, pureState (addressState f)) := by
      ext i j
      simp [Complex.real_smul]
    rw [hsmul]
    exact hsum.smul (inv_nonneg.mpr hpos.le)
  · unfold ensembleState
    rw [trace_smul, trace_sum]
    have htr : ∀ f ∈ exactWeightClass α m, (pureState (addressState f)).trace = 1 := fun f _ ↦ by
      rw [trace_pureState, norm_addressState, one_pow, Complex.ofReal_one]
    rw [Finset.sum_congr rfl htr, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    have hc : (((exactWeightClass α m).card : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    exact inv_mul_cancel₀ hc

/-- Remark (Complement symmetry forces `μ²`, Section 3.1): the induced ensemble states for
weights `m` and `N - m` are identical. -/
theorem ensembleState_compl_weight [Fintype α] [DecidableEq α] {m : ℕ} (hm : m ≤ Fintype.card α) :
    ensembleState α (Fintype.card α - m) = ensembleState α m := by
  unfold ensembleState
  have hcard : (exactWeightClass α (Fintype.card α - m)).card = (exactWeightClass α m).card := by
    rw [card_exactWeightClass, card_exactWeightClass, Nat.choose_symm hm]
  rw [hcard]
  congr 1
  refine Finset.sum_bij (fun f _ ↦ fun a ↦ !f a) ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_exactWeightClass] at hf ⊢
    have hcompl : (Finset.univ.filter fun a : α ↦ (!f a) = true) =
        (Finset.univ.filter fun a : α ↦ ¬f a = true) := by
      ext a
      cases f a <;> simp
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (fun a : α ↦ f a = true)
    rw [hcompl]
    simp only [Finset.card_univ] at hsum
    omega
  · intro f₁ _ f₂ _ hEq
    funext a
    have ha := congrFun hEq a
    cases h1 : f₁ a <;> cases h2 : f₂ a <;> simp_all
  · intro g hg
    refine ⟨fun a ↦ !g a, ?_, ?_⟩
    · rw [mem_exactWeightClass] at hg ⊢
      have hcompl : (Finset.univ.filter fun a : α ↦ (!g a) = true) =
          (Finset.univ.filter fun a : α ↦ ¬g a = true) := by
        ext a
        cases g a <;> simp
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
        (fun a : α ↦ g a = true)
      rw [hcompl]
      simp only [Finset.card_univ] at hsum
      omega
    · funext a
      simp
  · intro f _
    rw [addressState_compl, pureState_neg]

end ProjectionsAndEnsemble

section PermutationSymmetry

variable {α : Type*}

/-- Permutation representation matrix `U_π` sending `|a⟩ ↦ |π(a)⟩` (Section 3.2). -/
def permRepMatrix [DecidableEq α] (π : Equiv.Perm α) : Matrix α α ℂ :=
  π⁻¹.permMatrix ℂ

theorem permRepMatrix_conjTranspose [DecidableEq α] (π : Equiv.Perm α) :
    (permRepMatrix π)ᴴ = π.permMatrix ℂ := by
  rw [permRepMatrix, Matrix.conjTranspose_permMatrix, inv_inv]

/-- Action `U_π |a⟩ = |π(a)⟩` on computational-basis vectors. -/
theorem permRepMatrix_mulVec_ket [Fintype α] [DecidableEq α] (π : Equiv.Perm α) (a : α) :
    permRepMatrix π *ᵥ (ket a).ofLp = (ket (π a)).ofLp := by
  funext b
  rw [permRepMatrix, Matrix.permMatrix_mulVec, Function.comp_apply, ket_apply, ket_apply]
  have hiff : π.symm b = a ↔ b = π a := by
    constructor
    · intro h; rw [← h, π.apply_symm_apply]
    · intro h; rw [h, π.symm_apply_apply]
  simp only [Equiv.Perm.inv_def, hiff]

theorem permRepMatrix_conj_apply [Fintype α] [DecidableEq α] (π : Equiv.Perm α)
    (M : Matrix α α ℂ) (a b : α) :
    (permRepMatrix π * M * (permRepMatrix π)ᴴ) a b = M (π.symm a) (π.symm b) := by
  have h1 : (permRepMatrix π * M) a = M (π.symm a) := by
    funext c
    have hrow : (permRepMatrix π * M) a c = (permRepMatrix π *ᵥ fun x ↦ M x c) a := by
      simp [Matrix.mul_apply, mulVec, dotProduct]
    rw [hrow, permRepMatrix, Matrix.permMatrix_mulVec, Function.comp_apply]
    rfl
  rw [permRepMatrix_conjTranspose]
  have h2 : ((permRepMatrix π * M) * π.permMatrix ℂ) a b =
      (((permRepMatrix π * M) a) ᵥ* π.permMatrix ℂ) b := by
    simp [Matrix.mul_apply, vecMul, dotProduct]
  rw [h2, h1, Matrix.vecMul_permMatrix, Function.comp_apply]

/-- Permutation invariance `U_π ρ_p U_π† = ρ_p` of the uniform exact-weight ensemble state
(proof of Theorem `thm:ensemble-state`). -/
theorem ensembleState_perm_invariant [Fintype α] [DecidableEq α] (m : ℕ) (π : Equiv.Perm α) :
    permRepMatrix π * ensembleState α m * (permRepMatrix π)ᴴ = ensembleState α m := by
  ext a b
  rw [permRepMatrix_conj_apply]
  unfold ensembleState
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_bij (fun f _ ↦ f ∘ π.symm) ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_exactWeightClass] at hf ⊢
    have hcard : (Finset.univ.filter fun x : α ↦ f (π.symm x) = true).card =
        (Finset.univ.filter fun x : α ↦ f x = true).card := by
      refine Finset.card_bij (fun x _ ↦ π.symm x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro x₁ _ x₂ _ hEq
        exact π.symm.injective hEq
      · intro y hy
        refine ⟨π y, ?_, π.symm_apply_apply y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simpa using hy
    exact hcard.trans hf
  · intro f₁ _ f₂ _ hEq
    funext x
    have hx := congrFun hEq (π x)
    simpa [Function.comp_apply] using hx
  · intro g hg
    refine ⟨g ∘ π, ?_, ?_⟩
    · rw [mem_exactWeightClass] at hg ⊢
      have hcard : (Finset.univ.filter fun x : α ↦ g (π x) = true).card =
          (Finset.univ.filter fun x : α ↦ g x = true).card := by
        refine Finset.card_bij (fun x _ ↦ π x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx
        · intro x₁ _ x₂ _ hEq
          exact π.injective hEq
        · intro y hy
          refine ⟨π.symm y, ?_, π.apply_symm_apply y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          simpa using hy
      exact hcard.trans hg
    · funext x
      simp [Function.comp_apply]
  · intro f _
    simp [pureState_apply, addressState_apply, Function.comp_apply]

/-- Schur-lemma characterization for the permutation representation of `S_N` on `ℂ^N`:
any operator commuting with all permutation matrices `U_π` has the form `α₀ I + β₀ |+⟩⟨+|`
(Eq. `eq:rho-alpha-beta`, proof of Theorem `thm:ensemble-state`). -/
theorem exists_eq_smul_one_add_smul_plusProj_of_perm_invariant [Fintype α] [DecidableEq α]
    [Nonempty α] {M : Matrix α α ℂ}
    (hM : ∀ π : Equiv.Perm α, permRepMatrix π * M * (permRepMatrix π)ᴴ = M) :
    ∃ c₁ c₂ : ℂ, M = c₁ • (1 : Matrix α α ℂ) + c₂ • plusProj α := by
  have hentry : ∀ (π : Equiv.Perm α) (x y : α), M (π x) (π y) = M x y := by
    intro π x y
    have h := congrFun (congrFun (hM π) (π x)) (π y)
    rw [permRepMatrix_conj_apply, π.symm_apply_apply, π.symm_apply_apply] at h
    exact h.symm
  obtain ⟨a₀⟩ := ‹Nonempty α›
  by_cases htriv : ∀ x : α, x = a₀
  · refine ⟨M a₀ a₀, 0, ?_⟩
    ext x y
    rw [htriv x, htriv y]
    simp
  · push Not at htriv
    obtain ⟨b₀, hb₀⟩ := htriv
    have hdiag : ∀ x : α, M x x = M a₀ a₀ := fun x ↦ by
      have h := hentry (Equiv.swap a₀ x) a₀ a₀
      simpa using h
    have hoff : ∀ x y : α, x ≠ y → M x y = M a₀ b₀ := fun x y hxy ↦ by
      let π₁ : Equiv.Perm α := Equiv.swap a₀ x
      let b₁ : α := π₁ b₀
      have hb₁x : b₁ ≠ x := by
        intro hEq
        have : π₁ b₀ = π₁ a₀ := by simpa [b₁, π₁] using hEq
        exact hb₀ (π₁.injective this)
      let π₂ : Equiv.Perm α := Equiv.swap b₁ y
      let π : Equiv.Perm α := π₂ * π₁
      have hπa : π a₀ = x := by
        change π₂ (π₁ a₀) = x
        have h1 : π₁ a₀ = x := Equiv.swap_apply_left a₀ x
        rw [h1]
        exact Equiv.swap_apply_of_ne_of_ne hb₁x.symm hxy
      have hπb : π b₀ = y := by
        change π₂ (π₁ b₀) = y
        exact Equiv.swap_apply_left b₁ y
      have h := hentry π a₀ b₀
      rwa [hπa, hπb] at h
    refine ⟨M a₀ a₀ - M a₀ b₀, (Fintype.card α : ℂ) * M a₀ b₀, ?_⟩
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, plusProj_apply, smul_eq_mul]
    have hcancel : (Fintype.card α : ℂ) * M a₀ b₀ * ((Fintype.card α : ℝ) : ℂ)⁻¹ = M a₀ b₀ := by
      calc
        (Fintype.card α : ℂ) * M a₀ b₀ * ((Fintype.card α : ℝ) : ℂ)⁻¹
          = ((Fintype.card α : ℂ) * ((Fintype.card α : ℝ) : ℂ)⁻¹) * M a₀ b₀ := by ring
        _ = M a₀ b₀ := by simp
    rw [hcancel]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, mul_one, hdiag x]
      ring
    · simp only [hxy, ↓reduceIte, mul_zero, zero_add, hoff x y hxy]

end PermutationSymmetry

section EnsembleStructure

variable {α : Type*}

/-- Quadratic form `⟨+| ρ_p |+⟩ = μ²` (proof of Theorem `thm:ensemble-state`). -/
theorem plus_expectation_ensembleState [Fintype α] [DecidableEq α] [Nonempty α] {m : ℕ}
    (hm : m ≤ Fintype.card α) :
    star (plusState α).ofLp ⬝ᵥ (ensembleState α m *ᵥ (plusState α).ofLp) =
      ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < ((exactWeightClass α m).card : ℝ) := by
    rw [card_exactWeightClass]
    exact Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hc : (((exactWeightClass α m).card : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  unfold ensembleState
  rw [smul_mulVec, dotProduct_smul, Matrix.sum_mulVec, dotProduct_sum]
  have hterm : ∀ f ∈ exactWeightClass α m,
      star (plusState α).ofLp ⬝ᵥ (pureState (addressState f) *ᵥ (plusState α).ofLp) =
        ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ) := fun f hf ↦ by
    have hinner :
        star (plusState α).ofLp ⬝ᵥ (pureState (addressState f) *ᵥ (plusState α).ofLp) =
          inner ℂ (plusState α) (addressState f) * inner ℂ (addressState f) (plusState α) := by
      simp only [dotProduct, mulVec, pureState_apply, Pi.star_apply, PiLp.inner_apply,
        RCLike.inner_apply, Finset.mul_sum, Finset.sum_mul, Complex.star_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [hinner, inner_plusState_addressState, ← inner_conj_symm, inner_plusState_addressState,
      phaseBias_of_mem_exactWeightClass hf]
    simp only [Complex.conj_ofReal, lambdaPlus, sq, Complex.ofReal_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, smul_eq_mul]
  calc
    (((exactWeightClass α m).card : ℝ) : ℂ)⁻¹ *
        ((exactWeightClass α m).card * ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ))
      = ((((exactWeightClass α m).card : ℝ) : ℂ)⁻¹ *
          (((exactWeightClass α m).card : ℝ) : ℂ)) *
          ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ) := by
        simp [mul_assoc]
    _ = ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ) := by
      rw [inv_mul_cancel₀ hc, one_mul]

/-- **Theorem 3.4 (Ensemble state structure, `thm:ensemble-state`, Eq. `eq:rho-p`)**:
for exact-weight bias class `ℱ(m)` with uniform prior (`N ≥ 2`, `m ≤ N`),
`ρ_p = μ² |+⟩⟨+| + ((1 - μ²) / (N - 1)) Π_⊥`. -/
theorem ensembleState_eq_two_eigenspace [Fintype α] [DecidableEq α] {m : ℕ}
    (hN : 2 ≤ Fintype.card α) (hm : m ≤ Fintype.card α) :
    ensembleState α m =
      ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ) • plusProj α +
        ((lambdaPerp (Fintype.card α) m : ℝ) : ℂ) • perpProj α := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c₁, c₂, hM⟩ :=
    exists_eq_smul_one_add_smul_plusProj_of_perm_invariant
      (ensembleState_perm_invariant (α := α) m)
  have htr : c₁ * (Fintype.card α : ℂ) + c₂ = 1 := by
    have h1 := (isDensityMatrix_ensembleState hm).trace_eq_one
    rw [hM, trace_add, trace_smul, trace_smul, trace_one, trace_plusProj] at h1
    simpa [smul_eq_mul, mul_comm] using h1
  have hplus : c₁ + c₂ = ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ) := by
    have h2 := plus_expectation_ensembleState hm
    rw [hM, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, plusProj_mulVec_plusState,
      dotProduct_add, dotProduct_smul, dotProduct_smul] at h2
    have hnorm : star (plusState α).ofLp ⬝ᵥ (plusState α).ofLp = 1 := by
      rw [EuclideanSpace.star_dotProduct_self_eq_norm_sq, norm_plusState, Complex.ofReal_one,
        one_pow]
    simpa [hnorm, smul_eq_mul] using h2
  have hNm1 : ((Fintype.card α : ℝ) : ℂ) - 1 ≠ 0 := by
    have hR : (Fintype.card α : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hN
      linarith
    exact_mod_cast hR
  have hc₁ : c₁ = ((lambdaPerp (Fintype.card α) m : ℝ) : ℂ) := by
    have hdiff : c₁ * ((Fintype.card α : ℂ) - 1) =
        1 - ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ) := by
      linear_combination htr - hplus
    unfold lambdaPerp
    rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one]
    exact eq_div_of_mul_eq hNm1 hdiff
  have hc₂ : c₂ = ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ) -
      ((lambdaPerp (Fintype.card α) m : ℝ) : ℂ) := by
    linear_combination hplus - hc₁
  rw [hM, hc₁, hc₂, perpProj]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The `(N - 1)`-dimensional subspace `ker(⟨+|) = (span{|+⟩})ᗮ` of `EuclideanSpace ℂ α`. -/
noncomputable def kerPlus (α : Type*) [Fintype α] : Submodule ℂ (EuclideanSpace ℂ α) :=
  (Submodule.span ℂ ({plusState α} : Set (EuclideanSpace ℂ α)))ᗮ

theorem mem_kerPlus_iff [Fintype α] {v : EuclideanSpace ℂ α} :
    v ∈ kerPlus α ↔ inner ℂ (plusState α) v = 0 := by
  rw [kerPlus, Submodule.mem_orthogonal_singleton_iff_inner_right]

theorem plusProj_mulVec_of_mem_kerPlus [Fintype α] {v : EuclideanSpace ℂ α}
    (hv : v ∈ kerPlus α) :
    plusProj α *ᵥ v.ofLp = 0 := by
  have hinner : inner ℂ (plusState α) v = 0 := mem_kerPlus_iff.mp hv
  funext a
  simp only [mulVec, dotProduct, plusProj, pureState_apply, Pi.zero_apply]
  have hpull :
      ∑ b : α, (plusState α).ofLp a * star ((plusState α).ofLp b) * v.ofLp b =
        (plusState α).ofLp a * inner ℂ (plusState α) v := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [RCLike.inner_apply, Complex.star_def]
    ring
  rw [hpull, hinner, mul_zero]

theorem perpProj_mulVec_of_mem_kerPlus [Fintype α] [DecidableEq α]
    {v : EuclideanSpace ℂ α} (hv : v ∈ kerPlus α) :
    perpProj α *ᵥ v.ofLp = v.ofLp := by
  rw [perpProj, sub_mulVec, one_mulVec, plusProj_mulVec_of_mem_kerPlus hv, sub_zero]

/-- **Corollary 3.5 (Two-eigenspace structure, `cor:eigenstructure`)**, part 1:
`|+⟩` is an eigenvector of `ρ_p` with eigenvalue `λ_+ = μ²`. -/
theorem ensembleState_mulVec_plusState [Fintype α] [DecidableEq α] {m : ℕ}
    (hN : 2 ≤ Fintype.card α) (hm : m ≤ Fintype.card α) :
    ensembleState α m *ᵥ (plusState α).ofLp =
      ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ) • (plusState α).ofLp := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  rw [ensembleState_eq_two_eigenspace hN hm, add_mulVec, smul_mulVec, smul_mulVec,
    plusProj_mulVec_plusState, perpProj_mulVec_plusState, smul_zero, add_zero]

/-- **Corollary 3.5 (Two-eigenspace structure, `cor:eigenstructure`)**, part 2:
every `v ∈ ker(⟨+|)` satisfies `ρ_p v = λ_⊥ v`. -/
theorem ensembleState_mulVec_of_mem_kerPlus [Fintype α] [DecidableEq α] {m : ℕ}
    (hN : 2 ≤ Fintype.card α) (hm : m ≤ Fintype.card α)
    {v : EuclideanSpace ℂ α} (hv : v ∈ kerPlus α) :
    ensembleState α m *ᵥ v.ofLp =
      ((lambdaPerp (Fintype.card α) m : ℝ) : ℂ) • v.ofLp := by
  rw [ensembleState_eq_two_eigenspace hN hm, add_mulVec, smul_mulVec, smul_mulVec,
    plusProj_mulVec_of_mem_kerPlus hv, perpProj_mulVec_of_mem_kerPlus hv, smul_zero, zero_add]

/-- Dimension of `span{|+⟩}` is `1`. -/
theorem finrank_span_plusState [Fintype α] [Nonempty α] :
    Module.finrank ℂ (Submodule.span ℂ ({plusState α} : Set (EuclideanSpace ℂ α))) = 1 := by
  have hne : plusState α ≠ 0 := by
    intro h0
    have := norm_plusState (α := α)
    rw [h0, norm_zero] at this
    norm_num at this
  exact finrank_span_singleton hne

/-- Dimension of `ker(⟨+|)` is `N - 1`. -/
theorem finrank_kerPlus [Fintype α] [Nonempty α] :
    Module.finrank ℂ (kerPlus α) = Fintype.card α - 1 := by
  have hadd := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℂ ({plusState α} : Set (EuclideanSpace ℂ α)))
  rw [finrank_span_plusState, finrank_euclideanSpace] at hadd
  change 1 + Module.finrank ℂ (kerPlus α) = Fintype.card α at hadd
  omega

/-- **Corollary 3.5 (`cor:eigenstructure`)**, characteristic polynomial:
`charpoly(ρ_p) = (X - λ_+) (X - λ_⊥)^{N - 1}`, establishing algebraic multiplicities `1` and
`N - 1` on the two orthogonal invariant subspaces `span{|+⟩}` and `ker(⟨+|)`. -/
theorem ensembleState_charpoly [Fintype α] [DecidableEq α] {m : ℕ}
    (hN : 2 ≤ Fintype.card α) (hm : m ≤ Fintype.card α) :
    (ensembleState α m).charpoly =
      (X - C ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ)) *
        (X - C ((lambdaPerp (Fintype.card α) m : ℝ) : ℂ)) ^ (Fintype.card α - 1) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let S : Submodule ℂ (EuclideanSpace ℂ α) := Submodule.span ℂ {plusState α}
  have hcompl : IsCompl S (kerPlus α) := Submodule.isCompl_orthogonal (K := S)
  let e : (S × kerPlus α) ≃ₗ[ℂ] EuclideanSpace ℂ α :=
    Submodule.prodEquivOfIsCompl S (kerPlus α) hcompl
  let bS : Module.Basis (Fin 1) ℂ S := Module.finBasisOfFinrankEq ℂ S finrank_span_plusState
  let bK : Module.Basis (Fin (Fintype.card α - 1)) ℂ (kerPlus α) :=
    Module.finBasisOfFinrankEq ℂ (kerPlus α) finrank_kerPlus
  let B : Module.Basis (Fin 1 ⊕ Fin (Fintype.card α - 1)) ℂ (EuclideanSpace ℂ α) :=
    (bS.prod bK).map e
  let T : Module.End ℂ (EuclideanSpace ℂ α) := Matrix.toEuclideanLin (ensembleState α m)
  have hT_toLin : T.charpoly = (ensembleState α m).charpoly := by
    rw [show T = (ensembleState α m).toLin (EuclideanSpace.basisFun α ℂ).toBasis
      (EuclideanSpace.basisFun α ℂ).toBasis by
        simp [T, Matrix.toEuclideanLin_eq_toLin_orthonormal]]
    exact Matrix.charpoly_toLin (ensembleState α m) (EuclideanSpace.basisFun α ℂ).toBasis
  let d : Fin 1 ⊕ Fin (Fintype.card α - 1) → ℂ :=
    Sum.elim (fun _ ↦ ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ))
      (fun _ ↦ ((lambdaPerp (Fintype.card α) m : ℝ) : ℂ))
  have hTeig : ∀ idx, T (B idx) = d idx • B idx := by
    intro idx
    cases idx with
    | inl u =>
      have hmem : B (Sum.inl u) ∈ S := by
        simp [B, e]
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      rw [← hc, map_smul]
      have hplus : T (plusState α) =
          ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ) • plusState α := by
        ext a
        simpa [T, Matrix.toLpLin_apply] using
          congrFun (ensembleState_mulVec_plusState (α := α) hN hm) a
      rw [hplus, smul_comm]
      rfl
    | inr k =>
      have hBk_mem : B (Sum.inr k) ∈ kerPlus α := by
        simp [B, e]
      ext a
      simpa [T, d, Matrix.toLpLin_apply] using
        congrFun (ensembleState_mulVec_of_mem_kerPlus (α := α) hN hm hBk_mem) a
  have hmat : LinearMap.toMatrix B B T = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, hTeig j, map_smul, B.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [← hT_toLin, ← LinearMap.charpoly_toMatrix T B, hmat, Matrix.charpoly_diagonal,
    Fintype.prod_sum_type]
  simp [d, Finset.prod_const, Finset.card_univ]

/-- When `λ_+ ≠ λ_⊥` (equivalently `N μ² ≠ 1`), the full eigenspaces of `ρ_p` are strictly
`span{|+⟩}` (dimension 1) and `ker(⟨+|)` (dimension `N - 1`). -/
theorem ensembleState_eigenspaces_of_ne [Fintype α] [DecidableEq α] {m : ℕ}
    (hN : 2 ≤ Fintype.card α) (hm : m ≤ Fintype.card α)
    (hne : lambdaPlus (Fintype.card α) m ≠ lambdaPerp (Fintype.card α) m) :
    Module.End.eigenspace (Matrix.toEuclideanLin (ensembleState α m))
        ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ) =
        Submodule.span ℂ {plusState α} ∧
      Module.End.eigenspace (Matrix.toEuclideanLin (ensembleState α m))
        ((lambdaPerp (Fintype.card α) m : ℝ) : ℂ) =
        kerPlus α := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hneC : ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ) ≠
      ((lambdaPerp (Fintype.card α) m : ℝ) : ℂ) := by
    exact_mod_cast hne
  have hdecomp : ∀ v : EuclideanSpace ℂ α,
      ∃ (c : ℂ) (w : EuclideanSpace ℂ α), w ∈ kerPlus α ∧ v = c • plusState α + w := by
    intro v
    let c : ℂ := inner ℂ (plusState α) v
    refine ⟨c, v - c • plusState α, ?_, by abel⟩
    rw [mem_kerPlus_iff, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      norm_plusState]
    simp [c]
  constructor
  · ext v
    rw [Module.End.mem_eigenspace_iff]
    constructor
    · intro hv
      obtain ⟨c, w, hw, rfl⟩ := hdecomp v
      have hact : Matrix.toEuclideanLin (ensembleState α m) (c • plusState α + w) =
          (((lambdaPlus (Fintype.card α) m : ℝ) : ℂ) * c) • plusState α +
            ((lambdaPerp (Fintype.card α) m : ℝ) : ℂ) • w := by
        rw [map_add, map_smul]
        have h1 : Matrix.toEuclideanLin (ensembleState α m) (plusState α) =
            ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ) • plusState α := by
          ext a
          simpa [Matrix.toLpLin_apply] using
            congrFun (ensembleState_mulVec_plusState (α := α) hN hm) a
        have h2 : Matrix.toEuclideanLin (ensembleState α m) w =
            ((lambdaPerp (Fintype.card α) m : ℝ) : ℂ) • w := by
          ext a
          simpa [Matrix.toLpLin_apply] using
            congrFun (ensembleState_mulVec_of_mem_kerPlus (α := α) hN hm hw) a
        rw [h1, h2, smul_smul, mul_comm]
      rw [hact, smul_add, smul_smul] at hv
      have hw0 : (((lambdaPerp (Fintype.card α) m : ℝ) : ℂ) -
          ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ)) • w = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr (add_left_cancel hv)
      have hwz : w = 0 := (smul_eq_zero.mp hw0).resolve_left (sub_ne_zero.mpr hneC.symm)
      rw [hwz, add_zero]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    · intro hv
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      rw [map_smul]
      have h1 : Matrix.toEuclideanLin (ensembleState α m) (plusState α) =
          ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ) • plusState α := by
        ext a
        simpa [Matrix.toLpLin_apply] using
          congrFun (ensembleState_mulVec_plusState (α := α) hN hm) a
      rw [h1, smul_comm]
  · ext v
    rw [Module.End.mem_eigenspace_iff]
    constructor
    · intro hv
      obtain ⟨c, w, hw, rfl⟩ := hdecomp v
      have hact : Matrix.toEuclideanLin (ensembleState α m) (c • plusState α + w) =
          (((lambdaPlus (Fintype.card α) m : ℝ) : ℂ) * c) • plusState α +
            ((lambdaPerp (Fintype.card α) m : ℝ) : ℂ) • w := by
        rw [map_add, map_smul]
        have h1 : Matrix.toEuclideanLin (ensembleState α m) (plusState α) =
            ((lambdaPlus (Fintype.card α) m : ℝ) : ℂ) • plusState α := by
          ext a
          simpa [Matrix.toLpLin_apply] using
            congrFun (ensembleState_mulVec_plusState (α := α) hN hm) a
        have h2 : Matrix.toEuclideanLin (ensembleState α m) w =
            ((lambdaPerp (Fintype.card α) m : ℝ) : ℂ) • w := by
          ext a
          simpa [Matrix.toLpLin_apply] using
            congrFun (ensembleState_mulVec_of_mem_kerPlus (α := α) hN hm hw) a
        rw [h1, h2, smul_smul, mul_comm]
      rw [hact, smul_add, smul_smul] at hv
      have hc0 : ((((lambdaPlus (Fintype.card α) m : ℝ) : ℂ) -
          ((lambdaPerp (Fintype.card α) m : ℝ) : ℂ)) * c) • plusState α = 0 := by
        have hEq := add_right_cancel hv
        rw [sub_mul, sub_smul]
        exact sub_eq_zero.mpr hEq
      have hplusNe : plusState α ≠ 0 := by
        intro h0
        have := norm_plusState (α := α)
        rw [h0, norm_zero] at this
        norm_num at this
      have hmul0 := (smul_eq_zero.mp hc0).resolve_right hplusNe
      have hcz : c = 0 := (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hneC)
      simpa [hcz] using hw
    · intro hv
      ext a
      simpa [Matrix.toLpLin_apply] using
        congrFun (ensembleState_mulVec_of_mem_kerPlus (α := α) hN hm hv) a

/-- **Corollary 3.5 (`cor:eigenstructure`)**, commutativity:
`ρ_p` and `ρ_{p'}` commute for all exact weights `m₀, m₁ ≤ N` (`N ≥ 2`). -/
theorem ensembleState_commute [Fintype α] [DecidableEq α] {m₀ m₁ : ℕ}
    (hN : 2 ≤ Fintype.card α) (hm₀ : m₀ ≤ Fintype.card α) (hm₁ : m₁ ≤ Fintype.card α) :
    ensembleState α m₀ * ensembleState α m₁ = ensembleState α m₁ * ensembleState α m₀ := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  rw [ensembleState_eq_two_eigenspace hN hm₀, ensembleState_eq_two_eigenspace hN hm₁]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    plusProj_mul_self, perpProj_mul_self, plusProj_mul_perpProj, perpProj_mul_plusProj,
    smul_zero, add_zero, zero_add, mul_comm]

/-- Degenerate-coincidence illustration: at `N = 4, m = 1` (`p = 1/4, μ = 1/2`), `λ_+ = λ_⊥ = 1/4`
and `ρ_{1/4} = (1/4) I_4` is maximally mixed. -/
theorem ensembleState_four_one_eq_maxMixed :
    lambdaPlus 4 1 = 1 / 4 ∧ lambdaPerp 4 1 = 1 / 4 ∧
      ensembleState (Fin 4) 1 = ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hlp : lambdaPlus 4 1 = 1 / 4 := by
    unfold lambdaPlus classPhaseBias classBias
    norm_num
  have hlk : lambdaPerp 4 1 = 1 / 4 := by
    unfold lambdaPerp
    rw [hlp]
    norm_num
  refine ⟨hlp, hlk, ?_⟩
  rw [ensembleState_eq_two_eigenspace (α := Fin 4) (m := 1) (by decide) (by decide),
    Fintype.card_fin, hlp, hlk, ← smul_add, perpProj, add_sub_cancel]

end EnsembleStructure

end Papers.arxiv_2512_17503
