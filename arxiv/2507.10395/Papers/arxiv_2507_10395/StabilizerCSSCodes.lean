module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Yi Lai, Pei-Hao Liou, Yingkai Ouyang,
   "Fault-Tolerant Quantum Error Correction for Constant-Excitation Stabilizer Codes under
   Coherent Noise", arXiv:2507.10395 (v2), https://arxiv.org/abs/2507.10395v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.FixedWeightSubspace
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2507_10395.PauliGroup
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Stabilizer Codes, Constant-Excitation Codes, and CSS Codes

Formalization of quantum stabilizer codes, codespace projectors, constant-excitation (CE) states
and stabilizer codes (including Lemma 1 of `arXiv:2507.10395v2`), and CSS stabilizer codes with
global shift vector $\mathbf{y}$.

## Main declarations

- `StabilizerCode`, `StabilizerCode.codespace`, `StabilizerCode.codespaceProjector`,
  `StabilizerCode.trace_codespaceProjector`, `StabilizerCode.codespace_ne_bot`,
  `StabilizerCode.mem_subgroup_of_forall_codespace_fix`, `StabilizerCode.normalizer`,
  `StabilizerCode.stabilizerDistance`: quantum stabilizer codes, codespace projector, trace
  dimension formula, nontriviality of codespace, and normalizer / minimum distance.
- `qubitBitWeight_zmod2ToBool`, `IsCECode`, `negOnePow_pauliZAll_mem_of_isCECode`,
  `even_xyCount_of_mem_normalizer_of_isCECode`, `even_xyCount_of_mem_subgroup_of_isCECode`:
  $w$-constant-excitation codes (reusing `QuantumInformation.qubitBitWeight` and
  `QuantumInformation.fixedWeightSubspace`), $(-1)^w Z^{\otimes n} \in \mathcal{S}$, and even
  $X/Y$-support count on normalizers and stabilizers.
- `CSSCode`, `pauliXVec`, `pauliZVec`, `shiftedPauliZVec`, `CSSCode.toStabilizerCode`,
  `CSSCode.ketLogical`, `CSSCode.ketLogicalQuot`, `CSSCode.orthonormal_ketLogicalQuot`,
  `CSSCode.codespace_toStabilizerCode_eq_span`, `CSSCode.cssXDistance`, `CSSCode.cssZDistance`,
  `CSSCode.cssDistance`, `CSSCode.stabilizerDistance_toStabilizerCode`, `IsCECSSCode`,
  `isCECSSCode_iff`: CSS stabilizer codes with global shift $\mathbf{y}$, orthonormal logical
  basis, codespace span, CSS distance equality, and constant-weight characterization of CE CSS
  codes.

## Source correspondence

- `arXiv:2507.10395v2`, Section II, Section IV (Lemma 1), and Appendix A.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2507_10395

private lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
private lemma zmod4_cases : ∀ r : ZMod 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by decide

section StabilizerAndCECodes

/-- Quantum stabilizer code on $n$ qubits with Abelian stabilizer subgroup not containing
$-I^{\otimes n}$. -/
@[ext]
structure StabilizerCode (n : ℕ) where
  /-- Underlying subgroup $\mathcal{S} \le \mathcal{G}_n$ of Pauli stabilizers. -/
  subgroup : Subgroup (PauliOp n)
  /-- Pairwise commutativity of all elements of $\mathcal{S}$. -/
  comm : ∀ g ∈ subgroup, ∀ h ∈ subgroup, Commute g h
  /-- Exclusion of $-I^{\otimes n}$ from $\mathcal{S}$. -/
  negOne_notMem : negOne ∉ subgroup

/-- Scoped `Fintype` instance for the stabilizer subgroup of `S : StabilizerCode n`. -/
noncomputable scoped instance instFintypeStabilizerCodeSubgroup (n : ℕ) (S : StabilizerCode n) :
    Fintype S.subgroup :=
  Fintype.ofFinite S.subgroup

lemma StabilizerCode.sq_eq_one_of_mem {n : ℕ} (S : StabilizerCode n) {g : PauliOp n}
    (hg : g ∈ S.subgroup) : g * g = 1 := by
  have hx : (g * g).xVec = fun _ ↦ false := by ext j; simp
  have hz : (g * g).zVec = fun _ ↦ false := by ext j; simp
  have hp2 : (g * g).phase = 0 ∨ (g * g).phase = 2 := by
    simp only [mul_phase]
    generalize (Finset.univ.filter fun j : Fin n ↦ g.zVec j && g.xVec j).card = k
    rw [two_mul_nat_zmod4 k]
    rcases zmod4_cases g.phase with h | h | h | h <;> rw [h] <;>
      split_ifs <;> decide
  rcases hp2 with hp | hp
  · ext j <;> simp [hp]
  · exfalso; apply S.negOne_notMem
    have hneg : g * g = negOne := by ext j <;> simp [hp]
    rw [← hneg]; exact S.subgroup.mul_mem hg hg

lemma StabilizerCode.eq_one_of_mem_of_xVec_zVec {n : ℕ} (S : StabilizerCode n) {g : PauliOp n}
    (hg : g ∈ S.subgroup) (hx : g.xVec = fun _ ↦ false) (hz : g.zVec = fun _ ↦ false) :
    g = 1 := by
  have hsq := S.sq_eq_one_of_mem hg
  have h2 : (g * g).phase = g.phase + g.phase := by simp [hx]
  have hp : g.phase = 0 := by
    rcases zmod4_cases g.phase with h | h | h | h
    · exact h
    · rw [h] at h2; rw [hsq, one_phase] at h2; exact absurd h2 (by decide)
    · exfalso; apply S.negOne_notMem
      have hneg : g = negOne := by ext <;> simp [h, hx, hz]
      rwa [← hneg]
    · rw [h] at h2; rw [hsq, one_phase] at h2; exact absurd h2 (by decide)
  ext <;> simp [hp, hx, hz]

/-- Joint $+1$ eigenspace of a stabilizer code $S$. -/
@[expose] def StabilizerCode.codespace {n : ℕ} (S : StabilizerCode n) :
    Submodule ℂ (QuantumInformation.QubitSpace n) where
  carrier := { ψ | ∀ g ∈ S.subgroup, g.toLinearMap ψ = ψ }
  zero_mem' _ _ := map_zero _
  add_mem' hψ hφ g hg := by rw [map_add, hψ g hg, hφ g hg]
  smul_mem' _ _ hψ g hg := by rw [map_smul, hψ g hg]

@[grind =] lemma StabilizerCode.mem_codespace_iff {n : ℕ} (S : StabilizerCode n)
    (ψ : QuantumInformation.QubitSpace n) :
    ψ ∈ S.codespace ↔ ∀ g ∈ S.subgroup, g.toLinearMap ψ = ψ := Iff.rfl

/-- Codespace projector $P_S = \frac{1}{|S|} \sum_{g \in S} g$. -/
@[expose] noncomputable def StabilizerCode.codespaceProjector {n : ℕ} (S : StabilizerCode n) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  ((Nat.card S.subgroup : ℂ)⁻¹) • ∑ g : S.subgroup, g.1.toLinearMap

lemma StabilizerCode.codespaceProjector_def {n : ℕ} (S : StabilizerCode n) :
    S.codespaceProjector =
      ((Nat.card S.subgroup : ℂ)⁻¹) • ∑ g : S.subgroup, g.1.toLinearMap := rfl

private lemma StabilizerCode.natCard_ne_zero_complex {n : ℕ} (S : StabilizerCode n) :
    (Nat.card S.subgroup : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.card_pos_iff.mpr ⟨⟨1, S.subgroup.one_mem⟩, Finite.of_fintype _⟩).ne'

private lemma linearMap_comp_sum {R V ι : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (s : Finset ι) (A : V →ₗ[R] V) (B : ι → V →ₗ[R] V) :
    A ∘ₗ (∑ i ∈ s, B i) = ∑ i ∈ s, A ∘ₗ B i := by ext v; simp [LinearMap.sum_apply]

private lemma linearMap_sum_comp {R V ι : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (s : Finset ι) (A : ι → V →ₗ[R] V) (B : V →ₗ[R] V) :
    (∑ i ∈ s, A i) ∘ₗ B = ∑ i ∈ s, A i ∘ₗ B := by ext v; simp [LinearMap.sum_apply]

private lemma StabilizerCode.mul_sum_subgroup {n : ℕ} (S : StabilizerCode n)
    {h : PauliOp n} (hh : h ∈ S.subgroup) :
    h.toLinearMap ∘ₗ (∑ g : S.subgroup, g.1.toLinearMap) =
      ∑ g : S.subgroup, g.1.toLinearMap := by
  let e : S.subgroup ≃ S.subgroup :=
    { toFun := fun g ↦ ⟨h * g.1, S.subgroup.mul_mem hh g.2⟩
      invFun := fun g ↦ ⟨h⁻¹ * g.1, S.subgroup.mul_mem (S.subgroup.inv_mem hh) g.2⟩
      left_inv := fun g ↦ Subtype.ext (inv_mul_cancel_left h g.1)
      right_inv := fun g ↦ Subtype.ext (mul_inv_cancel_left h g.1) }
  rw [linearMap_comp_sum]
  refine Finset.sum_equiv e (fun _ ↦ by simp) fun g _ ↦ ?_
  rw [← Module.End.mul_eq_comp, ← map_mul]; rfl

theorem StabilizerCode.codespaceProjector_idempotent {n : ℕ} (S : StabilizerCode n) :
    S.codespaceProjector ∘ₗ S.codespaceProjector = S.codespaceProjector := by
  rw [StabilizerCode.codespaceProjector_def, LinearMap.comp_smul, LinearMap.smul_comp,
    linearMap_sum_comp]
  have hsum : (∑ g : S.subgroup, g.1.toLinearMap ∘ₗ ∑ k : S.subgroup, k.1.toLinearMap) =
      (Nat.card S.subgroup : ℂ) • ∑ k : S.subgroup, k.1.toLinearMap := by
    have hterm : ∀ g : S.subgroup,
        g.1.toLinearMap ∘ₗ (∑ k : S.subgroup, k.1.toLinearMap) =
          ∑ k : S.subgroup, k.1.toLinearMap := fun g ↦ S.mul_sum_subgroup g.2
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      Nat.card_eq_fintype_card]
  rw [hsum, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ S.natCard_ne_zero_complex, mul_one]

lemma StabilizerCode.codespaceProjector_mem_codespace {n : ℕ} (S : StabilizerCode n)
    (ψ : QuantumInformation.QubitSpace n) : S.codespaceProjector ψ ∈ S.codespace := by
  intro h hh
  rw [StabilizerCode.codespaceProjector_def, LinearMap.smul_apply, map_smul]
  congr 1
  have hmul := DFunLike.congr_fun (S.mul_sum_subgroup hh) ψ
  rw [LinearMap.comp_apply] at hmul; exact hmul

theorem StabilizerCode.codespaceProjector_apply_eq_self_iff {n : ℕ} (S : StabilizerCode n)
    (ψ : QuantumInformation.QubitSpace n) :
    S.codespaceProjector ψ = ψ ↔ ψ ∈ S.codespace := by
  refine ⟨fun h ↦ h ▸ S.codespaceProjector_mem_codespace ψ, fun hψ ↦ ?_⟩
  rw [StabilizerCode.codespaceProjector_def, LinearMap.smul_apply, LinearMap.sum_apply]
  have hterm : ∀ g : S.subgroup, g.1.toLinearMap ψ = ψ := fun g ↦ hψ g.1 g.2
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    ← Nat.card_eq_fintype_card, smul_smul, inv_mul_cancel₀ S.natCard_ne_zero_complex, one_smul]

theorem StabilizerCode.trace_codespaceProjector {n : ℕ} (S : StabilizerCode n) :
    LinearMap.trace ℂ (QuantumInformation.QubitSpace n) S.codespaceProjector =
      (2 ^ n : ℂ) / Nat.card S.subgroup := by
  rw [StabilizerCode.codespaceProjector_def, map_smul, map_sum, smul_eq_mul, div_eq_inv_mul]
  congr 1
  rw [Finset.sum_eq_single (1 : S.subgroup)]
  · have h1 : ((1 : S.subgroup) : PauliOp n) = 1 := rfl
    rw [h1, PauliOp.trace_toLinearMap, ite_eq_left ⟨rfl, rfl⟩, one_phase, phaseFactor_zero,
      one_mul]
  · intro g _ hg1
    rw [PauliOp.trace_toLinearMap, ite_eq_right]
    rintro ⟨hx, hz⟩; exact hg1 (Subtype.ext (S.eq_one_of_mem_of_xVec_zVec g.2 hx hz))
  · intro hbad; exact absurd (Finset.mem_univ (1 : S.subgroup)) hbad

theorem StabilizerCode.codespace_ne_bot {n : ℕ} (S : StabilizerCode n) :
    S.codespace ≠ ⊥ := by
  intro hbot
  have hP : S.codespaceProjector = 0 := by
    ext ψ; have hmem := S.codespaceProjector_mem_codespace ψ
    rw [hbot, Submodule.mem_bot] at hmem; simp [hmem]
  have htr := S.trace_codespaceProjector
  rw [hP, map_zero] at htr
  exact div_ne_zero (pow_ne_zero n two_ne_zero) S.natCard_ne_zero_complex htr.symm

theorem StabilizerCode.mem_subgroup_of_forall_codespace_fix {n : ℕ} (S : StabilizerCode n)
    {g : PauliOp n} (hg : ∀ ψ ∈ S.codespace, g.toLinearMap ψ = ψ) :
    g ∈ S.subgroup := by
  have hcomp : g.toLinearMap ∘ₗ S.codespaceProjector = S.codespaceProjector := by
    ext ψ i; exact congrArg (fun φ : QuantumInformation.QubitSpace n ↦ φ.ofLp i)
      (hg (S.codespaceProjector ψ) (S.codespaceProjector_mem_codespace ψ))
  have htr := congrArg (LinearMap.trace ℂ (QuantumInformation.QubitSpace n)) hcomp
  rw [S.trace_codespaceProjector, StabilizerCode.codespaceProjector_def, LinearMap.comp_smul,
    linearMap_comp_sum, map_smul, map_sum, smul_eq_mul, div_eq_inv_mul] at htr
  have hsum : (∑ h : S.subgroup,
      LinearMap.trace ℂ (QuantumInformation.QubitSpace n) (g * h.1).toLinearMap) =
      (2 ^ n : ℂ) := by
    have hmul : ∀ h : S.subgroup, g.toLinearMap ∘ₗ h.1.toLinearMap = (g * h.1).toLinearMap :=
      fun h ↦ by rw [← Module.End.mul_eq_comp, ← map_mul]
    simp_rw [hmul] at htr
    exact mul_left_cancel₀ (inv_ne_zero S.natCard_ne_zero_complex) htr
  let P : S.subgroup → Prop := fun h ↦
    (g * h.1).xVec = (fun _ ↦ false) ∧ (g * h.1).zVec = (fun _ ↦ false)
  classical
  have hex : ∃ h : S.subgroup, P h := by
    by_contra hno
    have hzero : (∑ h : S.subgroup,
        LinearMap.trace ℂ (QuantumInformation.QubitSpace n) (g * h.1).toLinearMap) = 0 :=
      Finset.sum_eq_zero fun h _ ↦ by
        rw [PauliOp.trace_toLinearMap, ite_eq_right (fun hp ↦ hno ⟨h, hp⟩)]
    rw [hzero] at hsum; exact pow_ne_zero n two_ne_zero hsum.symm
  obtain ⟨h₀, hh₀⟩ := hex
  have huniq : ∀ h : S.subgroup, h ≠ h₀ → ¬ P h := by
    intro h hh hp; apply hh
    have hmem : h₀.1⁻¹ * h.1 ∈ S.subgroup := S.subgroup.mul_mem (S.subgroup.inv_mem h₀.2) h.2
    have heq : h₀.1⁻¹ * h.1 = (g * h₀.1)⁻¹ * (g * h.1) := by group
    have hx : (h₀.1⁻¹ * h.1).xVec = fun _ ↦ false := by
      ext j
      have h1 : (h₀.1⁻¹ * h.1).xVec j = ((g * h₀.1)⁻¹ * (g * h.1)).xVec j :=
        congrArg (fun op : PauliOp n ↦ op.xVec j) heq
      have h2 : ((g * h₀.1)⁻¹ * (g * h.1)).xVec j = false := by
        rw [mul_xVec, inv_xVec, congrFun hh₀.1 j, congrFun hp.1 j]; rfl
      exact h1.trans h2
    have hz : (h₀.1⁻¹ * h.1).zVec = fun _ ↦ false := by
      ext j
      have h1 : (h₀.1⁻¹ * h.1).zVec j = ((g * h₀.1)⁻¹ * (g * h.1)).zVec j :=
        congrArg (fun op : PauliOp n ↦ op.zVec j) heq
      have h2 : ((g * h₀.1)⁻¹ * (g * h.1)).zVec j = false := by
        rw [mul_zVec, inv_zVec, congrFun hh₀.2 j, congrFun hp.2 j]; rfl
      exact h1.trans h2
    exact Subtype.ext (inv_mul_eq_one.mp (S.eq_one_of_mem_of_xVec_zVec hmem hx hz)).symm
  rw [Finset.sum_eq_single h₀] at hsum
  · rw [PauliOp.trace_toLinearMap, ite_eq_left hh₀] at hsum
    have hp : phaseFactor (g * h₀.1).phase = 1 :=
      mul_right_cancel₀ (pow_ne_zero n two_ne_zero) (by simpa using hsum)
    have hp0 : (g * h₀.1).phase = 0 := phaseFactor_injective (hp.trans phaseFactor_zero.symm)
    have hgh1 : g * h₀.1 = 1 := by
      ext j
      · exact hp0
      · exact (congrFun hh₀.1 j).trans (one_xVec j).symm
      · exact (congrFun hh₀.2 j).trans (one_zVec j).symm
    rw [eq_inv_of_mul_eq_one_left hgh1]; exact S.subgroup.inv_mem h₀.2
  · intro h _ hh; rw [PauliOp.trace_toLinearMap, ite_eq_right (huniq h hh)]
  · intro hbad; exact absurd (Finset.mem_univ h₀) hbad

/-- Normalizer $\mathcal{N}(S)$ of a stabilizer code $S$ in $\mathcal{G}_n$. -/
@[expose] def StabilizerCode.normalizer {n : ℕ} (S : StabilizerCode n) : Subgroup (PauliOp n) :=
  Subgroup.centralizer (S.subgroup : Set (PauliOp n))

lemma StabilizerCode.subgroup_le_normalizer {n : ℕ} (S : StabilizerCode n) :
    S.subgroup ≤ S.normalizer := by
  intro g hg; rw [StabilizerCode.normalizer, Subgroup.mem_centralizer_iff]
  exact fun s hs ↦ (S.comm s hs g hg).eq

theorem StabilizerCode.mem_normalizer_iff {n : ℕ} (S : StabilizerCode n) (g : PauliOp n) :
    g ∈ S.normalizer ↔ ∀ s ∈ S.subgroup, g * s * g⁻¹ ∈ S.subgroup := by
  rw [StabilizerCode.normalizer, Subgroup.mem_centralizer_iff]
  constructor
  · intro h s hs; have hconj : g * s * g⁻¹ = s := by rw [← h s hs, mul_inv_cancel_right]
    rwa [hconj]
  · intro h s hs
    rcases PauliOp.commute_or_anticommute g s with hcomm | hanti
    · exact hcomm.symm
    · exfalso; apply S.negOne_notMem
      have hconj : g * s * g⁻¹ = negOne * s := by
        rw [hanti, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      have hneg : (negOne * s) * s⁻¹ = negOne := mul_inv_cancel_right negOne s
      rw [← hneg]; exact S.subgroup.mul_mem (hconj ▸ h s hs) (S.subgroup.inv_mem hs)

/-- Minimum distance of a stabilizer code $S$. -/
@[expose] noncomputable def StabilizerCode.stabilizerDistance {n : ℕ} (S : StabilizerCode n) : ℕ :=
  sInf { d | ∃ g ∈ S.normalizer, (∀ α : ZMod 4, phasePow α * g ∉ S.subgroup) ∧ g.weight = d }

lemma StabilizerCode.stabilizerDistance_def {n : ℕ} (S : StabilizerCode n) :
    S.stabilizerDistance =
      sInf { d | ∃ g ∈ S.normalizer, (∀ α : ZMod 4, phasePow α * g ∉ S.subgroup) ∧ g.weight = d } :=
  rfl

@[simp] lemma qubitBitWeight_zmod2ToBool {n : ℕ} (v : Fin n → ZMod 2) :
    QuantumInformation.qubitBitWeight (zmod2ToBool n v) = hammingNorm v := by
  simp [QuantumInformation.qubitBitWeight_def, hammingNorm]

/-- Predicate asserting that $S$ is a $w$-constant-excitation ($w$-CE) stabilizer code. -/
@[expose] def IsCECode {n : ℕ} (w : ℕ) (S : StabilizerCode n) : Prop :=
  S.codespace ≤ QuantumInformation.fixedWeightSubspace n w

lemma isCECode_def {n : ℕ} (w : ℕ) (S : StabilizerCode n) :
    IsCECode w S ↔ S.codespace ≤ QuantumInformation.fixedWeightSubspace n w := Iff.rfl

private def negOnePowZAll (n w : ℕ) : PauliOp n where
  phase := if Even w then 0 else 2; xVec _ := false; zVec _ := true

private lemma phasePow_mul_pauliZAll_eq (n w : ℕ) :
    phasePow (if Even w then 0 else 2) * pauliZAll = negOnePowZAll n w := by
  ext <;> simp [negOnePowZAll]

theorem negOnePow_pauliZAll_mem_of_isCECode {n w : ℕ} {S : StabilizerCode n}
    (hS : IsCECode w S) :
    phasePow (if Even w then 0 else 2) * pauliZAll ∈ S.subgroup := by
  rw [phasePow_mul_pauliZAll_eq]
  apply S.mem_subgroup_of_forall_codespace_fix
  intro ψ hψ
  have hce := (QuantumInformation.mem_fixedWeightSubspace_iff n w ψ).mp (hS hψ)
  ext x
  by_cases hwt : QuantumInformation.qubitBitWeight x = w
  · have hcard : (Finset.univ.filter fun j : Fin n ↦
        (negOnePowZAll n w).zVec j && xor (x j) ((negOnePowZAll n w).xVec j)).card = w := by
      simpa [negOnePowZAll, QuantumInformation.qubitBitWeight_def] using hwt
    rw [PauliOp.toLinearMap_apply, hcard]
    simp only [negOnePowZAll, Bool.bne_false]
    have hphase : phaseFactor (if Even w then 0 else 2) * (-1 : ℂ) ^ w = 1 := by
      rcases Nat.even_or_odd w with hw | hw
      · simp [hw, hw.neg_one_pow]
      · have hnot : ¬ Even w := Nat.not_even_iff_odd.mpr hw
        simp [hnot, hw.neg_one_pow]
    rw [hphase, one_mul]
  · have h0 : ψ.ofLp (fun j ↦ xor (x j) ((negOnePowZAll n w).xVec j)) = 0 := by
      simpa [negOnePowZAll] using hce x hwt
    rw [PauliOp.toLinearMap_apply, h0, mul_zero]; exact (hce x hwt).symm

theorem even_xyCount_of_mem_normalizer_of_isCECode {n w : ℕ} {S : StabilizerCode n}
    (hS : IsCECode w S) {g : PauliOp n} (hg : g ∈ S.normalizer) :
    Even g.xyCount := by
  rw [← PauliOp.commute_pauliZAll_iff_even_xyCount]
  have hmem := negOnePow_pauliZAll_mem_of_isCECode hS
  rw [StabilizerCode.normalizer, Subgroup.mem_centralizer_iff] at hg
  exact (PauliOp.commute_phasePow_mul_left g _ pauliZAll).mp (hg _ hmem).symm

theorem even_xyCount_of_mem_subgroup_of_isCECode {n w : ℕ} {S : StabilizerCode n}
    (hS : IsCECode w S) {g : PauliOp n} (hg : g ∈ S.subgroup) :
    Even g.xyCount :=
  even_xyCount_of_mem_normalizer_of_isCECode hS (S.subgroup_le_normalizer hg)

end StabilizerAndCECodes

section CSSCodesSection

/-- Scoped `Fintype` instance for binary linear codes over `ZMod 2`. -/
noncomputable scoped instance instFintypeLinearCode {n : ℕ}
    (D : TauCeti.LinearCode (ZMod 2) (Fin n)) : Fintype D :=
  Fintype.ofFinite D

private lemma euclideanDual_eq_iff {n : ℕ} (D₁ D₂ : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    Submodule.euclideanDual D₁ = Submodule.euclideanDual D₂ ↔ D₁ = D₂ :=
  ⟨fun h ↦ by
    rw [← Submodule.euclideanDual_euclideanDual D₁, ← Submodule.euclideanDual_euclideanDual D₂, h],
   fun h ↦ h ▸ rfl⟩

/-- CSS stabilizer code $\mathcal{C}(C_1, C_2)$ with global shift $\mathbf{y}$ and
$C_2 \le C_1$. -/
@[ext]
structure CSSCode (n : ℕ) where
  /-- Outer binary linear block code $C_1 \le \mathbb{F}_2^n$ defining $Z$-type checks. -/
  C₁ : TauCeti.LinearCode (ZMod 2) (Fin n)
  /-- Inner binary linear subcode $C_2 \le C_1$ defining $X$-type stabilizers. -/
  C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)
  /-- Inclusion $C_2 \le C_1$ ensuring commutativity of $X$- and $Z$-type stabilizers. -/
  hsub : C₂ ≤ C₁
  /-- Global binary shift vector $\mathbf{y} \in \mathbb{F}_2^n$ on logical codewords. -/
  shift : Fin n → ZMod 2

/-- Pure-$X$ Pauli operator $X^{\mathbf{a}} \in \mathcal{G}_n$. -/
@[expose] def pauliXVec {n : ℕ} (a : Fin n → ZMod 2) : PauliOp n where
  phase := 0; xVec := zmod2ToBool n a; zVec _ := false

/-- Pure-$Z$ Pauli operator $Z^{\mathbf{h}} \in \mathcal{G}_n$. -/
@[expose] def pauliZVec {n : ℕ} (h : Fin n → ZMod 2) : PauliOp n where
  phase := 0; xVec _ := false; zVec := zmod2ToBool n h

/-- Shifted $Z$-stabilizer operator $(-1)^{\mathbf{h} \cdot \mathbf{y}} Z^{\mathbf{h}}$. -/
@[expose] def shiftedPauliZVec {n : ℕ} (y h : Fin n → ZMod 2) : PauliOp n where
  phase := if h ⬝ᵥ y = 0 then 0 else 2; xVec _ := false; zVec := zmod2ToBool n h

@[simp] lemma pauliXVec_zero (n : ℕ) : pauliXVec (0 : Fin n → ZMod 2) = 1 := by
  ext <;> simp [pauliXVec]

lemma pauliXVec_add {n : ℕ} (a b : Fin n → ZMod 2) :
    pauliXVec (a + b) = pauliXVec a * pauliXVec b := by ext <;> simp [pauliXVec]

@[simp] lemma pauliXVec_inv {n : ℕ} (a : Fin n → ZMod 2) : (pauliXVec a)⁻¹ = pauliXVec a := by
  ext <;> simp [pauliXVec]

@[simp] lemma shiftedPauliZVec_zero {n : ℕ} (y : Fin n → ZMod 2) :
    shiftedPauliZVec y 0 = 1 := by ext <;> simp [shiftedPauliZVec]

lemma shiftedPauliZVec_add {n : ℕ} (y h₁ h₂ : Fin n → ZMod 2) :
    shiftedPauliZVec y (h₁ + h₂) = shiftedPauliZVec y h₁ * shiftedPauliZVec y h₂ := by
  ext
  · simp only [shiftedPauliZVec, mul_phase, add_dotProduct]
    have h0 : (Finset.univ.filter fun _ : Fin n ↦ false = true).card = 0 := by simp
    simp only [Bool.and_false]
    rw [h0]; simp only [Nat.cast_zero, mul_zero, add_zero]
    rcases zmod2_cases (h₁ ⬝ᵥ y) with h1 | h1 <;>
      rcases zmod2_cases (h₂ ⬝ᵥ y) with h2 | h2
    · rw [h1, h2]; decide
    · rw [h1, h2]; decide
    · rw [h1, h2]; decide
    · rw [h1, h2]; decide
  · simp [shiftedPauliZVec]
  · simp [shiftedPauliZVec]

@[simp] lemma shiftedPauliZVec_inv {n : ℕ} (y h : Fin n → ZMod 2) :
    (shiftedPauliZVec y h)⁻¹ = shiftedPauliZVec y h := by
  ext
  · simp only [inv_phase, shiftedPauliZVec]
    have h0 : (Finset.univ.filter fun _ : Fin n ↦ false = true).card = 0 := by simp
    simp only [Bool.and_false]
    rw [h0]; simp only [Nat.cast_zero, mul_zero, add_zero]
    rcases zmod2_cases (h ⬝ᵥ y) with h1 | h1
    · rw [h1]; decide
    · rw [h1]; decide
  · rfl
  · rfl

@[simp] lemma pauliXVec_weight {n : ℕ} (a : Fin n → ZMod 2) :
    (pauliXVec a).weight = hammingNorm a := by simp [PauliOp.weight_def, pauliXVec, hammingNorm]

@[simp] lemma pauliZVec_weight {n : ℕ} (h : Fin n → ZMod 2) :
    (pauliZVec h).weight = hammingNorm h := by simp [PauliOp.weight_def, pauliZVec, hammingNorm]

private lemma sum_ite_zmod2_eq_dotProduct {n : ℕ} (u : Fin n → ZMod 2) (b : Fin n → Bool) :
    (∑ j : Fin n, (if u j ≠ 0 then (1 : ZMod 2) else 0) * (if b j then 1 else 0)) =
      u ⬝ᵥ (zmod2ToBool n).symm b := by
  simp only [dotProduct, zmod2ToBool_symm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases zmod2_cases (u j) with h | h <;> cases b j <;> simp [h]

lemma commute_pauliXVec_shiftedPauliZVec {n : ℕ} (y a h : Fin n → ZMod 2) :
    Commute (pauliXVec a) (shiftedPauliZVec y h) ↔ a ⬝ᵥ h = 0 := by
  have hxv : (pauliXVec a).xVec = zmod2ToBool n a := rfl
  have hzv : (shiftedPauliZVec y h).zVec = zmod2ToBool n h := rfl
  rw [PauliOp.commute_iff, hxv, hzv]
  simp only [pauliXVec, shiftedPauliZVec, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero,
    zmod2ToBool_apply, decide_eq_true_eq]
  have hdot : (∑ j : Fin n,
      (if a j ≠ 0 then (1 : ZMod 2) else 0) * (if h j ≠ 0 then 1 else 0)) = a ⬝ᵥ h := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases zmod2_cases (a j) with h1 | h1 <;> rcases zmod2_cases (h j) with h2 | h2 <;>
      simp [h1, h2]
  rw [hdot]

/-- Stabilizer subgroup of a CSS code `C : CSSCode n`. -/
@[expose] def CSSCode.stabilizerSubgroup {n : ℕ} (C : CSSCode n) : Subgroup (PauliOp n) where
  carrier := { g | ∃ a ∈ C.C₂, ∃ h ∈ Submodule.euclideanDual C.C₁,
    g = pauliXVec a * shiftedPauliZVec C.shift h }
  one_mem' := ⟨0, C.C₂.zero_mem, 0, (Submodule.euclideanDual C.C₁).zero_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, ha₁, h₁, hh₁, rfl⟩ ⟨a₂, ha₂, h₂, hh₂, rfl⟩
    refine ⟨a₁ + a₂, C.C₂.add_mem ha₁ ha₂, h₁ + h₂,
      (Submodule.euclideanDual C.C₁).add_mem hh₁ hh₂, ?_⟩
    have hcomm : Commute (shiftedPauliZVec C.shift h₁) (pauliXVec a₂) :=
      ((commute_pauliXVec_shiftedPauliZVec C.shift a₂ h₁).mpr
        (Submodule.mem_euclideanDual.mp hh₁ a₂ (C.hsub ha₂))).symm
    rw [pauliXVec_add, shiftedPauliZVec_add]
    calc pauliXVec a₁ * shiftedPauliZVec C.shift h₁ * (pauliXVec a₂ * shiftedPauliZVec C.shift h₂)
        = pauliXVec a₁ * (shiftedPauliZVec C.shift h₁ * pauliXVec a₂) *
            shiftedPauliZVec C.shift h₂ := by group
      _ = pauliXVec a₁ * (pauliXVec a₂ * shiftedPauliZVec C.shift h₁) *
            shiftedPauliZVec C.shift h₂ := by rw [hcomm.eq]
      _ = (pauliXVec a₁ * pauliXVec a₂) *
            (shiftedPauliZVec C.shift h₁ * shiftedPauliZVec C.shift h₂) := by group
  inv_mem' := by
    rintro _ ⟨a, ha, h, hh, rfl⟩
    refine ⟨a, ha, h, hh, ?_⟩
    have hcomm : Commute (pauliXVec a) (shiftedPauliZVec C.shift h) :=
      (commute_pauliXVec_shiftedPauliZVec C.shift a h).mpr
        (Submodule.mem_euclideanDual.mp hh a (C.hsub ha))
    rw [mul_inv_rev, pauliXVec_inv, shiftedPauliZVec_inv, hcomm.eq]

theorem CSSCode.stabilizerSubgroup_eq_closure {n : ℕ} (C : CSSCode n) :
    C.stabilizerSubgroup =
      Subgroup.closure
        ({ g | ∃ a ∈ C.C₂, g = pauliXVec a } ∪
          { g | ∃ h ∈ Submodule.euclideanDual C.C₁, g = shiftedPauliZVec C.shift h }) := by
  apply le_antisymm
  · rintro _ ⟨a, ha, h, hh, rfl⟩
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure (Or.inl ⟨a, ha, rfl⟩))
      (Subgroup.subset_closure (Or.inr ⟨h, hh, rfl⟩))
  · rw [Subgroup.closure_le]; rintro g (⟨a, ha, rfl⟩ | ⟨h, hh, rfl⟩)
    · exact ⟨a, ha, 0, (Submodule.euclideanDual C.C₁).zero_mem, by simp⟩
    · exact ⟨0, C.C₂.zero_mem, h, hh, by simp⟩

/-- Stabilizer code associated with a CSS code `C : CSSCode n`. -/
@[expose] def CSSCode.toStabilizerCode {n : ℕ} (C : CSSCode n) : StabilizerCode n where
  subgroup := C.stabilizerSubgroup
  comm := by
    rintro _ ⟨a₁, ha₁, h₁, hh₁, rfl⟩ _ ⟨a₂, ha₂, h₂, hh₂, rfl⟩
    have hc12 : Commute (pauliXVec a₁) (shiftedPauliZVec C.shift h₂) :=
      (commute_pauliXVec_shiftedPauliZVec C.shift a₁ h₂).mpr
        (Submodule.mem_euclideanDual.mp hh₂ a₁ (C.hsub ha₁))
    have hc21 : Commute (shiftedPauliZVec C.shift h₁) (pauliXVec a₂) :=
      ((commute_pauliXVec_shiftedPauliZVec C.shift a₂ h₁).mpr
        (Submodule.mem_euclideanDual.mp hh₁ a₂ (C.hsub ha₂))).symm
    have hcx : Commute (pauliXVec a₁) (pauliXVec a₂) := by
      rw [Commute, SemiconjBy, ← pauliXVec_add, ← pauliXVec_add, add_comm]
    have hcz : Commute (shiftedPauliZVec C.shift h₁) (shiftedPauliZVec C.shift h₂) := by
      rw [Commute, SemiconjBy, ← shiftedPauliZVec_add, ← shiftedPauliZVec_add, add_comm]
    exact (hcx.mul_right hc12).mul_left (hc21.mul_right hcz)
  negOne_notMem := by
    rintro ⟨a, _, h, _, hneg⟩
    have ha0 : a = 0 := (zmod2ToBool n).injective <| by
      ext j
      simpa [pauliXVec, shiftedPauliZVec] using congrArg (fun g : PauliOp n ↦ g.xVec j) hneg
    have hh0 : h = 0 := (zmod2ToBool n).injective <| by
      ext j
      simpa [pauliXVec, shiftedPauliZVec] using congrArg (fun g : PauliOp n ↦ g.zVec j) hneg
    subst ha0 hh0; rw [pauliXVec_zero, shiftedPauliZVec_zero, mul_one] at hneg
    exact negOne_ne_one hneg

lemma CSSCode.mem_toStabilizerCode_iff {n : ℕ} (C : CSSCode n) (g : PauliOp n) :
    g ∈ C.toStabilizerCode.subgroup ↔
      ∃ a ∈ C.C₂, ∃ h ∈ Submodule.euclideanDual C.C₁,
        g = pauliXVec a * shiftedPauliZVec C.shift h := Iff.rfl

private lemma qubitSpace_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → QuantumInformation.QubitSpace n) (b : Fin n → Bool) :
    (∑ i ∈ s, f i).ofLp b = ∑ i ∈ s, (f i).ofLp b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]

/-- Logical computational basis state
$\ket{x}_L = \frac{1}{\sqrt{|C_2|}} \sum_{\mathbf{c} \in C_2}
\ket{\mathbf{y} + \mathbf{x} + \mathbf{c}}$. -/
@[expose] noncomputable def CSSCode.ketLogical {n : ℕ} (C : CSSCode n) (x : Fin n → ZMod 2) :
    QuantumInformation.QubitSpace n :=
  ((Real.sqrt (Nat.card C.C₂ : ℝ))⁻¹ : ℂ) •
    ∑ c : C.C₂, QuantumInformation.ket (zmod2ToBool n (C.shift + x + c.1))

lemma CSSCode.ketLogical_def {n : ℕ} (C : CSSCode n) (x : Fin n → ZMod 2) :
    C.ketLogical x =
      ((Real.sqrt (Nat.card C.C₂ : ℝ))⁻¹ : ℂ) •
        ∑ c : C.C₂, QuantumInformation.ket (zmod2ToBool n (C.shift + x + c.1)) := rfl

lemma CSSCode.ketLogical_eq_of_sub_mem {n : ℕ} (C : CSSCode n) {x₁ x₂ : Fin n → ZMod 2}
    (hx : x₁ - x₂ ∈ C.C₂) : C.ketLogical x₁ = C.ketLogical x₂ := by
  rw [CSSCode.ketLogical_def, CSSCode.ketLogical_def]; congr 1
  let e : C.C₂ ≃ C.C₂ :=
    { toFun := fun c ↦ ⟨(x₁ - x₂) + c.1, C.C₂.add_mem hx c.2⟩
      invFun := fun c ↦ ⟨c.1 - (x₁ - x₂), C.C₂.sub_mem c.2 hx⟩
      left_inv := fun c ↦ Subtype.ext (add_sub_cancel_left (x₁ - x₂) c.1)
      right_inv := fun c ↦ Subtype.ext (add_sub_cancel (x₁ - x₂) c.1) }
  refine Finset.sum_equiv e (fun _ ↦ by simp) fun c _ ↦ ?_
  congr 2; change C.shift + x₁ + c.1 = C.shift + x₂ + (x₁ - x₂ + c.1); abel

/-- Quotient-indexed logical computational basis states on $C_1 / C_2$. -/
@[expose] noncomputable def CSSCode.ketLogicalQuot {n : ℕ} (C : CSSCode n) :
    (C.C₁ ⧸ C.C₂.comap C.C₁.subtype) → QuantumInformation.QubitSpace n :=
  Quotient.lift (fun x : C.C₁ ↦ C.ketLogical x.1) fun x₁ x₂ h ↦
    C.ketLogical_eq_of_sub_mem (by
      have h' : x₁ - x₂ ∈ C.C₂.comap C.C₁.subtype := (Submodule.quotientRel_def _).mp h
      simpa [Submodule.mem_comap] using h')

private lemma CSSCode.ketLogical_apply_of_mem {n : ℕ} (C : CSSCode n) {x v : Fin n → ZMod 2}
    (hv : v - C.shift - x ∈ C.C₂) :
    (C.ketLogical x).ofLp (zmod2ToBool n v) = ((Real.sqrt (Nat.card C.C₂ : ℝ))⁻¹ : ℂ) := by
  rw [CSSCode.ketLogical_def, PiLp.smul_apply, qubitSpace_sum_apply, smul_eq_mul]
  let c₀ : C.C₂ := ⟨v - C.shift - x, hv⟩
  rw [Finset.sum_eq_single c₀]
  · have hadd : C.shift + x + c₀.1 = v := by simp [c₀]
    simp [hadd, mul_comm]
  · intro c _ hc; rw [QuantumInformation.ket_apply, ite_eq_right]; intro heq
    have h1 : C.shift + x + c.1 = v := (zmod2ToBool n).injective heq.symm
    have hadd : (c.1 : Fin n → ZMod 2) = v - C.shift - x := by rw [← h1]; abel
    exact absurd (Subtype.ext hadd) hc
  · intro hbad; exact absurd (Finset.mem_univ c₀) hbad

private lemma CSSCode.ketLogical_apply_of_notMem {n : ℕ} (C : CSSCode n) {x v : Fin n → ZMod 2}
    (hv : v - C.shift - x ∉ C.C₂) :
    (C.ketLogical x).ofLp (zmod2ToBool n v) = 0 := by
  rw [CSSCode.ketLogical_def, PiLp.smul_apply, qubitSpace_sum_apply, smul_eq_mul]
  have hsum0 : (∑ c : C.C₂,
      (QuantumInformation.ket (zmod2ToBool n (C.shift + x + c.1))).ofLp
        (zmod2ToBool n v)) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by
      rw [QuantumInformation.ket_apply, ite_eq_right]; intro heq; apply hv
      have hadd := (zmod2ToBool n).injective heq
      have hsub : v - C.shift - x = c.1 := by rw [hadd]; abel
      rw [hsub]; exact c.2
  rw [hsum0, mul_zero]

private lemma two_mul_nat_zmod4_eq_of_zmod2 {k : ℕ} {x : ZMod 2} (hx : (k : ZMod 2) = x) :
    2 * (k : ZMod 4) = if x = 0 then 0 else 2 := by
  rw [two_mul_nat_zmod4]
  by_cases hk : Even k
  · have hx0 : x = 0 := hx.symm.trans (ZMod.natCast_eq_zero_iff_even.mpr hk)
    rw [ite_eq_left hk, ite_eq_left hx0]
  · have hx1 : x ≠ 0 := fun hx0 ↦ hk (ZMod.natCast_eq_zero_iff_even.mp (hx.trans hx0))
    rw [ite_eq_right hk, ite_eq_right hx1]

private lemma zmod2_dotProduct_pow {n : ℕ} (h v : Fin n → ZMod 2) :
    (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦
      zmod2ToBool n h j && zmod2ToBool n v j).card =
      if h ⬝ᵥ v = 0 then (1 : ℂ) else -1 := by
  have hcard : ((Finset.univ.filter fun j : Fin n ↦
      zmod2ToBool n h j && zmod2ToBool n v j).card : ZMod 2) = h ⬝ᵥ v := by
    rw [Finset.card_filter, Nat.cast_sum]; simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases zmod2_cases (h j) with h1 | h1 <;> rcases zmod2_cases (v j) with h2 | h2 <;>
      simp [h1, h2]
  rw [← phaseFactor_two_mul_nat, two_mul_nat_zmod4_eq_of_zmod2 hcard]
  split_ifs <;> simp

private lemma shiftedPauliZVec_toLinearMap_ket {n : ℕ} (y h v : Fin n → ZMod 2) :
    (shiftedPauliZVec y h).toLinearMap (QuantumInformation.ket (zmod2ToBool n v)) =
      (if h ⬝ᵥ (v - y) = 0 then (1 : ℂ) else -1) •
        QuantumInformation.ket (zmod2ToBool n v) := by
  rw [PauliOp.toLinearMap_ket]
  have hzv : (shiftedPauliZVec y h).zVec = zmod2ToBool n h := rfl
  have hxv : (fun j : Fin n ↦ xor (zmod2ToBool n v j) ((shiftedPauliZVec y h).xVec j)) =
      zmod2ToBool n v := by ext j; simp [shiftedPauliZVec]
  rw [hzv, hxv, zmod2_dotProduct_pow]
  congr 1; simp only [shiftedPauliZVec]
  have hsub : h ⬝ᵥ (v - y) = h ⬝ᵥ v - h ⬝ᵥ y := dotProduct_sub h v y
  rcases zmod2_cases (h ⬝ᵥ v) with h1 | h1 <;>
    rcases zmod2_cases (h ⬝ᵥ y) with h2 | h2 <;> simp [hsub, h1, h2]

theorem CSSCode.ketLogical_mem_codespace {n : ℕ} (C : CSSCode n)
    {x : Fin n → ZMod 2} (hx : x ∈ C.C₁) :
    C.ketLogical x ∈ C.toStabilizerCode.codespace := by
  rintro g ⟨a, ha, h, hh, rfl⟩
  rw [map_mul, mul_apply_eq_comp]
  have hz : (shiftedPauliZVec C.shift h).toLinearMap (C.ketLogical x) = C.ketLogical x := by
    rw [CSSCode.ketLogical_def, map_smul, map_sum]; congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [shiftedPauliZVec_toLinearMap_ket]
    have hxc : C.shift + x + c.1 - C.shift = x + c.1 := by abel
    have horth : h ⬝ᵥ (x + c.1) = 0 :=
      Submodule.mem_euclideanDual'.mp hh (x + c.1) (C.C₁.add_mem hx (C.hsub c.2))
    rw [hxc, horth, ite_eq_left rfl, one_smul]
  rw [hz, CSSCode.ketLogical_def, map_smul, map_sum]; congr 1
  let e : C.C₂ ≃ C.C₂ :=
    { toFun := fun c ↦ ⟨c.1 + a, C.C₂.add_mem c.2 ha⟩
      invFun := fun c ↦ ⟨c.1 - a, C.C₂.sub_mem c.2 ha⟩
      left_inv := fun c ↦ Subtype.ext (add_sub_cancel_right c.1 a)
      right_inv := fun c ↦ Subtype.ext (sub_add_cancel c.1 a) }
  refine Finset.sum_equiv e (fun _ ↦ by simp) fun c _ ↦ ?_
  rw [PauliOp.toLinearMap_ket]
  have h0 : (Finset.univ.filter fun j : Fin n ↦
      (pauliXVec a).zVec j && zmod2ToBool n (C.shift + x + c.1) j).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ↦ by simp [pauliXVec])
  have hp : (pauliXVec a).phase = 0 := rfl
  have hx' : (fun j : Fin n ↦
      xor (zmod2ToBool n (C.shift + x + c.1) j) ((pauliXVec a).xVec j)) =
      zmod2ToBool n (C.shift + x + (e c).1) := by
    ext j
    change xor (zmod2ToBool n (C.shift + x + c.1) j) (zmod2ToBool n a j) =
      zmod2ToBool n (C.shift + x + (c.1 + a)) j
    rw [← (congrFun (zmod2ToBool_add (C.shift + x + c.1) a) j), add_assoc]
  rw [h0, hp, phaseFactor_zero, pow_zero, mul_one, one_smul, hx']

private lemma sqrt_natCard_inv_sq_mul {n : ℕ} (C : CSSCode n) :
    ((Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ)⁻¹) *
      ((Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ)⁻¹ * (Nat.card C.C₂ : ℂ)) = 1 := by
  have hpos : 0 < Nat.card C.C₂ :=
    Nat.card_pos_iff.mpr ⟨⟨0, C.C₂.zero_mem⟩, Finite.of_fintype _⟩
  have hsq : (Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ) * (Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ) =
      (Nat.card C.C₂ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; norm_cast
  calc
    (Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ)⁻¹ * (Nat.card C.C₂ : ℂ))
      = ((Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ) * (Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ))⁻¹ *
          (Nat.card C.C₂ : ℂ) := by rw [mul_inv, mul_assoc]
    _ = (Nat.card C.C₂ : ℂ)⁻¹ * (Nat.card C.C₂ : ℂ) := by rw [hsq]
    _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')

theorem CSSCode.inner_ketLogical_of_sub_mem {n : ℕ} (C : CSSCode n) {x₁ x₂ : Fin n → ZMod 2}
    (hx : x₁ - x₂ ∈ C.C₂) : ⟪C.ketLogical x₁, C.ketLogical x₂⟫_ℂ = 1 := by
  rw [CSSCode.ketLogical_def, inner_smul_left]; simp_rw [sum_inner]
  simp_rw [QuantumInformation.inner_ket_left]
  have hterm : ∀ c : C.C₂,
      (C.ketLogical x₂).ofLp (zmod2ToBool n (C.shift + x₁ + c.1)) =
        ((Real.sqrt (Nat.card C.C₂ : ℝ))⁻¹ : ℂ) := fun c ↦
    C.ketLogical_apply_of_mem (by
      have heq : C.shift + x₁ + c.1 - C.shift - x₂ = (x₁ - x₂) + c.1 := by abel
      rw [heq]; exact C.C₂.add_mem hx c.2)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, map_inv₀, Complex.conj_ofReal]
  rw [mul_comm (Nat.card C.C₂ : ℂ)]
  exact sqrt_natCard_inv_sq_mul C

theorem CSSCode.inner_ketLogical_of_sub_notMem {n : ℕ} (C : CSSCode n) {x₁ x₂ : Fin n → ZMod 2}
    (hx : x₁ - x₂ ∉ C.C₂) : ⟪C.ketLogical x₁, C.ketLogical x₂⟫_ℂ = 0 := by
  rw [CSSCode.ketLogical_def, inner_smul_left]; simp_rw [sum_inner]
  have hterm : ∀ c : C.C₂,
      ⟪QuantumInformation.ket (zmod2ToBool n (C.shift + x₁ + c.1)), C.ketLogical x₂⟫_ℂ = 0 :=
    fun c ↦ by
      rw [QuantumInformation.inner_ket_left]
      exact C.ketLogical_apply_of_notMem (by
        have heq : C.shift + x₁ + c.1 - C.shift - x₂ = (x₁ - x₂) + c.1 := by abel
        rw [heq, C.C₂.add_mem_iff_left c.2]; exact hx)
  simp_rw [hterm, Finset.sum_const_zero, mul_zero]

lemma CSSCode.isNormalizedState_ketLogical {n : ℕ} (C : CSSCode n) (x : Fin n → ZMod 2) :
    QuantumInformation.IsNormalizedState (C.ketLogical x) := by
  rw [QuantumInformation.isNormalizedState_iff, norm_eq_sqrt_re_inner (𝕜 := ℂ),
    C.inner_ketLogical_of_sub_mem (by simp)]
  simp

theorem CSSCode.orthonormal_ketLogicalQuot {n : ℕ} (C : CSSCode n) :
    Orthonormal ℂ C.ketLogicalQuot := by
  refine ⟨fun j ↦ ?_, fun j₁ j₂ hij ↦ ?_⟩
  · induction j using Quotient.inductionOn with
    | h x =>
      exact (QuantumInformation.isNormalizedState_iff _).mp (C.isNormalizedState_ketLogical x.1)
  · induction j₁ using Quotient.inductionOn with
    | h x₁ =>
      induction j₂ using Quotient.inductionOn with
      | h x₂ =>
        apply C.inner_ketLogical_of_sub_notMem
        intro hmem; apply hij
        exact Quotient.sound ((Submodule.quotientRel_def _).mpr hmem)

private lemma CSSCode.vanish_outside_C1 {n : ℕ} (C : CSSCode n)
    {ψ : QuantumInformation.QubitSpace n} (hψ : ψ ∈ C.toStabilizerCode.codespace)
    {v : Fin n → ZMod 2} (hv : v - C.shift ∉ C.C₁) :
    ψ.ofLp (zmod2ToBool n v) = 0 := by
  have hnot : ¬ ∀ h ∈ Submodule.euclideanDual C.C₁, h ⬝ᵥ (v - C.shift) = 0 := by
    intro hall; apply hv
    rw [← Submodule.euclideanDual_euclideanDual C.C₁, Submodule.mem_euclideanDual]
    exact hall
  push Not at hnot
  obtain ⟨h, hh, hdot⟩ := hnot
  have hstab := hψ (shiftedPauliZVec C.shift h)
    ((C.mem_toStabilizerCode_iff _).mpr ⟨0, C.C₂.zero_mem, h, hh, by simp⟩)
  have hcoord := congrArg (fun φ : QuantumInformation.QubitSpace n ↦
    φ.ofLp (zmod2ToBool n v)) hstab
  have hsub : h ⬝ᵥ (v - C.shift) = h ⬝ᵥ v - h ⬝ᵥ C.shift := dotProduct_sub h v C.shift
  have hxv : (shiftedPauliZVec C.shift h).xVec = fun _ ↦ false := rfl
  have hzv : (shiftedPauliZVec C.shift h).zVec = zmod2ToBool n h := rfl
  have hpv : (shiftedPauliZVec C.shift h).phase = if h ⬝ᵥ C.shift = 0 then 0 else 2 := rfl
  rw [PauliOp.toLinearMap_apply, hxv, hzv, hpv] at hcoord
  simp only [Bool.bne_false] at hcoord
  rw [zmod2_dotProduct_pow, apply_ite phaseFactor, phaseFactor_zero, phaseFactor_two] at hcoord
  have hneg : ((if h ⬝ᵥ C.shift = 0 then (1 : ℂ) else -1) *
      if h ⬝ᵥ v = 0 then (1 : ℂ) else -1) = -1 := by
    rcases zmod2_cases (h ⬝ᵥ v) with h1 | h1 <;>
      rcases zmod2_cases (h ⬝ᵥ C.shift) with h2 | h2 <;> simp [hsub, h1, h2] at hdot ⊢
  have heq_neg : -ψ.ofLp (zmod2ToBool n v) = ψ.ofLp (zmod2ToBool n v) := by
    calc -ψ.ofLp (zmod2ToBool n v) = (-1 : ℂ) * ψ.ofLp (zmod2ToBool n v) := by ring
      _ = ((if h ⬝ᵥ C.shift = 0 then (1 : ℂ) else -1) *
            if h ⬝ᵥ v = 0 then (1 : ℂ) else -1) * ψ.ofLp (zmod2ToBool n v) := by rw [hneg]
      _ = ψ.ofLp (zmod2ToBool n v) := hcoord
  have h2 : (2 : ℂ) * ψ.ofLp (zmod2ToBool n v) = 0 := by linear_combination -heq_neg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem CSSCode.codespace_toStabilizerCode_eq_span {n : ℕ} (C : CSSCode n) :
    C.toStabilizerCode.codespace = Submodule.span ℂ (Set.range C.ketLogicalQuot) := by
  apply le_antisymm
  · intro ψ hψ
    have hcoset : ∀ x : Fin n → ZMod 2, ∀ c : C.C₂,
        ψ.ofLp (zmod2ToBool n (C.shift + x + c.1)) = ψ.ofLp (zmod2ToBool n (C.shift + x)) := by
      intro x c
      have hstab := hψ (pauliXVec c.1)
        ((C.mem_toStabilizerCode_iff _).mpr ⟨c.1, c.2, 0,
          (Submodule.euclideanDual C.C₁).zero_mem, by simp⟩)
      have hcoord := congrArg (fun φ : QuantumInformation.QubitSpace n ↦
        φ.ofLp (zmod2ToBool n (C.shift + x))) hstab
      have h0 : (Finset.univ.filter fun j : Fin n ↦
          (pauliXVec c.1).zVec j && xor (zmod2ToBool n (C.shift + x) j)
            ((pauliXVec c.1).xVec j)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ↦ by simp [pauliXVec])
      have hp : (pauliXVec c.1).phase = 0 := rfl
      have hx' : (fun j : Fin n ↦
          xor (zmod2ToBool n (C.shift + x) j) ((pauliXVec c.1).xVec j)) =
          zmod2ToBool n (C.shift + x + c.1) := by
        ext j; exact (congrFun (zmod2ToBool_add (C.shift + x) c.1) j).symm
      rw [PauliOp.toLinearMap_apply, h0, hp, phaseFactor_zero, pow_zero, mul_one, one_mul,
        hx'] at hcoord
      exact hcoord
    have hinner : ∀ x : Fin n → ZMod 2,
        ⟪C.ketLogical x, ψ⟫_ℂ =
          (Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ) * ψ.ofLp (zmod2ToBool n (C.shift + x)) := by
      intro x; rw [CSSCode.ketLogical_def, inner_smul_left]; simp_rw [sum_inner]
      simp_rw [QuantumInformation.inner_ket_left, hcoset, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Nat.card_eq_fintype_card, map_inv₀, Complex.conj_ofReal]
      have hpos : 0 < Nat.card C.C₂ :=
        Nat.card_pos_iff.mpr ⟨⟨0, C.C₂.zero_mem⟩, Finite.of_fintype _⟩
      have hsqrt : (Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hpos))
      have hsq : (Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ) * (Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ) =
          (Nat.card C.C₂ : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; norm_cast
      calc
        (Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ)⁻¹ *
            ((Nat.card C.C₂ : ℂ) * ψ.ofLp (zmod2ToBool n (C.shift + x)))
          = (Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ) * (Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ)) *
              ψ.ofLp (zmod2ToBool n (C.shift + x)) := by rw [hsq]; ring
        _ = (Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ) * ψ.ofLp (zmod2ToBool n (C.shift + x)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]
    have hrecon : ψ = ∑ j : C.C₁ ⧸ C.C₂.comap C.C₁.subtype,
        ⟪C.ketLogicalQuot j, ψ⟫_ℂ • C.ketLogicalQuot j := by
      classical
      ext b; obtain ⟨v, rfl⟩ := (zmod2ToBool n).surjective b
      rw [qubitSpace_sum_apply]; simp_rw [PiLp.smul_apply, smul_eq_mul]
      by_cases hv : v - C.shift ∈ C.C₁
      · let x₀ : C.C₁ := ⟨v - C.shift, hv⟩
        let j₀ : C.C₁ ⧸ C.C₂.comap C.C₁.subtype := Quotient.mk _ x₀
        rw [Finset.sum_eq_single j₀]
        · change ψ.ofLp (zmod2ToBool n v) =
            ⟪C.ketLogical x₀.1, ψ⟫_ℂ * (C.ketLogical x₀.1).ofLp (zmod2ToBool n v)
          have hsub0 : v - C.shift - x₀.1 ∈ C.C₂ := by simp [x₀, C.C₂.zero_mem]
          rw [hinner x₀.1, C.ketLogical_apply_of_mem hsub0]
          have hx₀ : C.shift + x₀.1 = v := by simp [x₀]
          rw [hx₀]
          have hpos : 0 < Nat.card C.C₂ :=
            Nat.card_pos_iff.mpr ⟨⟨0, C.C₂.zero_mem⟩, Finite.of_fintype _⟩
          have hsqrt : (Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hpos))
          rw [mul_comm (Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ), mul_assoc,
            mul_inv_cancel₀ hsqrt, mul_one]
        · intro j _ hj; induction j using Quotient.inductionOn with
          | h x =>
            change ⟪C.ketLogical x.1, ψ⟫_ℂ * (C.ketLogical x.1).ofLp (zmod2ToBool n v) = 0
            have hnot : v - C.shift - x.1 ∉ C.C₂ := fun hmem ↦ hj <| by
              have hdiff : (x.1 : Fin n → ZMod 2) - x₀.1 = -(v - C.shift - x.1) := by
                dsimp [x₀]; abel
              have hmem' : x - x₀ ∈ C.C₂.comap C.C₁.subtype := by
                change (x.1 : Fin n → ZMod 2) - x₀.1 ∈ C.C₂
                rw [hdiff]; exact C.C₂.neg_mem hmem
              exact Quotient.sound ((Submodule.quotientRel_def _).mpr hmem')
            rw [C.ketLogical_apply_of_notMem hnot, mul_zero]
        · intro hbad; exact absurd (Finset.mem_univ j₀) hbad
      · rw [C.vanish_outside_C1 hψ hv]; symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        induction j using Quotient.inductionOn with
        | h x =>
          change ⟪C.ketLogical x.1, ψ⟫_ℂ * (C.ketLogical x.1).ofLp (zmod2ToBool n v) = 0
          have hnot : v - C.shift - x.1 ∉ C.C₂ := fun hmem ↦ hv <| by
            have hsum1 : v - C.shift = x.1 + (v - C.shift - x.1) := by abel
            rw [hsum1]; exact C.C₁.add_mem x.2 (C.hsub hmem)
          rw [C.ketLogical_apply_of_notMem hnot, mul_zero]
    rw [hrecon]; exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    induction j using Quotient.inductionOn with
    | h x => exact C.ketLogical_mem_codespace x.2

/-- CSS $X$-distance $d_X(\mathcal{C})$. -/
@[expose] noncomputable def CSSCode.cssXDistance {n : ℕ} (C : CSSCode n) : ℕ :=
  sInf { d | ∃ x ∈ C.C₁, x ∉ C.C₂ ∧ hammingNorm x = d }

/-- CSS $Z$-distance $d_Z(\mathcal{C})$. -/
@[expose] noncomputable def CSSCode.cssZDistance {n : ℕ} (C : CSSCode n) : ℕ :=
  sInf { d | ∃ z ∈ Submodule.euclideanDual C.C₂,
    z ∉ Submodule.euclideanDual C.C₁ ∧ hammingNorm z = d }

/-- CSS minimum distance $d(\mathcal{C}) = \min \{d_X(\mathcal{C}), d_Z(\mathcal{C})\}$. -/
@[expose] noncomputable def CSSCode.cssDistance {n : ℕ} (C : CSSCode n) : ℕ :=
  min C.cssXDistance C.cssZDistance

lemma CSSCode.cssDistance_def {n : ℕ} (C : CSSCode n) :
    C.cssDistance = min C.cssXDistance C.cssZDistance := rfl

private lemma CSSCode.mem_normalizer_iff {n : ℕ} (C : CSSCode n) (g : PauliOp n) :
    g ∈ C.toStabilizerCode.normalizer ↔
      (zmod2ToBool n).symm g.xVec ∈ C.C₁ ∧
        (zmod2ToBool n).symm g.zVec ∈ Submodule.euclideanDual C.C₂ := by
  rw [StabilizerCode.normalizer, Subgroup.mem_centralizer_iff]
  have hdot_left : ∀ (u : Fin n → ZMod 2) (b : Fin n → Bool),
      (∑ j : Fin n, (if zmod2ToBool n u j then (1 : ZMod 2) else 0) * (if b j then 1 else 0)) =
        u ⬝ᵥ (zmod2ToBool n).symm b := fun u b ↦ by
    simpa [zmod2ToBool_apply] using sum_ite_zmod2_eq_dotProduct u b
  have hdot_right : ∀ (b : Fin n → Bool) (u : Fin n → ZMod 2),
      (∑ j : Fin n, (if b j then (1 : ZMod 2) else 0) * (if zmod2ToBool n u j then 1 else 0)) =
        u ⬝ᵥ (zmod2ToBool n).symm b := fun b u ↦ by
    simp_rw [mul_comm (if b _ then (1 : ZMod 2) else 0)]; exact hdot_left u b
  constructor
  · intro hg; refine ⟨?_, ?_⟩
    · rw [← Submodule.euclideanDual_euclideanDual C.C₁, Submodule.mem_euclideanDual]
      intro h hh
      have hcomm : Commute g (shiftedPauliZVec C.shift h) :=
        (hg (shiftedPauliZVec C.shift h)
          ((C.mem_toStabilizerCode_iff _).mpr ⟨0, C.C₂.zero_mem, h, hh, by simp⟩)).symm
      have hxv : (shiftedPauliZVec C.shift h).xVec = fun _ ↦ false := rfl
      have hzv : (shiftedPauliZVec C.shift h).zVec = zmod2ToBool n h := rfl
      rw [PauliOp.commute_iff, hxv, hzv] at hcomm
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hcomm
      rw [hdot_right] at hcomm; exact hcomm
    · rw [Submodule.mem_euclideanDual]; intro a ha
      have hcomm : Commute g (pauliXVec a) :=
        (hg (pauliXVec a) ((C.mem_toStabilizerCode_iff _).mpr
          ⟨a, ha, 0, (Submodule.euclideanDual C.C₁).zero_mem, by simp⟩)).symm
      have hxv : (pauliXVec a).xVec = zmod2ToBool n a := rfl
      have hzv : (pauliXVec a).zVec = fun _ ↦ false := rfl
      rw [PauliOp.commute_iff, hxv, hzv] at hcomm
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add] at hcomm
      rw [hdot_right] at hcomm; exact hcomm
  · rintro ⟨hx, hz⟩ _ ⟨a, ha, h, hh, rfl⟩
    have hca : Commute (pauliXVec a) g := by
      have hxv : (pauliXVec a).xVec = zmod2ToBool n a := rfl
      have hzv : (pauliXVec a).zVec = fun _ ↦ false := rfl
      rw [PauliOp.commute_iff, hxv, hzv]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
      rw [hdot_left]; exact Submodule.mem_euclideanDual.mp hz a ha
    have hch : Commute (shiftedPauliZVec C.shift h) g := by
      have hxv : (shiftedPauliZVec C.shift h).xVec = fun _ ↦ false := rfl
      have hzv : (shiftedPauliZVec C.shift h).zVec = zmod2ToBool n h := rfl
      rw [PauliOp.commute_iff, hxv, hzv]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
      rw [hdot_left]
      rw [← Submodule.euclideanDual_euclideanDual C.C₁] at hx
      exact Submodule.mem_euclideanDual.mp hx h hh
    exact hca.mul_left hch

private lemma CSSCode.exists_phasePow_mul_mem_iff {n : ℕ} (C : CSSCode n) (g : PauliOp n) :
    (∃ α : ZMod 4, phasePow α * g ∈ C.toStabilizerCode.subgroup) ↔
      (zmod2ToBool n).symm g.xVec ∈ C.C₂ ∧
        (zmod2ToBool n).symm g.zVec ∈ Submodule.euclideanDual C.C₁ := by
  constructor
  · rintro ⟨α, a, ha, h, hh, hmul⟩
    have hx : (zmod2ToBool n).symm g.xVec = a := (zmod2ToBool n).injective <| by
      ext j
      simpa [pauliXVec, shiftedPauliZVec] using congrArg (fun op : PauliOp n ↦ op.xVec j) hmul
    have hz : (zmod2ToBool n).symm g.zVec = h := (zmod2ToBool n).injective <| by
      ext j
      simpa [pauliXVec, shiftedPauliZVec] using congrArg (fun op : PauliOp n ↦ op.zVec j) hmul
    exact ⟨hx ▸ ha, hz ▸ hh⟩
  · rintro ⟨hx, hz⟩
    let a := (zmod2ToBool n).symm g.xVec
    let h := (zmod2ToBool n).symm g.zVec
    let s := pauliXVec a * shiftedPauliZVec C.shift h
    refine ⟨s.phase - g.phase, a, hx, h, hz, ?_⟩
    ext <;> simp [s, a, h, pauliXVec, shiftedPauliZVec]

private lemma CSSCode.pauliXVec_logical_mem {n : ℕ} (C : CSSCode n)
    {x : Fin n → ZMod 2} (hx1 : x ∈ C.C₁) (hx2 : x ∉ C.C₂) :
    hammingNorm x ∈ { d | ∃ g ∈ C.toStabilizerCode.normalizer,
      (∀ α : ZMod 4, phasePow α * g ∉ C.toStabilizerCode.subgroup) ∧ g.weight = d } := by
  have hx' : (zmod2ToBool n).symm (pauliXVec x).xVec ∈ C.C₁ := by
    rw [pauliXVec, Equiv.symm_apply_apply]; exact hx1
  have hz' : (zmod2ToBool n).symm (pauliXVec x).zVec ∈ Submodule.euclideanDual C.C₂ := by
    have h0 : (zmod2ToBool n).symm (pauliXVec x).zVec = 0 := by ext j; simp [pauliXVec]
    rw [h0]; exact (Submodule.euclideanDual C.C₂).zero_mem
  refine ⟨pauliXVec x, (C.mem_normalizer_iff _).mpr ⟨hx', hz'⟩, fun α hmem ↦ ?_,
    pauliXVec_weight x⟩
  have hx2' := ((C.exists_phasePow_mul_mem_iff _).mp ⟨α, hmem⟩).1
  rw [pauliXVec, Equiv.symm_apply_apply] at hx2'; exact hx2 hx2'

private lemma CSSCode.pauliZVec_logical_mem {n : ℕ} (C : CSSCode n)
    {z : Fin n → ZMod 2} (hz2 : z ∈ Submodule.euclideanDual C.C₂)
    (hz1 : z ∉ Submodule.euclideanDual C.C₁) :
    hammingNorm z ∈ { d | ∃ g ∈ C.toStabilizerCode.normalizer,
      (∀ α : ZMod 4, phasePow α * g ∉ C.toStabilizerCode.subgroup) ∧ g.weight = d } := by
  have hx' : (zmod2ToBool n).symm (pauliZVec z).xVec ∈ C.C₁ := by
    have h0 : (zmod2ToBool n).symm (pauliZVec z).xVec = 0 := by ext j; simp [pauliZVec]
    rw [h0]; exact C.C₁.zero_mem
  have hz' : (zmod2ToBool n).symm (pauliZVec z).zVec ∈ Submodule.euclideanDual C.C₂ := by
    rw [pauliZVec, Equiv.symm_apply_apply]; exact hz2
  refine ⟨pauliZVec z, (C.mem_normalizer_iff _).mpr ⟨hx', hz'⟩, fun α hmem ↦ ?_,
    pauliZVec_weight z⟩
  have hz1' := ((C.exists_phasePow_mul_mem_iff _).mp ⟨α, hmem⟩).2
  rw [pauliZVec, Equiv.symm_apply_apply] at hz1'; exact hz1 hz1'

theorem CSSCode.stabilizerDistance_toStabilizerCode {n : ℕ} (C : CSSCode n) :
    C.toStabilizerCode.stabilizerDistance = C.cssDistance := by
  rw [StabilizerCode.stabilizerDistance_def, CSSCode.cssDistance_def]
  by_cases heq : C.C₂ = C.C₁
  · have hA : { d | ∃ g ∈ C.toStabilizerCode.normalizer,
        (∀ α : ZMod 4, phasePow α * g ∉ C.toStabilizerCode.subgroup) ∧ g.weight = d } = ∅ := by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro g hg hnot _; rw [C.mem_normalizer_iff] at hg
      have hg2 : (zmod2ToBool n).symm g.xVec ∈ C.C₂ ∧
          (zmod2ToBool n).symm g.zVec ∈ Submodule.euclideanDual C.C₁ := ⟨heq ▸ hg.1, heq ▸ hg.2⟩
      obtain ⟨α, hmem⟩ := (C.exists_phasePow_mul_mem_iff g).mpr hg2; exact hnot α hmem
    have hX0 : C.cssXDistance = 0 := by
      have hS : { d | ∃ x ∈ C.C₁, x ∉ C.C₂ ∧ hammingNorm x = d } = ∅ := by
        ext d
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro x hx1 hx2 _; exact hx2 (heq ▸ hx1)
      rw [CSSCode.cssXDistance, hS, Nat.sInf_empty]
    have hZ0 : C.cssZDistance = 0 := by
      have hS : { d | ∃ z ∈ Submodule.euclideanDual C.C₂,
          z ∉ Submodule.euclideanDual C.C₁ ∧ hammingNorm z = d } = ∅ := by
        ext d
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro z hz2 hz1 _; exact hz1 (heq ▸ hz2)
      rw [CSSCode.cssZDistance, hS, Nat.sInf_empty]
    rw [hA, Nat.sInf_empty, hX0, hZ0, min_self]
  · have hdual_le : Submodule.euclideanDual C.C₁ ≤ Submodule.euclideanDual C.C₂ := fun z hz ↦
      Submodule.mem_euclideanDual.mpr fun x hx ↦ Submodule.mem_euclideanDual.mp hz x (C.hsub hx)
    have hXne : ∃ x ∈ C.C₁, x ∉ C.C₂ := by
      by_contra hno; apply heq; apply le_antisymm C.hsub
      intro x hx; by_contra hx2; exact hno ⟨x, hx, hx2⟩
    have hZne : ∃ z ∈ Submodule.euclideanDual C.C₂, z ∉ Submodule.euclideanDual C.C₁ := by
      by_contra hno; apply heq; rw [← euclideanDual_eq_iff]; apply le_antisymm _ hdual_le
      intro z hz; by_contra hz1; exact hno ⟨z, hz, hz1⟩
    obtain ⟨x₀, hx₀1, hx₀2⟩ := hXne
    obtain ⟨z₀, hz₀2, hz₀1⟩ := hZne
    have hneX : { d | ∃ x ∈ C.C₁, x ∉ C.C₂ ∧ hammingNorm x = d }.Nonempty :=
      ⟨hammingNorm x₀, x₀, hx₀1, hx₀2, rfl⟩
    have hneZ : { d | ∃ z ∈ Submodule.euclideanDual C.C₂,
        z ∉ Submodule.euclideanDual C.C₁ ∧ hammingNorm z = d }.Nonempty :=
      ⟨hammingNorm z₀, z₀, hz₀2, hz₀1, rfl⟩
    have hAX : C.toStabilizerCode.stabilizerDistance ≤ C.cssXDistance :=
      le_csInf hneX fun d hmem ↦ by
        rcases hmem with ⟨x, hx1, hx2, rfl⟩; exact Nat.sInf_le (C.pauliXVec_logical_mem hx1 hx2)
    have hAZ : C.toStabilizerCode.stabilizerDistance ≤ C.cssZDistance :=
      le_csInf hneZ fun d hmem ↦ by
        rcases hmem with ⟨z, hz2, hz1, rfl⟩; exact Nat.sInf_le (C.pauliZVec_logical_mem hz2 hz1)
    apply le_antisymm (le_min hAX hAZ)
    refine le_csInf ⟨hammingNorm x₀, C.pauliXVec_logical_mem hx₀1 hx₀2⟩ ?_
    rintro d ⟨g, hg, hnot, rfl⟩
    rw [C.mem_normalizer_iff] at hg
    by_cases hx2 : (zmod2ToBool n).symm g.xVec ∈ C.C₂
    · have hz1 : (zmod2ToBool n).symm g.zVec ∉ Submodule.euclideanDual C.C₁ := fun hz1 ↦ by
        obtain ⟨α, hmem⟩ := (C.exists_phasePow_mul_mem_iff g).mpr ⟨hx2, hz1⟩; exact hnot α hmem
      have hle : C.cssZDistance ≤ hammingNorm ((zmod2ToBool n).symm g.zVec) :=
        Nat.sInf_le ⟨_, hg.2, hz1, rfl⟩
      have hw : hammingNorm ((zmod2ToBool n).symm g.zVec) ≤ g.weight := by
        rw [← qubitBitWeight_zmod2ToBool, Equiv.apply_symm_apply,
          QuantumInformation.qubitBitWeight_def, PauliOp.weight_def]
        exact Finset.card_le_card fun i hi ↦ by
          simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by simp [hi.2]⟩
      exact (min_le_right _ _).trans (hle.trans hw)
    · have hle : C.cssXDistance ≤ hammingNorm ((zmod2ToBool n).symm g.xVec) :=
        Nat.sInf_le ⟨_, hg.1, hx2, rfl⟩
      have hw : hammingNorm ((zmod2ToBool n).symm g.xVec) ≤ g.weight := by
        rw [← qubitBitWeight_zmod2ToBool, Equiv.apply_symm_apply,
          QuantumInformation.qubitBitWeight_def, PauliOp.weight_def]
        exact Finset.card_le_card fun i hi ↦ by
          simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by simp [hi.2]⟩
      exact (min_le_left _ _).trans (hle.trans hw)

theorem CSSCode.le_cssDistance_of_lt {n : ℕ} {C : CSSCode n} (hlt : C.C₂ < C.C₁) :
    min (Set.hammingMinDist (C.C₁ : Set (Fin n → ZMod 2)))
        (Set.hammingMinDist (Submodule.euclideanDual C.C₂ : Set (Fin n → ZMod 2))) ≤
      C.cssDistance := by
  obtain ⟨x₀, hx₀1, hx₀2⟩ := IsConcreteLE.exists_of_lt hlt
  have hdual_le : Submodule.euclideanDual C.C₁ ≤ Submodule.euclideanDual C.C₂ := fun z hz ↦
    Submodule.mem_euclideanDual.mpr fun x hx ↦ Submodule.mem_euclideanDual.mp hz x (C.hsub hx)
  have hdual_lt : Submodule.euclideanDual C.C₁ < Submodule.euclideanDual C.C₂ :=
    lt_of_le_of_ne hdual_le fun heq ↦ hlt.ne ((euclideanDual_eq_iff _ _).mp heq.symm)
  obtain ⟨z₀, hz₀2, hz₀1⟩ := IsConcreteLE.exists_of_lt hdual_lt
  have hneX : { d | ∃ x ∈ C.C₁, x ∉ C.C₂ ∧ hammingNorm x = d }.Nonempty :=
    ⟨hammingNorm x₀, x₀, hx₀1, hx₀2, rfl⟩
  have hneZ : { d | ∃ z ∈ Submodule.euclideanDual C.C₂,
      z ∉ Submodule.euclideanDual C.C₁ ∧ hammingNorm z = d }.Nonempty :=
    ⟨hammingNorm z₀, z₀, hz₀2, hz₀1, rfl⟩
  have hx : Set.hammingMinDist (C.C₁ : Set (Fin n → ZMod 2)) ≤ C.cssXDistance :=
    le_csInf hneX fun d hmem ↦ by
      rcases hmem with ⟨x, hx1, hx2, rfl⟩
      exact Set.hammingMinDist_le_hammingNorm C.C₁.zero_mem hx1 (fun h ↦ hx2 (h ▸ C.C₂.zero_mem))
  have hz : Set.hammingMinDist (Submodule.euclideanDual C.C₂ : Set (Fin n → ZMod 2)) ≤
      C.cssZDistance :=
    le_csInf hneZ fun d hmem ↦ by
      rcases hmem with ⟨z, hz2, hz1, rfl⟩
      exact Set.hammingMinDist_le_hammingNorm (Submodule.euclideanDual C.C₂).zero_mem hz2
        (fun h ↦ hz1 (h ▸ (Submodule.euclideanDual C.C₁).zero_mem))
  exact min_le_min hx hz

/-- Predicate asserting that a CSS code `C` is a $w$-constant-excitation ($w$-CE) CSS code. -/
@[expose] def IsCECSSCode {n : ℕ} (w : ℕ) (C : CSSCode n) : Prop := IsCECode w C.toStabilizerCode

lemma isCECSSCode_def {n : ℕ} (w : ℕ) (C : CSSCode n) :
    IsCECSSCode w C ↔ IsCECode w C.toStabilizerCode := Iff.rfl

theorem isCECSSCode_iff {n : ℕ} (w : ℕ) (C : CSSCode n) :
    IsCECSSCode w C ↔ ∀ x ∈ C.C₁, hammingNorm (C.shift + x) = w := by
  constructor
  · intro hCE x hx
    have hce := (QuantumInformation.mem_fixedWeightSubspace_iff n w (C.ketLogical x)).mp
      (hCE (C.ketLogical_mem_codespace hx))
    by_contra hne
    have hamp := hce (zmod2ToBool n (C.shift + x))
      (by rw [qubitBitWeight_zmod2ToBool]; exact hne)
    have hsub0 : C.shift + x - C.shift - x ∈ C.C₂ := by simp [C.C₂.zero_mem]
    rw [C.ketLogical_apply_of_mem hsub0] at hamp
    have hpos : 0 < Nat.card C.C₂ :=
      Nat.card_pos_iff.mpr ⟨⟨0, C.C₂.zero_mem⟩, Finite.of_fintype _⟩
    have hsqrt : (Real.sqrt (Nat.card C.C₂ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hpos))
    exact inv_ne_zero hsqrt hamp
  · intro hwt ψ hψ
    rw [QuantumInformation.mem_fixedWeightSubspace_iff]
    intro b hb
    obtain ⟨v, rfl⟩ := (zmod2ToBool n).surjective b
    apply C.vanish_outside_C1 hψ; intro hv
    have hsame := hwt (v - C.shift) hv
    have hsub : C.shift + (v - C.shift) = v := by abel
    rw [hsub, ← qubitBitWeight_zmod2ToBool] at hsame; exact hb hsame

end CSSCodesSection

end Papers.arxiv_2507_10395
