module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amolak Ratan Kalra, Pulkit Sinha,
   "Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones", arXiv:2503.04101,
   https://arxiv.org/abs/2503.04101, DOI: https://doi.org/10.22331/q-2026-07-29-2179. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04101.BarnesWall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimal Vectors of `BW_n`, Stabilizer Fidelity Attainment, and `F(|H⟩^{⊗ n})`

This module proves:
- The minimal-vector characterization `norm_eq_one_iff_isStabilizerStateUpToPhase`
  (`main.tex:409-411`): a vector `v ∈ BW_n` has unit norm iff it is a stabilizer state up to phase.
- Attainment and positivity of stabilizer fidelity
  (`exists_isStabilizerState_pureFidelity_eq_stabilizerFidelity`, `stabilizerFidelity_pos`).
- Exact magic-state stabilizer fidelity `stabilizerFidelity_ketHPow` (`main.tex:313-315`):
  `F(|H⟩^{⊗ n}) = cos^{2n}(π/8)`.
-/

public section

namespace Papers.arxiv_2503_04101

open Cslib.Quantum Matrix Finset
open scoped ComplexOrder

/-! ### Minimal Vectors of `BW_n` (`main.tex:409-411`) -/

private theorem isStabilizerStateUpToPhase_one_qubit_phase {ζ : ℂ}
    (hζ : ζ = 1 ∨ ζ = -1 ∨ ζ = Complex.I ∨ ζ = -Complex.I) :
    IsStabilizerStateUpToPhase
      (WithLp.toLp 2 fun x : Fin 1 → Bool ↦
        (1 + Complex.I)⁻¹ * if x 0 then ζ else 1) := by
  let e0 : Fin 1 ↪ Fin 1 := Function.Embedding.refl _
  let ω : ℂ := Complex.exp (Complex.I * (Real.pi / 4))
  have hω : ‖ω‖ = 1 := by
    dsimp only [ω]
    rw [show Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hω_mul : ω * (1 + Complex.I)⁻¹ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have hexp : ω = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I) := by
      have h1 : ω = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp only [ω]
        rw [show Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hhalf : (Real.sqrt 2 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
        have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [h2]; linarith
      rw [h1, hhalf]; ring
    rw [hexp, mul_assoc, mul_inv_cancel₀ one_add_I_ne_zero, mul_one]
  have hbase : IsStabilizerState (unitaryEquiv (place e0 gateH) (ketZero 1)) :=
    (isStabilizerState_ketZero 1).clifford_apply (place_gateH_mem_cliffordGroup e0)
  have hS1 : IsStabilizerState (unitaryEquiv (place e0 gateS)
      (unitaryEquiv (place e0 gateH) (ketZero 1))) :=
    hbase.clifford_apply (place_gateS_mem_cliffordGroup e0)
  have hS2 : IsStabilizerState (unitaryEquiv (place e0 gateS)
      (unitaryEquiv (place e0 gateS) (unitaryEquiv (place e0 gateH) (ketZero 1)))) :=
    hS1.clifford_apply (place_gateS_mem_cliffordGroup e0)
  have hS3 : IsStabilizerState (unitaryEquiv (place e0 gateS)
      (unitaryEquiv (place e0 gateS)
        (unitaryEquiv (place e0 gateS) (unitaryEquiv (place e0 gateH) (ketZero 1))))) :=
    hS2.clifford_apply (place_gateS_mem_cliffordGroup e0)
  have hH_app (x : Fin 1 → Bool) :
      (unitaryEquiv (place e0 gateH) (ketZero 1)).ofLp x = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [unitaryEquiv_place_gateH]
    have hft : (fun _ : Fin 1 ↦ true) ≠ fun _ : Fin 1 ↦ false := fun h ↦ by
      have := congrFun h 0; simp at this
    have h0 : Function.update x (e0 0) false = fun _ ↦ false := by
      funext i; rw [Fin.eq_zero i]; simp [e0]
    have h1 : Function.update x (e0 0) true = fun _ ↦ true := by
      funext i; rw [Fin.eq_zero i]; simp [e0]
    rw [h0, h1, ketZero_eq_ket, ket_apply, ket_apply, ite_eq_left rfl, ite_eq_right hft]
    simp
  rw [isStabilizerStateUpToPhase_iff]
  refine ⟨ω, hω, ?_⟩
  rcases hζ with rfl | rfl | rfl | rfl
  · convert hbase using 1
    ext x; rw [PiLp.smul_apply, smul_eq_mul, hH_app x]; simp [hω_mul]
  · convert hS2 using 1
    ext x
    rw [unitaryEquiv_place_gateS, unitaryEquiv_place_gateS, hH_app x, PiLp.smul_apply, smul_eq_mul]
    cases hx : x 0
    · simp [e0, hx, ← hω_mul]
    · simp only [e0, Function.Embedding.refl_apply, hx, ↓reduceIte, ← hω_mul]
      linear_combination -(ω * (1 + Complex.I)⁻¹) * Complex.I_sq
  · convert hS1 using 1
    ext x
    rw [unitaryEquiv_place_gateS, hH_app x, PiLp.smul_apply, smul_eq_mul]
    cases hx : x 0
    · simp [e0, hx, ← hω_mul]
    · simp only [e0, Function.Embedding.refl_apply, hx, ↓reduceIte, ← hω_mul]; ring
  · convert hS3 using 1
    ext x
    rw [unitaryEquiv_place_gateS, unitaryEquiv_place_gateS, unitaryEquiv_place_gateS, hH_app x,
      PiLp.smul_apply, smul_eq_mul]
    cases hx : x 0
    · simp [e0, hx, ← hω_mul]
    · simp only [e0, Function.Embedding.refl_apply, hx, ↓reduceIte, ← hω_mul]
      linear_combination (-(ω * (1 + Complex.I)⁻¹) * Complex.I) * Complex.I_sq

private theorem gaussianInt_unit_cases {c : GaussianInt} (hc : ‖(c : ℂ)‖ = 1) :
    (c : ℂ) = 1 ∨ (c : ℂ) = -1 ∨ (c : ℂ) = Complex.I ∨ (c : ℂ) = -Complex.I := by
  have hn : c.norm = 1 := by
    have hsq : ‖(c : ℂ)‖ ^ 2 = (c.norm : ℝ) := by
      rw [Complex.sq_norm, Complex.normSq_apply, GaussianInt.toComplex_def', Zsqrtd.norm]
      simp
    rw [hc, one_pow] at hsq
    exact_mod_cast hsq.symm
  have hsum : c.re * c.re + c.im * c.im = 1 := by simpa [Zsqrtd.norm] using hn
  have hre_ge : -1 ≤ c.re := by nlinarith
  have hre_le : c.re ≤ 1 := by nlinarith
  have him_ge : -1 ≤ c.im := by nlinarith
  have him_le : c.im ≤ 1 := by nlinarith
  have hcases : (c.re = 1 ∧ c.im = 0) ∨ (c.re = -1 ∧ c.im = 0) ∨
      (c.re = 0 ∧ c.im = 1) ∨ (c.re = 0 ∧ c.im = -1) := by
    interval_cases hr : c.re <;> interval_cases hi : c.im <;> omega
  rcases hcases with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩
  · left; rw [GaussianInt.toComplex_def', hr, hi]; simp
  · right; left; rw [GaussianInt.toComplex_def', hr, hi]; simp
  · right; right; left; rw [GaussianInt.toComplex_def', hr, hi]; simp
  · right; right; right; rw [GaussianInt.toComplex_def', hr, hi]; simp

private theorem smul_ketZero_mem_bw_unit {n : ℕ} {η : ℂ} (hη : ‖η‖ = 1)
    (hmem : η • ketZero n ∈ barnesWallLattice n) :
    ∃ c : GaussianInt, (c : ℂ) = η ∧
      (η = 1 ∨ η = -1 ∨ η = Complex.I ∨ η = -Complex.I) := by
  rcases (mem_barnesWallLattice_iff _).mp hmem with ⟨a, ha⟩
  have h0 : ketZero n = ketTilde n (fun _ ↦ false) := by
    ext y
    rw [ketZero_eq_ket, ket_apply, ketTilde_apply]
    by_cases hy : y = fun _ ↦ false
    · subst hy; simp
    · rw [ite_eq_right hy]
      have hex : ∃ i, y i = true := by
        by_contra h; push Not at h
        exact hy (funext fun i ↦ Bool.eq_false_iff.mpr (h i))
      rcases hex with ⟨i, hi⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hcomb : ∑ x : Fin n → Bool,
      ((if x = fun _ ↦ false then η else 0) - (a x : ℂ)) • ketTilde n x = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single (fun _ ↦ false) (fun x _ hx ↦ by simp [hx]) (by simp)]
    simp [← h0, ha]
  have hli :=
    Fintype.linearIndependent_iff.mp (ketTilde_linearIndependent n) _ hcomb (fun _ ↦ false)
  simp only [↓reduceIte, sub_eq_zero] at hli
  refine ⟨a (fun _ ↦ false), hli.symm, ?_⟩
  rw [hli] at hη ⊢
  exact gaussianInt_unit_cases hη

private theorem isStabilizerStateUpToPhase_of_cons_zero {n : ℕ} {u : Qubits n}
    (hu : IsStabilizerStateUpToPhase u) (b : Bool) :
    IsStabilizerStateUpToPhase (WithLp.toLp 2 fun y : Fin (n + 1) → Bool ↦
      if y 0 = b then u.ofLp (Fin.tail y) else 0) := by
  let e : Fin (1 + n) ↪ Fin (n + 1) :=
    ⟨fun k ↦ ⟨k.1, by omega⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
  have he_ca (y : Fin (n + 1) → Bool) :
      (fun i : Fin 1 ↦ (y ∘ e) (Fin.castAdd n i)) = fun _ ↦ y 0 := by
    funext i; rw [Fin.eq_zero i]; rfl
  have he_na (y : Fin (n + 1) → Bool) :
      (fun j : Fin n ↦ (y ∘ e) (Fin.natAdd 1 j)) = Fin.tail y := by
    funext j; change y ⟨1 + j.1, _⟩ = y j.succ; congr 1; ext; simp [Nat.add_comm]
  have heq : (WithLp.toLp 2 fun y : Fin (n + 1) → Bool ↦
      if y 0 = b then u.ofLp (Fin.tail y) else 0) =
      WithLp.toLp 2 fun y : Fin (n + 1) → Bool ↦
        (tensorState (ket (fun _ : Fin 1 ↦ b)) u).ofLp (y ∘ e) := by
    ext y
    rw [tensorState_apply, he_ca, he_na, ket_apply]
    have hiff : ((fun _ : Fin 1 ↦ y 0) = fun _ : Fin 1 ↦ b) ↔ y 0 = b :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
    rw [if_congr hiff rfl rfl]
    by_cases hyb : y 0 = b <;> simp [hyb]
  rcases (isStabilizerStateUpToPhase_iff u).mp hu with ⟨ω, hω, hu_st⟩
  have hts : IsStabilizerState (tensorState (ket (fun _ : Fin 1 ↦ b)) (ω • u)) :=
    isStabilizerState_tensorState (isStabilizerState_ket _) hu_st
  rcases (isStabilizerState_iff _).mp hts with ⟨C, hC, hCeq⟩
  rw [isStabilizerStateUpToPhase_iff]
  refine ⟨ω, hω, ?_⟩
  rw [isStabilizerState_iff]
  refine ⟨place e C, place_cliffordGroup_mem e hC, ?_⟩
  ext y
  rw [PiLp.smul_apply, smul_eq_mul, heq, unitaryEquiv_apply, mulVec, dotProduct]
  rw [Finset.sum_eq_single (fun _ ↦ false) (fun z _ hz ↦ by simp [ketZero_eq_ket, hz]) (by simp)]
  rw [place_apply, ite_eq_left (fun j hj ↦ absurd ⟨⟨j.1, by omega⟩, Fin.ext rfl⟩ hj)]
  have h0 : (unitaryEquiv C (ketZero (1 + n))).ofLp (y ∘ e) =
      C.1 (y ∘ e) (fun _ ↦ false) := by
    rw [unitaryEquiv_apply, mulVec, dotProduct,
      Finset.sum_eq_single (fun _ ↦ false) (fun z _ hz ↦ by simp [ketZero_eq_ket, hz]) (by simp)]
    simp [ketZero_eq_ket]
  simp only [ketZero_eq_ket, ket_apply, ↓reduceIte, mul_one]
  change ω * (tensorState (ket fun _ : Fin 1 ↦ b) u).ofLp (y ∘ e) = C.1 (y ∘ e) (fun _ ↦ false)
  rw [← h0, ← hCeq, tensorState_apply, tensorState_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem isStabilizerStateUpToPhase_prod_one {n : ℕ} {q : Qubits 1}
    (hq : IsStabilizerStateUpToPhase q) :
    IsStabilizerStateUpToPhase (WithLp.toLp 2 fun y : Fin (n + 1) → Bool ↦
      q.ofLp (fun _ ↦ y 0) * (ketZero n).ofLp (Fin.tail y)) := by
  let e : Fin (1 + n) ↪ Fin (n + 1) :=
    ⟨fun k ↦ ⟨k.1, by omega⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
  rcases (isStabilizerStateUpToPhase_iff q).mp hq with ⟨ω, hω, hq_st⟩
  have hts : IsStabilizerState (tensorState (ω • q) (ketZero n)) :=
    isStabilizerState_tensorState hq_st (isStabilizerState_ketZero n)
  rcases (isStabilizerState_iff _).mp hts with ⟨C, hC, hCeq⟩
  rw [isStabilizerStateUpToPhase_iff]
  refine ⟨ω, hω, ?_⟩
  rw [isStabilizerState_iff]
  refine ⟨place e C, place_cliffordGroup_mem e hC, ?_⟩
  ext y
  rw [PiLp.smul_apply, smul_eq_mul, unitaryEquiv_apply, mulVec, dotProduct]
  rw [Finset.sum_eq_single (fun _ ↦ false) (fun z _ hz ↦ by simp [ketZero_eq_ket, hz]) (by simp)]
  rw [place_apply, ite_eq_left (fun j hj ↦ absurd ⟨⟨j.1, by omega⟩, Fin.ext rfl⟩ hj)]
  have h0 : (unitaryEquiv C (ketZero (1 + n))).ofLp (y ∘ e) =
      C.1 (y ∘ e) (fun _ ↦ false) := by
    rw [unitaryEquiv_apply, mulVec, dotProduct,
      Finset.sum_eq_single (fun _ ↦ false) (fun z _ hz ↦ by simp [ketZero_eq_ket, hz]) (by simp)]
    simp [ketZero_eq_ket]
  have hf_comp : (fun _ : Fin (n + 1) ↦ false) ∘ e = fun _ ↦ false := rfl
  rw [hf_comp, ← h0, ← hCeq, tensorState_apply, PiLp.smul_apply, smul_eq_mul]
  have hca : (fun i : Fin 1 ↦ (y ∘ e) (Fin.castAdd n i)) = fun _ ↦ y 0 := by
    funext i; rw [Fin.eq_zero i]; rfl
  have hna : (fun j : Fin n ↦ (y ∘ e) (Fin.natAdd 1 j)) = Fin.tail y := by
    funext j; change y ⟨1 + j.1, _⟩ = y j.succ; congr 1; ext; simp [Nat.add_comm]
  rw [hca, hna]
  simp only [ketZero_eq_ket, ket_apply, ↓reduceIte, mul_one]
  ring

private theorem sliceFirst_place_tail {n : ℕ} (C : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (v : Qubits (n + 1)) (b : Bool) :
    sliceFirst b (unitaryEquiv (place (Fin.succEmb n) C) v) =
      unitaryEquiv C (sliceFirst b v) := by
  ext x
  rw [sliceFirst_apply, unitaryEquiv_apply, unitaryEquiv_apply, mulVec, mulVec, dotProduct,
    dotProduct]
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p ↦ Fin.cons (α := fun _ ↦ Bool) p.1 p.2
      invFun := fun y ↦ (y 0, Fin.tail y)
      left_inv := fun ⟨b', x'⟩ ↦ Prod.ext (by simp) (by simp)
      right_inv := fun y ↦ Fin.cons_self_tail y }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hez : e (b, z) = Fin.cons (α := fun _ ↦ Bool) b z := rfl
    rw [hez, place_apply]
    have hcond : ∀ j : Fin (n + 1), (¬∃ i : Fin n, Fin.succEmb n i = j) →
        Fin.cons (α := fun _ ↦ Bool) b x j = Fin.cons (α := fun _ ↦ Bool) b z j := by
      intro j
      refine Fin.cases (fun _ ↦ by simp) (fun i hj ↦ absurd ⟨i, rfl⟩ hj) j
    rw [ite_eq_left hcond]
    have h1 : Fin.cons (α := fun _ ↦ Bool) b x ∘ Fin.succEmb n = x := by funext i; simp
    have h2 : Fin.cons (α := fun _ ↦ Bool) b z ∘ Fin.succEmb n = z := by funext i; simp
    rw [h1, h2, sliceFirst_apply]
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [place_apply, ite_eq_right, zero_mul]
    intro hcond
    have := hcond 0 (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi)
    exact hb' (by simpa [e] using this.symm)
  · intro h; exact absurd (Finset.mem_univ b) h

private theorem isStabilizerStateUpToPhase_of_bwClifford {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : U ∈ bwCliffordGroup n)
    {v : Qubits n} (h : IsStabilizerStateUpToPhase (unitaryEquiv U v)) :
    IsStabilizerStateUpToPhase v := by
  rcases (cliffordGroup_eq_bwCliffordGroup_upToPhase n).2 U hU with ⟨E, ω, hE, hω, hUE⟩
  rcases (isStabilizerStateUpToPhase_iff _).mp h with ⟨α, hα, hst⟩
  rcases (isStabilizerState_iff _).mp hst with ⟨D, hD, hDeq⟩
  rw [isStabilizerStateUpToPhase_iff]
  refine ⟨α * ω, by rw [norm_mul, hα, hω, mul_one], ?_⟩
  rw [isStabilizerState_iff]
  refine ⟨E⁻¹ * D, (cliffordGroup n).mul_mem ((cliffordGroup n).inv_mem hE) hD, ?_⟩
  have hEv : unitaryEquiv E ((α * ω) • v) = α • unitaryEquiv U v := by
    ext y
    rw [map_smul, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      unitaryEquiv_apply, unitaryEquiv_apply, hUE, Matrix.smul_mulVec]
    simp [smul_eq_mul, mul_assoc]
  rw [unitaryEquiv_mul, ← hDeq, ← hEv, ← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one]

/-- **Minimal Vectors of `BW_n` (Fact, `main.tex:409-411`)**: a vector `v ∈ BW_n` has unit norm
if and only if it is a stabilizer state up to global phase. -/
theorem norm_eq_one_iff_isStabilizerStateUpToPhase {n : ℕ} :
    ∀ {v : Qubits n}, v ∈ barnesWallLattice n → (‖v‖ = 1 ↔ IsStabilizerStateUpToPhase v) := by
  induction n with
  | zero =>
    intro v _
    refine ⟨fun hnorm ↦ ?_, fun h ↦ h.norm_eq_one⟩
    let e0 : Fin 0 → Bool := Fin.elim0
    let c : ℂ := v.ofLp e0
    have hv_eq : v = c • ketZero 0 := by
      ext x
      rw [Subsingleton.elim x e0, PiLp.smul_apply, smul_eq_mul, ketZero_eq_ket, ket_apply,
        ite_eq_left (Subsingleton.elim _ _), mul_one]
    have hnc : ‖c‖ = 1 := by
      have := congrArg norm hv_eq
      rw [hnorm, norm_smul, norm_ketZero, mul_one] at this
      exact this.symm
    rw [isStabilizerStateUpToPhase_iff]
    refine ⟨c⁻¹, by rw [norm_inv, hnc, inv_one], ?_⟩
    rw [hv_eq, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hnc]; norm_num)), one_smul]
    exact isStabilizerState_ketZero 0
  | succ n ih =>
    intro v hv
    refine ⟨fun hnorm ↦ ?_, fun h ↦ h.norm_eq_one⟩
    obtain ⟨hu_sc, hw_sc, hdiff⟩ := barnesWall_sliceFirst_props hv
    have hsq := norm_sq_eq_sliceFirst v
    rw [hnorm, one_pow] at hsq
    by_cases hw0 : sliceFirst true v = 0
    · have hu_mem : sliceFirst false v ∈ barnesWallLattice n := by simpa [hw0] using hdiff
      have hu_norm : ‖sliceFirst false v‖ = 1 := by
        rw [hw0, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
        nlinarith [norm_nonneg (sliceFirst false v)]
      have hu_st := (ih hu_mem).mp hu_norm
      have hv_eq : v = WithLp.toLp 2 fun y : Fin (n + 1) → Bool ↦
          if y 0 = false then (sliceFirst false v).ofLp (Fin.tail y) else 0 := by
        ext y
        have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
        cases hy0 : y 0
        · rw [hy, hy0]; simp [sliceFirst_apply]
        · rw [hy, hy0]
          simpa using congrArg (fun q : Qubits n ↦ q.ofLp (Fin.tail y)) hw0
      rw [hv_eq]
      exact isStabilizerStateUpToPhase_of_cons_zero hu_st false
    · by_cases hu0 : sliceFirst false v = 0
      · have hw_mem : sliceFirst true v ∈ barnesWallLattice n := by
          have : -sliceFirst true v ∈ barnesWallLattice n := by simpa [hu0] using hdiff
          simpa using (barnesWallLattice n).neg_mem this
        have hw_norm : ‖sliceFirst true v‖ = 1 := by
          rw [hu0, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
          nlinarith only [hsq, norm_nonneg (sliceFirst true v)]
        have hw_st := (ih hw_mem).mp hw_norm
        have hv_eq : v = WithLp.toLp 2 fun y : Fin (n + 1) → Bool ↦
            if y 0 = true then (sliceFirst true v).ofLp (Fin.tail y) else 0 := by
          ext y
          have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
          cases hy0 : y 0
          · rw [hy, hy0]
            simpa using congrArg (fun q : Qubits n ↦ q.ofLp (Fin.tail y)) hu0
          · rw [hy, hy0]; simp [sliceFirst_apply]
        rw [hv_eq]
        exact isStabilizerStateUpToPhase_of_cons_zero hw_st true
      · let u' : Qubits n := (1 + Complex.I) • sliceFirst false v
        let w' : Qubits n := (1 + Complex.I) • sliceFirst true v
        have hu'_ge := norm_ge_one_of_mem_barnesWallLattice hu_sc
          (smul_ne_zero one_add_I_ne_zero hu0)
        have hw'_ge := norm_ge_one_of_mem_barnesWallLattice hw_sc
          (smul_ne_zero one_add_I_ne_zero hw0)
        have hsq_u' : ‖u'‖ ^ 2 = 2 * ‖sliceFirst false v‖ ^ 2 := by
          rw [norm_smul, mul_pow, norm_one_add_I_sq]
        have hsq_w' : ‖w'‖ ^ 2 = 2 * ‖sliceFirst true v‖ ^ 2 := by
          rw [norm_smul, mul_pow, norm_one_add_I_sq]
        have hu'_norm : ‖u'‖ = 1 := by nlinarith [norm_nonneg u', norm_nonneg w']
        have hu'_st := (ih hu_sc).mp hu'_norm
        rcases (isStabilizerStateUpToPhase_iff u').mp hu'_st with ⟨η₁, hη₁, hu'_s⟩
        rcases (isStabilizerState_iff _).mp hu'_s with ⟨C₁, hC₁, hC₁eq⟩
        rcases (cliffordGroup_eq_bwCliffordGroup_upToPhase n).1 C₁ hC₁ with ⟨U, η₂, hU, hη₂, hC₁U⟩
        let Uemb : Matrix.unitaryGroup (Fin (n + 1) → Bool) ℂ := place (Fin.succEmb n) U⁻¹
        have hUemb_bw : Uemb ∈ bwCliffordGroup (n + 1) :=
          place_bwCliffordGroup_mem _ ((bwCliffordGroup n).inv_mem hU)
        let v₁ : Qubits (n + 1) := unitaryEquiv Uemb v
        have hv₁_bw : v₁ ∈ barnesWallLattice (n + 1) :=
          bwCliffordGroup_mapsTo_barnesWallLattice hUemb_bw hv
        have hu₁_eq : (1 + Complex.I) • sliceFirst false v₁ = (η₁⁻¹ * η₂) • ketZero n := by
          rw [sliceFirst_place_tail, ← map_smul]
          have hu'_U : u' = (η₁⁻¹ * η₂) • unitaryEquiv U (ketZero n) := by
            have h1 : η₁ • u' = η₂ • unitaryEquiv U (ketZero n) := by
              rw [hC₁eq]
              ext y; simp [unitaryEquiv_apply, hC₁U, Matrix.smul_mulVec, smul_eq_mul]
            have hη₁0 : η₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hη₁]; norm_num)
            calc u' = η₁⁻¹ • (η₁ • u') := by rw [inv_smul_smul₀ hη₁0]
              _ = η₁⁻¹ • (η₂ • unitaryEquiv U (ketZero n)) := by rw [h1]
              _ = (η₁⁻¹ * η₂) • unitaryEquiv U (ketZero n) := by rw [smul_smul]
          change unitaryEquiv U⁻¹ u' = _
          rw [hu'_U, map_smul, ← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one]
        have hη_norm : ‖η₁⁻¹ * η₂‖ = 1 := by rw [norm_mul, norm_inv, hη₁, hη₂]; norm_num
        have hu₁_bw : (1 + Complex.I) • sliceFirst false v₁ ∈ barnesWallLattice n :=
          (barnesWall_sliceFirst_props hv₁_bw).1
        rw [hu₁_eq] at hu₁_bw
        obtain ⟨cη, hcη, _⟩ := smul_ketZero_mem_bw_unit hη_norm hu₁_bw
        let v₂ : Qubits (n + 1) := ((star cη : GaussianInt) : ℂ) • v₁
        have hstar_mul : ((star cη : GaussianInt) : ℂ) * (η₁⁻¹ * η₂) = 1 := by
          rw [← hcη]
          have h1 : ((star cη : GaussianInt) : ℂ) = star (cη : ℂ) := by
            rw [Complex.star_def, GaussianInt.toComplex_def', GaussianInt.toComplex_def']
            simp
          rw [h1, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hcη, hη_norm,
            one_pow, Complex.ofReal_one]
        have hv₂_bw : v₂ ∈ barnesWallLattice (n + 1) :=
          gaussianInt_smul_mem_barnesWallLattice (star cη) hv₁_bw
        have hsc_norm : ‖((star cη : GaussianInt) : ℂ)‖ = 1 := by
          have h1 : ‖((star cη : GaussianInt) : ℂ) * (η₁⁻¹ * η₂)‖ = 1 := by
            rw [hstar_mul, norm_one]
          rw [norm_mul, hη_norm, mul_one] at h1
          exact h1
        suffices hv₂_st : IsStabilizerStateUpToPhase v₂ by
          refine isStabilizerStateUpToPhase_of_bwClifford hUemb_bw ?_
          rcases (isStabilizerStateUpToPhase_iff v₂).mp hv₂_st with ⟨α, hα, hst⟩
          rw [isStabilizerStateUpToPhase_iff]
          refine ⟨α * ((star cη : GaussianInt) : ℂ), by rw [norm_mul, hα, hsc_norm, mul_one], ?_⟩
          rwa [mul_smul]
        let w₂ : Qubits n := (1 + Complex.I) • sliceFirst true v₂
        have hs0_v₂ : sliceFirst false v₂ = (1 + Complex.I)⁻¹ • ketZero n := by
          have h1 : (1 + Complex.I) • sliceFirst false v₂ = ketZero n := by
            have hsf : sliceFirst false v₂ =
                ((star cη : GaussianInt) : ℂ) • sliceFirst false v₁ := by
              ext x; simp [v₂, sliceFirst_apply]
            rw [hsf, smul_comm, hu₁_eq, smul_smul, hstar_mul, one_smul]
          calc sliceFirst false v₂ =
                (1 + Complex.I)⁻¹ • ((1 + Complex.I) • sliceFirst false v₂) := by
                rw [inv_smul_smul₀ one_add_I_ne_zero]
            _ = (1 + Complex.I)⁻¹ • ketZero n := by rw [h1]
        have hs1_v₂ : sliceFirst true v₂ = (1 + Complex.I)⁻¹ • w₂ := by
          simp [w₂, inv_smul_smul₀ one_add_I_ne_zero]
        have hw₂_norm : ‖w₂‖ = 1 := by
          have hv₂_norm : ‖v₂‖ = 1 := by
            rw [norm_smul, hsc_norm, one_mul, LinearIsometryEquiv.norm_map, hnorm]
          have hsq₂ := norm_sq_eq_sliceFirst v₂
          rw [hv₂_norm, one_pow, hs0_v₂, hs1_v₂, norm_smul, norm_smul, norm_ketZero, mul_one,
            mul_pow, norm_inv, inv_pow, norm_one_add_I_sq] at hsq₂
          nlinarith only [hsq₂, norm_nonneg w₂]
        let A0 : Fin 1 ↪ Fin (n + 1) := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
        have hHT_v₂ : unitaryEquiv (place A0 gateHTilde) v₂ ∈ barnesWallLattice (n + 1) :=
          bwCliffordGroup_mapsTo_barnesWallLattice (place_gateHTilde_mem_bwCliffordGroup A0) hv₂_bw
        have hHTS_v₂ : unitaryEquiv (place A0 gateHTilde)
            (unitaryEquiv (place A0 gateS) v₂) ∈ barnesWallLattice (n + 1) :=
          bwCliffordGroup_mapsTo_barnesWallLattice (place_gateHTilde_mem_bwCliffordGroup A0)
            (bwCliffordGroup_mapsTo_barnesWallLattice (place_gateS_mem_bwCliffordGroup A0) hv₂_bw)
        have hslice_HT (q : Qubits (n + 1)) (b : Bool) :
            sliceFirst b (unitaryEquiv (place A0 gateHTilde) q) =
            (1 + Complex.I)⁻¹ •
              (sliceFirst false q + (if b then (-1 : ℂ) else 1) • sliceFirst true q) := by
          ext x
          rw [sliceFirst_apply, unitaryEquiv_place_gateHTilde, PiLp.smul_apply, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul, smul_eq_mul, sliceFirst_apply, sliceFirst_apply]
          have huf : Function.update (Fin.cons (α := fun _ ↦ Bool) b x) 0 false =
              Fin.cons (α := fun _ ↦ Bool) false x := by
            funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
          have hut : Function.update (Fin.cons (α := fun _ ↦ Bool) b x) 0 true =
              Fin.cons (α := fun _ ↦ Bool) true x := by
            funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
          change (1 + Complex.I)⁻¹ * (q.ofLp (Function.update (Fin.cons (α := fun _ ↦ Bool) b x)
              0 false) +
            (if Fin.cons (α := fun _ ↦ Bool) b x 0 then -1 else 1) *
              q.ofLp (Function.update (Fin.cons (α := fun _ ↦ Bool) b x) 0 true)) = _
          rw [huf, hut, Fin.cons_zero]
        have hslice_S (q : Qubits (n + 1)) (b : Bool) :
            sliceFirst b (unitaryEquiv (place A0 gateS) q) =
            (if b then Complex.I else 1) • sliceFirst b q := by
          ext x
          rw [sliceFirst_apply, unitaryEquiv_place_gateS, PiLp.smul_apply, smul_eq_mul,
            sliceFirst_apply]
          change (if Fin.cons (α := fun _ ↦ Bool) b x 0 then Complex.I else 1) * _ = _
          rw [Fin.cons_zero]
        let z₁ : Qubits n := (1 + Complex.I)⁻¹ • (ketZero n + w₂)
        let z₂ : Qubits n := (1 + Complex.I)⁻¹ • (ketZero n - w₂)
        let z₃ : Qubits n := (1 + Complex.I)⁻¹ • (ketZero n + Complex.I • w₂)
        let z₄ : Qubits n := (1 + Complex.I)⁻¹ • (ketZero n - Complex.I • w₂)
        have hz₁_bw : z₁ ∈ barnesWallLattice n := by
          have h := (barnesWall_sliceFirst_props hHT_v₂).1
          rw [hslice_HT v₂ false, smul_smul, mul_inv_cancel₀ one_add_I_ne_zero, one_smul] at h
          have heq : z₁ = sliceFirst false v₂ + (if false = true then (-1 : ℂ) else 1) •
              sliceFirst true v₂ := by
            simp only [z₁, Bool.false_eq_true, ↓reduceIte, one_smul, hs0_v₂, hs1_v₂, smul_add]
          rwa [heq]
        have hz₂_bw : z₂ ∈ barnesWallLattice n := by
          have h := (barnesWall_sliceFirst_props hHT_v₂).2.1
          rw [hslice_HT v₂ true, smul_smul, mul_inv_cancel₀ one_add_I_ne_zero, one_smul] at h
          have heq : z₂ = sliceFirst false v₂ + (if true = true then (-1 : ℂ) else 1) •
              sliceFirst true v₂ := by
            simp only [z₂, ↓reduceIte, neg_one_smul, hs0_v₂, hs1_v₂, smul_sub, sub_eq_add_neg]
          rwa [heq]
        have hz₃_bw : z₃ ∈ barnesWallLattice n := by
          have h := (barnesWall_sliceFirst_props hHTS_v₂).1
          rw [hslice_HT _ false, smul_smul, mul_inv_cancel₀ one_add_I_ne_zero, one_smul,
            hslice_S, hslice_S] at h
          have heq : z₃ = (if false = true then Complex.I else 1) • sliceFirst false v₂ +
              (if false = true then (-1 : ℂ) else 1) •
                ((if true = true then Complex.I else 1) • sliceFirst true v₂) := by
            simp only [z₃, Bool.false_eq_true, ↓reduceIte, one_smul, hs0_v₂, hs1_v₂,
              smul_comm Complex.I, smul_add]
          rwa [heq]
        have hz₄_bw : z₄ ∈ barnesWallLattice n := by
          have h := (barnesWall_sliceFirst_props hHTS_v₂).2.1
          rw [hslice_HT _ true, smul_smul, mul_inv_cancel₀ one_add_I_ne_zero, one_smul,
            hslice_S, hslice_S] at h
          have heq : z₄ = (if false = true then Complex.I else 1) • sliceFirst false v₂ +
              (if true = true then (-1 : ℂ) else 1) •
                ((if true = true then Complex.I else 1) • sliceFirst true v₂) := by
            simp only [z₄, Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul, hs0_v₂, hs1_v₂,
              smul_comm Complex.I, smul_sub, sub_eq_add_neg]
          rwa [heq]
        have hfinish_collinear (ζ : ℂ) (hζ : ζ = 1 ∨ ζ = -1 ∨ ζ = Complex.I ∨ ζ = -Complex.I)
            (hwζ : w₂ = ζ • ketZero n) : IsStabilizerStateUpToPhase v₂ := by
          have hv₂_eq : v₂ = WithLp.toLp 2 fun y : Fin (n + 1) → Bool ↦
              (WithLp.toLp 2 fun x : Fin 1 → Bool ↦
                (1 + Complex.I)⁻¹ * if x 0 then ζ else 1).ofLp (fun _ ↦ y 0) *
              (ketZero n).ofLp (Fin.tail y) := by
            ext y
            have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
            cases hy0 : y 0
            · have h0 := congrArg (fun q : Qubits n ↦ q.ofLp (Fin.tail y)) hs0_v₂
              rw [hy, hy0]; simpa [sliceFirst_apply] using h0
            · have h1 := congrArg (fun q : Qubits n ↦ q.ofLp (Fin.tail y)) hs1_v₂
              rw [hwζ] at h1
              rw [hy, hy0]; simpa [sliceFirst_apply, mul_assoc] using h1
          rw [hv₂_eq]
          exact isStabilizerStateUpToPhase_prod_one (isStabilizerStateUpToPhase_one_qubit_phase hζ)
        by_cases hz₁0 : z₁ = 0
        · have hw : w₂ = (-1 : ℂ) • ketZero n := by
            have := (smul_eq_zero.mp hz₁0).resolve_left (inv_ne_zero one_add_I_ne_zero)
            rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right this
          exact hfinish_collinear (-1) (Or.inr (Or.inl rfl)) hw
        · by_cases hz₂0 : z₂ = 0
          · have hw : w₂ = (1 : ℂ) • ketZero n := by
              have := (smul_eq_zero.mp hz₂0).resolve_left (inv_ne_zero one_add_I_ne_zero)
              rw [one_smul]; exact (sub_eq_zero.mp this).symm
            exact hfinish_collinear 1 (Or.inl rfl) hw
          · by_cases hz₃0 : z₃ = 0
            · have hw : w₂ = Complex.I • ketZero n := by
                have h := (smul_eq_zero.mp hz₃0).resolve_left (inv_ne_zero one_add_I_ne_zero)
                have h2 : Complex.I • w₂ = -ketZero n := eq_neg_of_add_eq_zero_right h
                calc w₂ = (-Complex.I) • (Complex.I • w₂) := by
                      rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
                  _ = (-Complex.I) • (-ketZero n) := by rw [h2]
                  _ = Complex.I • ketZero n := by simp
              exact hfinish_collinear Complex.I (Or.inr (Or.inr (Or.inl rfl))) hw
            · by_cases hz₄0 : z₄ = 0
              · have hw : w₂ = (-Complex.I) • ketZero n := by
                  have h := (smul_eq_zero.mp hz₄0).resolve_left (inv_ne_zero one_add_I_ne_zero)
                  have h2 : Complex.I • w₂ = ketZero n := (sub_eq_zero.mp h).symm
                  calc w₂ = (-Complex.I) • (Complex.I • w₂) := by
                        rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
                    _ = (-Complex.I) • ketZero n := by rw [h2]
                exact hfinish_collinear (-Complex.I) (Or.inr (Or.inr (Or.inr rfl))) hw
              · have hge₁ := norm_ge_one_of_mem_barnesWallLattice hz₁_bw hz₁0
                have hge₂ := norm_ge_one_of_mem_barnesWallLattice hz₂_bw hz₂0
                have hge₃ := norm_ge_one_of_mem_barnesWallLattice hz₃_bw hz₃0
                have hge₄ := norm_ge_one_of_mem_barnesWallLattice hz₄_bw hz₄0
                have hnorm_sum (α : ℂ) (hα : ‖α‖ = 1) :
                    ‖(1 + Complex.I)⁻¹ • (ketZero n + α • w₂)‖ ^ 2 =
                    1 + (α * w₂.ofLp (fun _ ↦ false)).re := by
                  rw [norm_smul, mul_pow, norm_inv, inv_pow, norm_one_add_I_sq]
                  have hinner : inner ℂ (ketZero n) (α • w₂) = α * w₂.ofLp (fun _ ↦ false) := by
                    rw [inner_smul_right, ketZero_eq_ket, inner_ket_left]
                  have hsq_add : ‖ketZero n + α • w₂‖ ^ 2 =
                      ‖ketZero n‖ ^ 2 + 2 * (inner ℂ (ketZero n) (α • w₂)).re + ‖α • w₂‖ ^ 2 := by
                    have h := norm_add_sq (𝕜 := ℂ) (ketZero n) (α • w₂)
                    simpa [RCLike.re_to_complex] using h
                  rw [hsq_add, norm_ketZero, norm_smul, hα, hw₂_norm, hinner]
                  ring
                have h1_sq : 1 ≤ 1 + (w₂.ofLp (fun _ ↦ false)).re := by
                  have h := hnorm_sum 1 (by norm_num)
                  simp only [one_smul, one_mul] at h
                  have hge : (1 : ℝ) ≤ ‖z₁‖ := hge₁
                  nlinarith only [h, hge, norm_nonneg z₁]
                have h2_sq : 1 ≤ 1 - (w₂.ofLp (fun _ ↦ false)).re := by
                  have h := hnorm_sum (-1) (by norm_num)
                  simp only [neg_one_smul, ← sub_eq_add_neg, neg_mul, one_mul, Complex.neg_re] at h
                  have hge : (1 : ℝ) ≤ ‖z₂‖ := hge₂
                  nlinarith only [h, hge, norm_nonneg z₂]
                have h3_sq : 1 ≤ 1 - (w₂.ofLp (fun _ ↦ false)).im := by
                  have h := hnorm_sum Complex.I (by norm_num)
                  simp only [Complex.I_mul_re] at h
                  have hge : (1 : ℝ) ≤ ‖z₃‖ := hge₃
                  nlinarith only [h, hge, norm_nonneg z₃]
                have h4_sq : 1 ≤ 1 + (w₂.ofLp (fun _ ↦ false)).im := by
                  have h := hnorm_sum (-Complex.I) (by norm_num)
                  simp only [neg_smul, ← sub_eq_add_neg, neg_mul, Complex.neg_re,
                    Complex.I_mul_re, neg_neg] at h
                  have hge : (1 : ℝ) ≤ ‖z₄‖ := hge₄
                  nlinarith only [h, hge, norm_nonneg z₄]
                have hw₂_zero : w₂.ofLp (fun _ ↦ false) = 0 := by
                  apply Complex.ext
                  · simp only [Complex.zero_re]; linarith only [h1_sq, h2_sq]
                  · simp only [Complex.zero_im]; linarith only [h3_sq, h4_sq]
                have hz₁_norm : ‖z₁‖ = 1 := by
                  have h := hnorm_sum 1 (by norm_num)
                  simp only [one_smul, one_mul, hw₂_zero, Complex.zero_re, add_zero] at h
                  nlinarith only [h, norm_nonneg z₁]
                have hz₁_st := (ih hz₁_bw).mp hz₁_norm
                obtain ⟨k, -, hcard_z₁, hamp_z₁⟩ := hz₁_st.const_norm_on_support
                have hz₁_at0 : z₁.ofLp (fun _ ↦ false) = (1 + Complex.I)⁻¹ := by
                  simp [z₁, ketZero_eq_ket, ket_apply, hw₂_zero]
                have hz₁_at0_ne : z₁.ofLp (fun _ ↦ false) ≠ 0 := by
                  rw [hz₁_at0]; exact inv_ne_zero one_add_I_ne_zero
                have hk1 : k = 1 := by
                  have h := hamp_z₁ (fun _ ↦ false) hz₁_at0_ne
                  rw [hz₁_at0, norm_inv, inv_pow, norm_one_add_I_sq] at h
                  have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ 1 := by
                    simpa using inv_injective h.symm
                  have hnat : (2 : ℕ) ^ k = 2 ^ 1 := by exact_mod_cast hpow
                  exact Nat.pow_right_injective (by norm_num : 1 < 2) hnat
                rw [hk1, pow_one] at hcard_z₁
                let suppZ := Finset.univ.filter fun x : Fin n → Bool ↦ z₁.ofLp x ≠ 0
                let suppW := Finset.univ.filter fun x : Fin n → Bool ↦ w₂.ofLp x ≠ 0
                have h0_not_W : (fun _ : Fin n ↦ false) ∉ suppW := by simp [suppW, hw₂_zero]
                have hsupp_eq : suppZ = insert (fun _ : Fin n ↦ false) suppW := by
                  ext x
                  simp only [suppZ, suppW, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_insert]
                  by_cases hx0 : x = fun _ ↦ false
                  · subst hx0; simp [hz₁_at0_ne]
                  · simp only [hx0, false_or, z₁, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
                      ketZero_eq_ket, ket_apply, ↓reduceIte, zero_add]
                    rw [mul_ne_zero_iff]
                    exact ⟨fun h ↦ h.2, fun h ↦ ⟨inv_ne_zero one_add_I_ne_zero, h⟩⟩
                have hcard_W : suppW.card = 1 := by
                  have h2 : suppZ.card = 2 := hcard_z₁
                  rw [hsupp_eq, Finset.card_insert_of_notMem h0_not_W] at h2
                  omega
                rcases Finset.card_eq_one.mp hcard_W with ⟨y, hyW⟩
                let β : ℂ := w₂.ofLp y
                have hw₂_eq_ket : w₂ = β • ket y := by
                  ext x
                  change w₂.ofLp x = β * (ket y).ofLp x
                  rw [ket_apply]
                  by_cases hxy : x = y
                  · subst hxy; simp [β]
                  · rw [ite_eq_right hxy, mul_zero]
                    by_contra hxne
                    have hx_in : x ∈ suppW := by simp [suppW, hxne]
                    rw [hyW, Finset.mem_singleton] at hx_in
                    exact hxy hx_in
                let S_y : Finset (Fin n) := Finset.univ.filter fun j ↦ y j = true
                have hCX_prod : ∀ T : Finset (Fin n),
                    ∃ C ∈ bwCliffordGroup (n + 1),
                      unitaryEquiv C v₂ = WithLp.toLp 2 fun x : Fin (n + 1) → Bool ↦
                        if x 0 = false then
                          (1 + Complex.I)⁻¹ * (ketZero n).ofLp (Fin.tail x)
                        else
                          (1 + Complex.I)⁻¹ *
                            (β * (ket (fun j ↦ if j ∈ T then !y j else y j)).ofLp
                              (Fin.tail x)) := by
                  intro T
                  induction T using Finset.induction_on with
                  | empty =>
                    refine ⟨1, (bwCliffordGroup (n + 1)).one_mem, ?_⟩
                    ext x
                    rw [unitaryEquiv_one]
                    have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
                    cases hx0 : x 0
                    · have h0 := congrArg (fun q : Qubits n ↦ q.ofLp (Fin.tail x)) hs0_v₂
                      rw [hx, hx0]; simpa [sliceFirst_apply] using h0
                    · have h1 := congrArg (fun q : Qubits n ↦ q.ofLp (Fin.tail x)) hs1_v₂
                      rw [hw₂_eq_ket] at h1
                      rw [hx, hx0]; simpa [sliceFirst_apply, mul_assoc] using h1
                  | insert j T hj ih =>
                    rcases ih with ⟨C, hC, hCeq⟩
                    let emb : Fin 2 ↪ Fin (n + 1) :=
                      ⟨fun a ↦ if a = 0 then 0 else j.succ, fun a b hab ↦ by
                        fin_cases a <;> fin_cases b
                        · rfl
                        · exfalso; exact Fin.succ_ne_zero j (by simpa using hab.symm)
                        · exfalso; simp at hab
                        · rfl⟩
                    refine ⟨place emb gateCX * C,
                      (bwCliffordGroup (n + 1)).mul_mem (place_gateCX_mem_bwCliffordGroup emb) hC,
                      ?_⟩
                    ext x
                    rw [unitaryEquiv_mul, unitaryEquiv_place_gateCX, hCeq]
                    have he0 : emb 0 = 0 := rfl
                    have he1 : emb 1 = j.succ := rfl
                    rw [he0, he1]
                    have hupd0 : Function.update x j.succ (xor (x j.succ) (x 0)) 0 = x 0 :=
                      Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
                    change (if Function.update x j.succ (xor (x j.succ) (x 0)) 0 = false then _
                        else _) = (if x 0 = false then _ else _)
                    rw [hupd0]
                    cases hx0 : x 0
                    · simp only [↓reduceIte]
                      have htail : Fin.tail (Function.update x j.succ (xor (x j.succ) false)) =
                          Fin.tail x := by
                        funext i
                        change Function.update x j.succ (xor (x j.succ) false) i.succ = x i.succ
                        by_cases hij : i = j
                        · subst hij; simp
                        · rw [Function.update_of_ne (fun h ↦ hij (Fin.succ_injective _ h))]
                      rw [htail]
                    · simp only [Bool.true_eq_false, ↓reduceIte, ket_apply]
                      have hiff :
                          (Fin.tail (Function.update x j.succ (xor (x j.succ) true)) =
                            fun i ↦ if i ∈ T then !y i else y i) ↔
                          (Fin.tail x = fun i ↦ if i ∈ insert j T then !y i else y i) := by
                        rw [funext_iff, funext_iff]
                        refine forall_congr' fun i ↦ ?_
                        by_cases hij : i = j
                        · subst hij
                          simp only [Fin.tail, Function.update_self, Bool.xor_true,
                            Finset.mem_insert_self, ↓reduceIte, ite_eq_right hj]
                          cases x i.succ <;> cases y i <;> decide
                        · simp only [Fin.tail, Function.update_of_ne
                            (fun h ↦ hij (Fin.succ_injective _ h)),
                            Finset.mem_insert, hij, false_or]
                      rw [if_congr hiff rfl rfl]
                rcases hCX_prod S_y with ⟨C_y, hCy_bw, hCy_eq⟩
                let v₃ : Qubits (n + 1) := unitaryEquiv C_y v₂
                have hv₃_bw : v₃ ∈ barnesWallLattice (n + 1) :=
                  bwCliffordGroup_mapsTo_barnesWallLattice hCy_bw hv₂_bw
                have hzero_y :
                    (fun j : Fin n ↦ if j ∈ S_y then !y j else y j) = fun _ ↦ false := by
                  funext j
                  simp only [S_y, Finset.mem_filter, Finset.mem_univ, true_and]
                  cases hyj : y j <;> simp
                have hs1_v₃ : (1 + Complex.I) • sliceFirst true v₃ = β • ketZero n := by
                  ext x
                  dsimp only [v₃]
                  rw [PiLp.smul_apply, smul_eq_mul, sliceFirst_apply, hCy_eq, hzero_y]
                  simp only [Fin.cons_zero, Bool.true_eq_false, ↓reduceIte, Fin.tail_cons,
                    ketZero_eq_ket, PiLp.smul_apply, smul_eq_mul]
                  rw [← mul_assoc, mul_inv_cancel₀ one_add_I_ne_zero, one_mul]
                have hβ_norm : ‖β‖ = 1 := by
                  have h := congrArg norm hw₂_eq_ket
                  rw [hw₂_norm, norm_smul, norm_ket, mul_one] at h
                  exact h.symm
                have hβ_bw : β • ketZero n ∈ barnesWallLattice n := by
                  rw [← hs1_v₃]; exact (barnesWall_sliceFirst_props hv₃_bw).2.1
                obtain ⟨_, _, hβ_cases⟩ := smul_ketZero_mem_bw_unit hβ_norm hβ_bw
                have hv₃_st : IsStabilizerStateUpToPhase v₃ := by
                  have hv₃_prod : v₃ = WithLp.toLp 2 fun x : Fin (n + 1) → Bool ↦
                      (WithLp.toLp 2 fun z : Fin 1 → Bool ↦
                        (1 + Complex.I)⁻¹ * if z 0 then β else 1).ofLp (fun _ ↦ x 0) *
                      (ketZero n).ofLp (Fin.tail x) := by
                    ext x
                    dsimp only [v₃]
                    rw [hCy_eq, hzero_y, ketZero_eq_ket]
                    cases hx0 : x 0 <;> simp [hx0]
                  rw [hv₃_prod]
                  exact isStabilizerStateUpToPhase_prod_one
                    (isStabilizerStateUpToPhase_one_qubit_phase hβ_cases)
                exact isStabilizerStateUpToPhase_of_bwClifford hCy_bw hv₃_st

/-! ### Attainment of Stabilizer Fidelity and `F(|H⟩^{⊗ n}) = cos^{2n}(π/8)` (`main.tex:313-315`) -/

/-- Because there are only finitely many minimal vectors in `BW_n`, the stabilizer fidelity `F(ψ)`
is always attained by an `n`-qubit stabilizer state. -/
theorem exists_isStabilizerState_pureFidelity_eq_stabilizerFidelity {n : ℕ} (ψ : Qubits n) :
    ∃ s : Qubits n, IsStabilizerState s ∧ pureFidelity s ψ = stabilizerFidelity ψ := by
  let S : Set (Qubits n) := {v : Qubits n | v ∈ barnesWallLattice n ∧ ‖v‖ ≤ 1}
  have hSfin : S.Finite := finite_barnesWallLattice_norm_le n 1
  let U : Set (Qubits n) := {v : Qubits n | v ∈ barnesWallLattice n ∧ ‖v‖ = 1}
  have hUfin : U.Finite := hSfin.subset fun v ⟨hv, h1⟩ ↦ ⟨hv, le_of_eq h1⟩
  let Fset : Finset ℝ := hUfin.toFinset.image fun v ↦ pureFidelity v ψ
  have hFne : Fset.Nonempty := by
    refine ⟨pureFidelity (ketZero n) ψ, Finset.mem_image.mpr ⟨ketZero n, ?_, rfl⟩⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨by simpa [ketZero_eq_ket] using ket_mem_barnesWallLattice (fun _ : Fin n ↦ false),
      norm_ketZero n⟩
  let m : ℝ := Fset.max' hFne
  have hm_mem : m ∈ Fset := Finset.max'_mem Fset hFne
  rcases Finset.mem_image.mp hm_mem with ⟨v, hv_mem, hv_eq⟩
  rw [Set.Finite.mem_toFinset] at hv_mem
  have hv_st_p : IsStabilizerStateUpToPhase v :=
    (norm_eq_one_iff_isStabilizerStateUpToPhase hv_mem.1).mp hv_mem.2
  rcases (isStabilizerStateUpToPhase_iff v).mp hv_st_p with ⟨ω, hω, hst⟩
  have hfid_eq : pureFidelity (ω • v) ψ = m := by
    rw [← hv_eq, pureFidelity_eq, pureFidelity_eq, inner_smul_left, norm_mul,
      Complex.norm_conj, hω, one_mul]
  refine ⟨ω • v, hst, le_antisymm (pureFidelity_le_stabilizerFidelity hst ψ) ?_⟩
  rw [hfid_eq, stabilizerFidelity_le_iff]
  intro s hs
  rcases isStabilizerState_mem_barnesWallLattice_upToPhase hs with ⟨η, hη, hmem⟩
  have hmemU : η • s ∈ hUfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hmem, by rw [norm_smul, hη, hs.norm_eq_one, mul_one]⟩
  have hle : pureFidelity (η • s) ψ ≤ m :=
    Finset.le_max' Fset _ (Finset.mem_image.mpr ⟨η • s, hmemU, rfl⟩)
  have hsame : pureFidelity (η • s) ψ = pureFidelity s ψ := by
    rw [pureFidelity_eq, pureFidelity_eq, inner_smul_left, norm_mul, Complex.norm_conj, hη, one_mul]
  rwa [hsame] at hle

/-- Every nonzero state has strictly positive stabilizer fidelity. -/
theorem stabilizerFidelity_pos {n : ℕ} {ψ : Qubits n} (hψ : ψ ≠ 0) :
    0 < stabilizerFidelity ψ := by
  have hex : ∃ x : Fin n → Bool, ψ.ofLp x ≠ 0 := by
    by_contra h; push Not at h; exact hψ (by ext x; exact h x)
  rcases hex with ⟨x, hx⟩
  have hpos : 0 < pureFidelity (ket x) ψ := by
    rw [pureFidelity_eq, inner_ket_left]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  exact hpos.trans_le (pureFidelity_le_stabilizerFidelity (isStabilizerState_ket x) ψ)

private theorem norm_inner_ketHPow_le {n : ℕ} :
    ∀ {v : Qubits n}, v ∈ barnesWallLattice n → ‖v‖ = 1 →
      ‖inner ℂ v (ketHPow n)‖ ≤ Real.cos (Real.pi / 8) ^ n := by
  induction n with
  | zero =>
    intro v _ h1
    have hnorm : ‖ketHPow 0‖ = 1 := norm_ketHPow 0
    calc ‖inner ℂ v (ketHPow 0)‖ ≤ ‖v‖ * ‖ketHPow 0‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [h1, hnorm, one_mul]
      _ = Real.cos (Real.pi / 8) ^ 0 := by simp
  | succ n ih =>
    intro v hv h1
    have hcos_nonneg : 0 ≤ Real.cos (Real.pi / 8) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi / 8) :=
      Real.sin_nonneg_of_mem_Icc ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hsin_le_cos : Real.sin (Real.pi / 8) ≤ Real.cos (Real.pi / 8) := by
      have h1' : Real.cos (Real.pi / 8) = Real.sin (Real.pi / 2 - Real.pi / 8) :=
        (Real.sin_pi_div_two_sub _).symm
      rw [h1']
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hadd : Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8) =
        Real.sqrt 2 * Real.cos (Real.pi / 8) := by
      have hsq : (Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8)) ^ 2 =
          (Real.sqrt 2 * Real.cos (Real.pi / 8)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
        have hsin : Real.sin (2 * (Real.pi / 8)) = Real.sqrt 2 / 2 := by
          rw [h2, Real.sin_pi_div_four]
        have hcos : Real.cos (2 * (Real.pi / 8)) = Real.sqrt 2 / 2 := by
          rw [h2, Real.cos_pi_div_four]
        have h1' := Real.sin_two_mul (Real.pi / 8)
        have h3 := Real.cos_two_mul (Real.pi / 8)
        have h4 := Real.sin_sq_add_cos_sq (Real.pi / 8)
        nlinarith
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    have hsH_f : sliceFirst false (ketHPow (n + 1)) =
        (Real.cos (Real.pi / 8) : ℂ) • ketHPow n := by
      ext x
      rw [sliceFirst_apply, ketHPow_eq_tensorPow1, ketHPow_eq_tensorPow1, PiLp.smul_apply,
        smul_eq_mul, tensorPow1_apply, tensorPow1_apply, Fin.prod_univ_succ]
      simp [ketH_apply]
    have hsH_t : sliceFirst true (ketHPow (n + 1)) =
        (Real.sin (Real.pi / 8) : ℂ) • ketHPow n := by
      ext x
      rw [sliceFirst_apply, ketHPow_eq_tensorPow1, ketHPow_eq_tensorPow1, PiLp.smul_apply,
        smul_eq_mul, tensorPow1_apply, tensorPow1_apply, Fin.prod_univ_succ]
      simp [ketH_apply]
    rw [inner_eq_sliceFirst, hsH_f, hsH_t, inner_smul_right, inner_smul_right]
    obtain ⟨hu_sc, hw_sc, hdiff⟩ := barnesWall_sliceFirst_props hv
    have hsq := norm_sq_eq_sliceFirst v
    rw [h1, one_pow] at hsq
    by_cases hw0 : sliceFirst true v = 0
    · have hu_mem : sliceFirst false v ∈ barnesWallLattice n := by simpa [hw0] using hdiff
      have hu_norm : ‖sliceFirst false v‖ = 1 := by
        rw [hw0, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
        nlinarith [norm_nonneg (sliceFirst false v)]
      rw [hw0, inner_zero_left, mul_zero, add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hcos_nonneg, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih hu_mem hu_norm) hcos_nonneg
    · by_cases hu0 : sliceFirst false v = 0
      · have hw_mem : sliceFirst true v ∈ barnesWallLattice n := by
          have : -sliceFirst true v ∈ barnesWallLattice n := by simpa [hu0] using hdiff
          simpa using (barnesWallLattice n).neg_mem this
        have hw_norm : ‖sliceFirst true v‖ = 1 := by
          rw [hu0, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
          nlinarith [norm_nonneg (sliceFirst true v)]
        rw [hu0, inner_zero_left, mul_zero, zero_add, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hsin_nonneg, pow_succ']
        calc Real.sin (Real.pi / 8) * ‖inner ℂ (sliceFirst true v) (ketHPow n)‖
            ≤ Real.cos (Real.pi / 8) * ‖inner ℂ (sliceFirst true v) (ketHPow n)‖ :=
              mul_le_mul_of_nonneg_right hsin_le_cos (norm_nonneg _)
          _ ≤ Real.cos (Real.pi / 8) * Real.cos (Real.pi / 8) ^ n :=
              mul_le_mul_of_nonneg_left (ih hw_mem hw_norm) hcos_nonneg
      · let u' : Qubits n := (1 + Complex.I) • sliceFirst false v
        let w' : Qubits n := (1 + Complex.I) • sliceFirst true v
        have hu'_ge := norm_ge_one_of_mem_barnesWallLattice hu_sc
          (smul_ne_zero one_add_I_ne_zero hu0)
        have hw'_ge := norm_ge_one_of_mem_barnesWallLattice hw_sc
          (smul_ne_zero one_add_I_ne_zero hw0)
        have hsq_u' : ‖u'‖ ^ 2 = 2 * ‖sliceFirst false v‖ ^ 2 := by
          rw [norm_smul, mul_pow, norm_one_add_I_sq]
        have hsq_w' : ‖w'‖ ^ 2 = 2 * ‖sliceFirst true v‖ ^ 2 := by
          rw [norm_smul, mul_pow, norm_one_add_I_sq]
        have hu'_norm : ‖u'‖ = 1 := by nlinarith [norm_nonneg u', norm_nonneg w']
        have hw'_norm : ‖w'‖ = 1 := by nlinarith [norm_nonneg u', norm_nonneg w']
        have hiu : ‖inner ℂ (sliceFirst false v) (ketHPow n)‖ ≤
            (Real.sqrt 2)⁻¹ * Real.cos (Real.pi / 8) ^ n := by
          have heq : sliceFirst false v = (1 + Complex.I)⁻¹ • u' := by
            simp [u', inv_smul_smul₀ one_add_I_ne_zero]
          rw [heq, inner_smul_left, norm_mul, Complex.norm_conj, norm_inv, norm_one_add_I]
          exact mul_le_mul_of_nonneg_left (ih hu_sc hu'_norm) (by positivity)
        have hiw : ‖inner ℂ (sliceFirst true v) (ketHPow n)‖ ≤
            (Real.sqrt 2)⁻¹ * Real.cos (Real.pi / 8) ^ n := by
          have heq : sliceFirst true v = (1 + Complex.I)⁻¹ • w' := by
            simp [w', inv_smul_smul₀ one_add_I_ne_zero]
          rw [heq, inner_smul_left, norm_mul, Complex.norm_conj, norm_inv, norm_one_add_I]
          exact mul_le_mul_of_nonneg_left (ih hw_sc hw'_norm) (by positivity)
        calc ‖(Real.cos (Real.pi / 8) : ℂ) * inner ℂ (sliceFirst false v) (ketHPow n) +
                (Real.sin (Real.pi / 8) : ℂ) * inner ℂ (sliceFirst true v) (ketHPow n)‖
            ≤ ‖(Real.cos (Real.pi / 8) : ℂ) * inner ℂ (sliceFirst false v) (ketHPow n)‖ +
              ‖(Real.sin (Real.pi / 8) : ℂ) * inner ℂ (sliceFirst true v) (ketHPow n)‖ :=
              norm_add_le _ _
          _ = Real.cos (Real.pi / 8) * ‖inner ℂ (sliceFirst false v) (ketHPow n)‖ +
              Real.sin (Real.pi / 8) * ‖inner ℂ (sliceFirst true v) (ketHPow n)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_nonneg hcos_nonneg, abs_of_nonneg hsin_nonneg]
          _ ≤ Real.cos (Real.pi / 8) * ((Real.sqrt 2)⁻¹ * Real.cos (Real.pi / 8) ^ n) +
              Real.sin (Real.pi / 8) * ((Real.sqrt 2)⁻¹ * Real.cos (Real.pi / 8) ^ n) :=
              add_le_add (mul_le_mul_of_nonneg_left hiu hcos_nonneg)
                (mul_le_mul_of_nonneg_left hiw hsin_nonneg)
          _ = (Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8)) * (Real.sqrt 2)⁻¹ *
              Real.cos (Real.pi / 8) ^ n := by ring
          _ = Real.cos (Real.pi / 8) ^ (n + 1) := by
              have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
              rw [hadd, pow_succ']
              field_simp [h2]

/-- **Bravyi–Browne–Calpin–Campbell–Gosset–Howard (`main.tex:313-315`)**: the stabilizer fidelity
of the `n`-copy magic state `|H⟩^{⊗ n}` equals `cos^{2n}(π/8)`. -/
theorem stabilizerFidelity_ketHPow (n : ℕ) :
    stabilizerFidelity (ketHPow n) = Real.cos (Real.pi / 8) ^ (2 * n) := by
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine le_antisymm ?_ ?_
  · rw [stabilizerFidelity_le_iff]
    intro s hs
    rcases isStabilizerState_mem_barnesWallLattice_upToPhase hs with ⟨ω, hω, hmem⟩
    have hnorm : ‖ω • s‖ = 1 := by rw [norm_smul, hω, hs.norm_eq_one, mul_one]
    have hle := norm_inner_ketHPow_le hmem hnorm
    rw [inner_smul_left, norm_mul, Complex.norm_conj, hω, one_mul] at hle
    rw [pureFidelity_eq, show Real.cos (Real.pi / 8) ^ (2 * n) =
      (Real.cos (Real.pi / 8) ^ n) ^ 2 by rw [← pow_mul, mul_comm]]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  · have h0 : pureFidelity (ketZero n) (ketHPow n) = Real.cos (Real.pi / 8) ^ (2 * n) := by
      rw [pureFidelity_eq, ketZero_eq_ket, inner_ket_left, ketHPow_eq_tensorPow1, tensorPow1_apply]
      simp only [ketH_apply, Bool.false_eq_true, ↓reduceIte, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcos_nonneg,
        ← pow_mul, mul_comm]
    rw [← h0]
    exact pureFidelity_le_stabilizerFidelity (isStabilizerState_ketZero n) (ketHPow n)

end Papers.arxiv_2503_04101
