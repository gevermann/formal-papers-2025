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

public import Papers.arxiv_2503_04101.MagicMonotone
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Euclidean.Space

/-!
# Barnes–Wall Monotone Under Pauli Measurements and Lattice Approximation

This module continues Section 4.1 (`main.tex:557-595`, Pauli measurement properties (v) and (vi))
and formalizes Section 4.2 (`main.tex:598-660`, lattice approximation and `𝒩_{δ + δ₀}` vs. `χ_δ`):
- `PauliBasis`, `pauliMeasureUnnorm`, `pauliMeasureProb`.
- `bwNorm_uniform_pauli_measure`: Theorem `thm_magic_props` (v) (`main.tex:218, 557`).
- `bwNorm_pauli_measure_sum_le`, `bwNorm_pauli_measure_exists_le`, and
  `thm_magic_props_vi_literal_counterexample`: sharp repair and literal counterexample for
  Theorem `thm_magic_props` (vi) (`main.tex:219, 558, 592`).
- `lem_z_lattice_approx` (`main.tex:599-604`), `cor_vec_latt_approx` (`main.tex:635-646`), and
  `thm_monotone_vs_rank` (`main.tex:236-238, 648-660`).
-/

public section

namespace Papers.arxiv_2503_04101

open Cslib.Quantum Matrix Finset

/-! ### Single-Qubit Pauli Measurements: Properties (v) and (vi) (`main.tex:218-219, 557-595`) -/

/-- The three single-qubit Pauli measurement bases (`Z`, `X`, `Y`). -/
inductive PauliBasis
  | Z
  | X
  | Y
  deriving DecidableEq

/-- Single-qubit Clifford unitary mapping the `P`-eigenbasis to the computational `Z` basis. -/
noncomputable def pauliBasisChange : PauliBasis → Matrix.unitaryGroup (Fin 1 → Bool) ℂ
  | .Z => 1
  | .X => gateH
  | .Y => gateH * gateS⁻¹

private theorem place_refl_eq_self (U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) :
    place (Function.Embedding.refl (Fin 1)) U = U := by
  ext y x
  simp [place_apply]
  rfl

theorem pauliBasisChange_mem_cliffordGroup (P : PauliBasis) :
    pauliBasisChange P ∈ cliffordGroup 1 := by
  cases P with
  | Z => exact (cliffordGroup 1).one_mem
  | X =>
    simpa [pauliBasisChange, place_refl_eq_self] using
      place_gateH_mem_cliffordGroup (Function.Embedding.refl (Fin 1))
  | Y =>
    have hH : gateH ∈ cliffordGroup 1 := by
      simpa [place_refl_eq_self] using
        place_gateH_mem_cliffordGroup (Function.Embedding.refl (Fin 1))
    have hS : gateS ∈ cliffordGroup 1 := by
      simpa [place_refl_eq_self] using
        place_gateS_mem_cliffordGroup (Function.Embedding.refl (Fin 1))
    exact (cliffordGroup 1).mul_mem hH ((cliffordGroup 1).inv_mem hS)

/-- Bijection placing qubit `j : Fin (n + 1)` at position `0` and shifting all others in order. -/
def moveToFirstEquiv {n : ℕ} (j : Fin (n + 1)) : Fin (n + 1) ≃ Fin (n + 1) :=
  (finSuccEquiv n).trans (finSuccEquiv' j).symm

/-- Unnormalized post-measurement `n`-qubit state after measuring qubit `j` of `φ : Qubits (n + 1)`
in Pauli basis `P` with outcome `b : Bool`. -/
noncomputable def pauliMeasureUnnorm {n : ℕ} (j : Fin (n + 1)) (P : PauliBasis) (b : Bool)
    (φ : Qubits (n + 1)) : Qubits n :=
  let C := place ⟨fun _ ↦ j, fun a c _ ↦ Subsingleton.elim a c⟩ (pauliBasisChange P)
  let φ₁ := unitaryEquiv C φ
  let φ₂ : Qubits (n + 1) := WithLp.toLp 2 fun x ↦ φ₁.ofLp (x ∘ (moveToFirstEquiv j).symm)
  sliceFirst b φ₂

/-- Outcome probability `p_b = ‖post_b‖² / ‖φ‖²` of measuring qubit `j` in Pauli basis `P`. -/
noncomputable def pauliMeasureProb {n : ℕ} (j : Fin (n + 1)) (P : PauliBasis) (b : Bool)
    (φ : Qubits (n + 1)) : ℝ :=
  ‖pauliMeasureUnnorm j P b φ‖ ^ 2 / ‖φ‖ ^ 2

theorem pauliMeasureProb_eq {n : ℕ} (j : Fin (n + 1)) (P : PauliBasis) (b : Bool)
    (φ : Qubits (n + 1)) :
    pauliMeasureProb j P b φ = ‖pauliMeasureUnnorm j P b φ‖ ^ 2 / ‖φ‖ ^ 2 := by
  rfl

/-- Measuring the last qubit `Fin.last n` in the computational `Z` basis simply fixes the last
bit via `Fin.snoc`. -/
theorem pauliMeasureUnnorm_last_Z_apply {n : ℕ} (b : Bool) (Φ : Qubits (n + 1))
    (x : Fin n → Bool) :
    (pauliMeasureUnnorm (Fin.last n) .Z b Φ).ofLp x = Φ.ofLp (Fin.snoc x b) := by
  simp only [pauliMeasureUnnorm, pauliBasisChange, map_one, unitaryEquiv_one, sliceFirst_apply]
  refine congrArg Φ.ofLp (funext fun i ↦ ?_)
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simp [moveToFirstEquiv, finSuccEquiv'_at, finSuccEquiv_symm_none]
  · have hlt : Fin.castSucc k < Fin.last n := Fin.castSucc_lt_last k
    simp [moveToFirstEquiv, finSuccEquiv'_below hlt, finSuccEquiv_symm_some]

theorem pauliMeasureUnnorm_norm_sq_sum {n : ℕ} (j : Fin (n + 1)) (P : PauliBasis)
    (φ : Qubits (n + 1)) :
    ‖pauliMeasureUnnorm j P false φ‖ ^ 2 + ‖pauliMeasureUnnorm j P true φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  let C := place ⟨fun _ ↦ j, fun a c _ ↦ Subsingleton.elim a c⟩ (pauliBasisChange P)
  let φ₁ := unitaryEquiv C φ
  let φ₂ : Qubits (n + 1) := WithLp.toLp 2 fun x ↦ φ₁.ofLp (x ∘ (moveToFirstEquiv j).symm)
  have h1 : ‖φ₂‖ ^ 2 = ‖pauliMeasureUnnorm j P false φ‖ ^ 2 + ‖pauliMeasureUnnorm j P true φ‖ ^ 2 :=
    norm_sq_eq_sliceFirst φ₂
  let eB : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun x ↦ x ∘ (moveToFirstEquiv j).symm
      invFun := fun y ↦ y ∘ moveToFirstEquiv j
      left_inv := fun x ↦ funext fun i ↦ by simp
      right_inv := fun y ↦ funext fun i ↦ by simp }
  have h2 : ‖φ₂‖ ^ 2 = ‖φ₁‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← eB.symm.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hcomp : (x ∘ moveToFirstEquiv j) ∘ (moveToFirstEquiv j).symm = x :=
      funext fun i ↦ by simp
    change ‖φ₁.ofLp ((x ∘ moveToFirstEquiv j) ∘ (moveToFirstEquiv j).symm)‖ ^ 2 = ‖φ₁.ofLp x‖ ^ 2
    rw [hcomp]
  rw [← h1, h2]
  simp [φ₁]

private theorem bwNorm_sliceFirst_props_general {n : ℕ} {φ : Qubits (n + 1)} (hφ0 : φ ≠ 0)
    (hlt : bwNorm φ < ⊤) :
    ∃ c : ℂ, c ≠ 0 ∧ bwNorm φ = ENNReal.ofReal (‖c • φ‖ ^ 2) ∧
      (1 + Complex.I) • sliceFirst false (c • φ) ∈ barnesWallLattice n ∧
      (1 + Complex.I) • sliceFirst true (c • φ) ∈ barnesWallLattice n ∧
      ‖(1 + Complex.I) • sliceFirst false (c • φ)‖ ^ 2 +
        ‖(1 + Complex.I) • sliceFirst true (c • φ)‖ ^ 2 = 2 * ‖c • φ‖ ^ 2 := by
  obtain ⟨c, hc, hmin, hbw⟩ := exists_propMinimal_of_bwNorm_lt_top hφ0 hlt
  have hprops := barnesWall_sliceFirst_props hmin.mem_barnesWallLattice
  refine ⟨c, hc, hbw, hprops.1, hprops.2.1, ?_⟩
  rw [norm_smul, norm_smul, mul_pow, mul_pow, norm_one_add_I_sq, ← mul_add,
    ← norm_sq_eq_sliceFirst (c • φ)]

private noncomputable def pauliMeasureRotated {n : ℕ} (j : Fin (n + 1)) (P : PauliBasis)
    (φ : Qubits (n + 1)) : Qubits (n + 1) :=
  let C := place ⟨fun _ ↦ j, fun a c _ ↦ Subsingleton.elim a c⟩ (pauliBasisChange P)
  let φ₁ := unitaryEquiv C φ
  WithLp.toLp 2 fun x ↦ φ₁.ofLp (x ∘ (moveToFirstEquiv j).symm)

private theorem pauliMeasureRotated_props {n : ℕ} (j : Fin (n + 1)) (P : PauliBasis)
    {φ : Qubits (n + 1)} (hφ0 : φ ≠ 0) :
    bwNorm (pauliMeasureRotated j P φ) = bwNorm φ ∧
      pauliMeasureRotated j P φ ≠ 0 ∧
      ∀ b : Bool, sliceFirst b (pauliMeasureRotated j P φ) = pauliMeasureUnnorm j P b φ := by
  let C := place ⟨fun _ ↦ j, fun a c _ ↦ Subsingleton.elim a c⟩ (pauliBasisChange P)
  have hC : C ∈ cliffordGroup (n + 1) :=
    place_cliffordGroup_mem _ (pauliBasisChange_mem_cliffordGroup P)
  have hbw : bwNorm (pauliMeasureRotated j P φ) = bwNorm φ := by
    change bwNorm (WithLp.toLp 2 fun x ↦
      (unitaryEquiv C φ).ofLp (x ∘ (moveToFirstEquiv j).symm)) = bwNorm φ
    rw [bwNorm_reindex (moveToFirstEquiv j).symm, bwNorm_clifford hC]
  have hne : pauliMeasureRotated j P φ ≠ 0 := by
    intro h0
    have hsum := pauliMeasureUnnorm_norm_sq_sum j P φ
    have hs0 : sliceFirst false (pauliMeasureRotated j P φ) = 0 := by
      ext x; simp [sliceFirst_apply, h0]
    have hs1 : sliceFirst true (pauliMeasureRotated j P φ) = 0 := by
      ext x; simp [sliceFirst_apply, h0]
    change ‖sliceFirst false (pauliMeasureRotated j P φ)‖ ^ 2 +
      ‖sliceFirst true (pauliMeasureRotated j P φ)‖ ^ 2 = ‖φ‖ ^ 2 at hsum
    rw [hs0, hs1, norm_zero, zero_pow two_ne_zero, add_zero] at hsum
    exact hφ0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum.symm))
  exact ⟨hbw, hne, fun _ ↦ rfl⟩

/-- Theorem `thm_magic_props` (v) (`main.tex:218, 557, 579-591`): under any uniform-probability
single-qubit Pauli measurement (`p_false = p_true`), `𝒩` is non-increasing on every outcome and
divides the original value by a positive integer (specifically the norm of a nonzero Gaussian
integer). -/
theorem bwNorm_uniform_pauli_measure {n : ℕ} (j : Fin (n + 1)) (P : PauliBasis)
    {φ : Qubits (n + 1)} (hφ0 : φ ≠ 0) (hlt : bwNorm φ < ⊤)
    (hunif : pauliMeasureProb j P false φ = pauliMeasureProb j P true φ) (b : Bool) :
    bwNorm (pauliMeasureUnnorm j P b φ) ≤ bwNorm φ ∧
      ∃ k : ℕ, 1 ≤ k ∧ bwNorm φ = (k : ENNReal) * bwNorm (pauliMeasureUnnorm j P b φ) := by
  let φ₂ := pauliMeasureRotated j P φ
  obtain ⟨hbw_φ₂, hφ₂_ne, hslice_eq⟩ := pauliMeasureRotated_props j P hφ0
  obtain ⟨c, hc, hbw_c, hu_bw, hw_bw, hsq_sum⟩ :=
    bwNorm_sliceFirst_props_general hφ₂_ne (hbw_φ₂.symm ▸ hlt)
  have hnorm_eq : ‖sliceFirst false φ₂‖ ^ 2 = ‖sliceFirst true φ₂‖ ^ 2 := by
    have hφ2_pos : 0 < ‖φ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ0)
    rw [hslice_eq false, hslice_eq true]
    dsimp only [pauliMeasureProb] at hunif
    exact (div_left_inj₀ hφ2_pos.ne').mp hunif
  have hslice_c (b' : Bool) : sliceFirst b' (c • φ₂) = c • sliceFirst b' φ₂ := by
    ext x; simp [sliceFirst_apply]
  have hsq_b : ‖(1 + Complex.I) • sliceFirst b (c • φ₂)‖ ^ 2 = ‖c • φ₂‖ ^ 2 := by
    have heq_c : ‖(1 + Complex.I) • sliceFirst false (c • φ₂)‖ ^ 2 =
        ‖(1 + Complex.I) • sliceFirst true (c • φ₂)‖ ^ 2 := by
      rw [hslice_c, hslice_c, norm_smul, norm_smul, norm_smul, norm_smul, mul_pow, mul_pow,
        mul_pow, mul_pow, hnorm_eq]
    cases b <;> linarith
  let v : Qubits n := (1 + Complex.I) • sliceFirst b (c • φ₂)
  have hv_bw : v ∈ barnesWallLattice n := by
    cases b
    · exact hu_bw
    · exact hw_bw
  have hv0 : v ≠ 0 := by
    intro h0
    change ‖v‖ ^ 2 = ‖c • φ₂‖ ^ 2 at hsq_b
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq_b
    exact smul_ne_zero hc hφ₂_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_b.symm))
  have hv_eq_smul : v = ((1 + Complex.I) * c) • pauliMeasureUnnorm j P b φ := by
    dsimp only [v]
    rw [hslice_c, hslice_eq b, smul_smul]
  have hv_lt : bwNorm v < ⊤ := (bwNorm_le_of_mem_self hv_bw).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨a, ha, hamin, hbw_v⟩ := exists_propMinimal_of_bwNorm_lt_top hv0 hv_lt
  have hv_as_a : a⁻¹ • (a • v) ∈ barnesWallLattice n := by
    rwa [inv_smul_smul₀ ha]
  obtain ⟨g, hg⟩ := scalar_mem_gaussianInt_of_isPropMinimal (smul_ne_zero ha hv0) hamin hv_as_a
  have hg_ne : g ≠ 0 := fun h0 ↦ inv_ne_zero ha (by rw [← hg, h0, GaussianInt.toComplex_zero])
  have hg_norm_pos : 1 ≤ g.norm.natAbs := by
    have hge := gaussianInt_ge_one_of_ne_zero hg_ne
    have hsq := gaussianInt_norm_sq_eq g
    have h1 : (1 : ℝ) ≤ (g.norm : ℝ) := by nlinarith
    have hpos : (1 : ℤ) ≤ g.norm := by exact_mod_cast h1
    omega
  have hv_norm_eq : ‖v‖ ^ 2 = (g.norm.natAbs : ℝ) * ‖a • v‖ ^ 2 := by
    have h1 : v = (g : ℂ) • (a • v) := by rw [hg, inv_smul_smul₀ ha]
    have hgn : ‖(g : ℂ)‖ ^ 2 = (g.norm.natAbs : ℝ) := by
      rw [gaussianInt_norm_sq_eq]
      have hpos : 0 ≤ g.norm := by
        have hge := gaussianInt_ge_one_of_ne_zero hg_ne
        have hsq := gaussianInt_norm_sq_eq g
        exact_mod_cast (by nlinarith : (0 : ℝ) ≤ (g.norm : ℝ))
      have hint : (g.norm.natAbs : ℤ) = g.norm := Int.natAbs_of_nonneg hpos
      conv_lhs => rw [← hint, Int.cast_natCast]
    conv_lhs => rw [h1, norm_smul, mul_pow, hgn]
  have hbw_post_eq : bwNorm (pauliMeasureUnnorm j P b φ) = bwNorm v := by
    rw [hv_eq_smul, bwNorm_smul (mul_ne_zero one_add_I_ne_zero hc)]
  have hdiv_eq : bwNorm φ = (g.norm.natAbs : ENNReal) * bwNorm (pauliMeasureUnnorm j P b φ) := by
    rw [← hbw_φ₂, hbw_c, ← hsq_b, hv_norm_eq, hbw_post_eq, hbw_v,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine ⟨?_, g.norm.natAbs, hg_norm_pos, hdiv_eq⟩
  rw [hdiv_eq]
  have hk1 : (1 : ENNReal) ≤ (g.norm.natAbs : ENNReal) := Nat.one_le_cast.mpr hg_norm_pos
  calc bwNorm (pauliMeasureUnnorm j P b φ)
      = 1 * bwNorm (pauliMeasureUnnorm j P b φ) := (one_mul _).symm
    _ ≤ (g.norm.natAbs : ENNReal) * bwNorm (pauliMeasureUnnorm j P b φ) :=
        mul_le_mul_of_nonneg_right hk1 bot_le

/-- Sharp repair of Theorem `thm_magic_props` (vi) (`main.tex:592`): for ANY single-qubit Pauli
measurement on `φ ≠ 0` with `𝒩(|φ⟩) < ∞`, the unweighted sum of the post-measurement Barnes–Wall
norms satisfies `𝒩(post₀) + 𝒩(post₁) ≤ 2 𝒩(|φ⟩)`. -/
theorem bwNorm_pauli_measure_sum_le {n : ℕ} (j : Fin (n + 1)) (P : PauliBasis)
    {φ : Qubits (n + 1)} (hφ0 : φ ≠ 0) :
    bwNorm (pauliMeasureUnnorm j P false φ) + bwNorm (pauliMeasureUnnorm j P true φ) ≤
      2 * bwNorm φ := by
  by_cases hlt : bwNorm φ < ⊤
  · let φ₂ := pauliMeasureRotated j P φ
    obtain ⟨hbw_φ₂, hφ₂_ne, hslice_eq⟩ := pauliMeasureRotated_props j P hφ0
    obtain ⟨c, hc, hbw_c, hu_bw, hw_bw, hsq_sum⟩ :=
      bwNorm_sliceFirst_props_general hφ₂_ne (hbw_φ₂.symm ▸ hlt)
    have hslice_c (b' : Bool) : sliceFirst b' (c • φ₂) = c • sliceFirst b' φ₂ := by
      ext x; simp [sliceFirst_apply]
    have hle0 : bwNorm (pauliMeasureUnnorm j P false φ) ≤
        ENNReal.ofReal (‖(1 + Complex.I) • sliceFirst false (c • φ₂)‖ ^ 2) := by
      have hvec : ((1 + Complex.I) * c) • pauliMeasureUnnorm j P false φ =
          (1 + Complex.I) • sliceFirst false (c • φ₂) := by
        rw [← hslice_eq false, hslice_c, smul_smul]
      have h1 := bwNorm_le_of_mem (φ := pauliMeasureUnnorm j P false φ)
        (c := (1 + Complex.I) * c) (mul_ne_zero one_add_I_ne_zero hc) (hvec.symm ▸ hu_bw)
      rwa [hvec] at h1
    have hle1 : bwNorm (pauliMeasureUnnorm j P true φ) ≤
        ENNReal.ofReal (‖(1 + Complex.I) • sliceFirst true (c • φ₂)‖ ^ 2) := by
      have hvec : ((1 + Complex.I) * c) • pauliMeasureUnnorm j P true φ =
          (1 + Complex.I) • sliceFirst true (c • φ₂) := by
        rw [← hslice_eq true, hslice_c, smul_smul]
      have h1 := bwNorm_le_of_mem (φ := pauliMeasureUnnorm j P true φ)
        (c := (1 + Complex.I) * c) (mul_ne_zero one_add_I_ne_zero hc) (hvec.symm ▸ hw_bw)
      rwa [hvec] at h1
    calc bwNorm (pauliMeasureUnnorm j P false φ) + bwNorm (pauliMeasureUnnorm j P true φ)
        ≤ ENNReal.ofReal (‖(1 + Complex.I) • sliceFirst false (c • φ₂)‖ ^ 2) +
            ENNReal.ofReal (‖(1 + Complex.I) • sliceFirst true (c • φ₂)‖ ^ 2) :=
          add_le_add hle0 hle1
      _ = ENNReal.ofReal (2 * ‖c • φ₂‖ ^ 2) := by
          rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), hsq_sum]
      _ = 2 * bwNorm φ := by
          rw [← hbw_φ₂, hbw_c, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  · have htop : bwNorm φ = ⊤ := top_le_iff.mp (le_of_not_gt hlt)
    rw [htop, ENNReal.mul_top (by norm_num)]
    exact le_top

/-- Minimum-outcome corollary of `bwNorm_pauli_measure_sum_le`: for every single-qubit Pauli
measurement on `φ ≠ 0`, there exists a nonzero-probability outcome `b` whose post-measurement
state satisfies `𝒩(post_b) ≤ 𝒩(|φ⟩)`. -/
theorem bwNorm_pauli_measure_exists_le {n : ℕ} (j : Fin (n + 1)) (P : PauliBasis)
    {φ : Qubits (n + 1)} (hφ0 : φ ≠ 0) :
    ∃ b : Bool, 0 < pauliMeasureProb j P b φ ∧ bwNorm (pauliMeasureUnnorm j P b φ) ≤ bwNorm φ := by
  have hsum_prob : pauliMeasureProb j P false φ + pauliMeasureProb j P true φ = 1 := by
    dsimp only [pauliMeasureProb]
    rw [← add_div, pauliMeasureUnnorm_norm_sq_sum,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hφ0))]
  have hp0_nn : 0 ≤ pauliMeasureProb j P false φ := by dsimp only [pauliMeasureProb]; positivity
  have hp1_nn : 0 ≤ pauliMeasureProb j P true φ := by dsimp only [pauliMeasureProb]; positivity
  by_cases hp0 : pauliMeasureProb j P false φ = 0
  · have hp1 : 0 < pauliMeasureProb j P true φ := by linarith
    refine ⟨true, hp1, ?_⟩
    have hu0 : pauliMeasureUnnorm j P false φ = 0 := by
      dsimp only [pauliMeasureProb] at hp0
      have hsq0 : ‖pauliMeasureUnnorm j P false φ‖ ^ 2 = 0 :=
        (div_eq_zero_iff.mp hp0).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hφ0))
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    by_cases hlt : bwNorm φ < ⊤
    · let φ₂ := pauliMeasureRotated j P φ
      obtain ⟨hbw_φ₂, hφ₂_ne, hslice_eq⟩ := pauliMeasureRotated_props j P hφ0
      obtain ⟨c, hc, hmin, hbw_c⟩ := exists_propMinimal_of_bwNorm_lt_top hφ₂_ne (hbw_φ₂.symm ▸ hlt)
      have hdiff := (barnesWall_sliceFirst_props hmin.mem_barnesWallLattice).2.2
      have hsf0 : sliceFirst false (c • φ₂) = 0 := by
        ext x
        have h0x : (sliceFirst false φ₂).ofLp x = 0 := by
          rw [hslice_eq false]; exact congrArg (fun q : Qubits n ↦ q.ofLp x) hu0
        rw [sliceFirst_apply] at h0x
        simp [sliceFirst_apply, h0x]
      have hsf1_mem : sliceFirst true (c • φ₂) ∈ barnesWallLattice n := by
        rw [hsf0, zero_sub] at hdiff
        simpa using (barnesWallLattice n).neg_mem hdiff
      have hsf1_norm : ‖sliceFirst true (c • φ₂)‖ ^ 2 = ‖c • φ₂‖ ^ 2 := by
        have h := norm_sq_eq_sliceFirst (c • φ₂)
        rw [hsf0, norm_zero, zero_pow two_ne_zero, zero_add] at h
        exact h.symm
      have hsf1_eq : sliceFirst true (c • φ₂) = c • pauliMeasureUnnorm j P true φ := by
        ext x
        rw [sliceFirst_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
          ← hslice_eq true]
        exact congrArg (c * ·) (sliceFirst_apply true φ₂ x).symm
      rw [← hbw_φ₂, hbw_c, ← hsf1_norm]
      have h1 := bwNorm_le_of_mem (φ := pauliMeasureUnnorm j P true φ) hc (hsf1_eq ▸ hsf1_mem)
      rwa [hsf1_eq]
    · rw [top_le_iff.mp (le_of_not_gt hlt)]; exact le_top
  · by_cases hp1 : pauliMeasureProb j P true φ = 0
    · have hp0_pos : 0 < pauliMeasureProb j P false φ := by linarith
      refine ⟨false, hp0_pos, ?_⟩
      have hw0 : pauliMeasureUnnorm j P true φ = 0 := by
        dsimp only [pauliMeasureProb] at hp1
        have hsq0 : ‖pauliMeasureUnnorm j P true φ‖ ^ 2 = 0 :=
          (div_eq_zero_iff.mp hp1).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hφ0))
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      by_cases hlt : bwNorm φ < ⊤
      · let φ₂ := pauliMeasureRotated j P φ
        obtain ⟨hbw_φ₂, hφ₂_ne, hslice_eq⟩ := pauliMeasureRotated_props j P hφ0
        obtain ⟨c, hc, hmin, hbw_c⟩ :=
          exists_propMinimal_of_bwNorm_lt_top hφ₂_ne (hbw_φ₂.symm ▸ hlt)
        have hdiff := (barnesWall_sliceFirst_props hmin.mem_barnesWallLattice).2.2
        have hsf1 : sliceFirst true (c • φ₂) = 0 := by
          ext x
          have h1x : (sliceFirst true φ₂).ofLp x = 0 := by
            rw [hslice_eq true]; exact congrArg (fun q : Qubits n ↦ q.ofLp x) hw0
          rw [sliceFirst_apply] at h1x
          simp [sliceFirst_apply, h1x]
        have hsf0_mem : sliceFirst false (c • φ₂) ∈ barnesWallLattice n := by
          rwa [hsf1, sub_zero] at hdiff
        have hsf0_norm : ‖sliceFirst false (c • φ₂)‖ ^ 2 = ‖c • φ₂‖ ^ 2 := by
          have h := norm_sq_eq_sliceFirst (c • φ₂)
          rw [hsf1, norm_zero, zero_pow two_ne_zero, add_zero] at h
          exact h.symm
        have hsf0_eq : sliceFirst false (c • φ₂) = c • pauliMeasureUnnorm j P false φ := by
          ext x
          rw [sliceFirst_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
            ← hslice_eq false]
          exact congrArg (c * ·) (sliceFirst_apply false φ₂ x).symm
        rw [← hbw_φ₂, hbw_c, ← hsf0_norm]
        have h1 := bwNorm_le_of_mem (φ := pauliMeasureUnnorm j P false φ) hc (hsf0_eq ▸ hsf0_mem)
        rwa [hsf0_eq]
      · rw [top_le_iff.mp (le_of_not_gt hlt)]; exact le_top
    · have hp0_pos : 0 < pauliMeasureProb j P false φ := lt_of_le_of_ne hp0_nn (Ne.symm hp0)
      have hp1_pos : 0 < pauliMeasureProb j P true φ := lt_of_le_of_ne hp1_nn (Ne.symm hp1)
      have hsum := bwNorm_pauli_measure_sum_le j P hφ0
      by_cases h0le : bwNorm (pauliMeasureUnnorm j P false φ) ≤ bwNorm φ
      · exact ⟨false, hp0_pos, h0le⟩
      · refine ⟨true, hp1_pos, ?_⟩
        by_contra h1gt
        push Not at h0le h1gt
        have hlt_add : bwNorm φ + bwNorm φ <
            bwNorm (pauliMeasureUnnorm j P false φ) + bwNorm (pauliMeasureUnnorm j P true φ) :=
          ENNReal.add_lt_add h0le h1gt
        rw [← two_mul] at hlt_add
        exact not_lt_of_ge hsum hlt_add

/-- Counterexample to the literal phrasing of Theorem `thm_magic_props` (vi) (`main.tex:219, 558`):
for `|φ'⟩ = (1+i)⁻¹|00⟩ + |01⟩ + (1+i)⁻¹|10⟩ ∈ BW₂`, we have `𝒩(|φ'⟩) = 2`, while measuring
qubit `0` in the `Z` basis gives `p₀ = 3/4, 𝒩(post₀) = 3` and `p₁ = 1/4, 𝒩(post₁) = 1`, so
`𝔼[𝒩(post)] = 5/2 > 2 = 𝒩(|φ'⟩)`. -/
theorem thm_magic_props_vi_literal_counterexample :
    ∃ φ : Qubits 2, ‖φ‖ = 1 ∧ bwNorm φ = 2 ∧
      pauliMeasureProb 0 .Z false φ = 3 / 4 ∧
      pauliMeasureProb 0 .Z true φ = 1 / 4 ∧
      bwNorm (pauliMeasureUnnorm 0 .Z false φ) = 3 ∧
      bwNorm (pauliMeasureUnnorm 0 .Z true φ) = 1 ∧
      bwNorm φ <
        ENNReal.ofReal (pauliMeasureProb 0 .Z false φ) *
          bwNorm (pauliMeasureUnnorm 0 .Z false φ) +
        ENNReal.ofReal (pauliMeasureProb 0 .Z true φ) *
          bwNorm (pauliMeasureUnnorm 0 .Z true φ) := by
  let φ' : Qubits 2 := WithLp.toLp 2 fun x : Fin 2 → Bool ↦
    match x 0, x 1 with
    | false, false => (1 + Complex.I)⁻¹
    | false, true => 1
    | true, false => (1 + Complex.I)⁻¹
    | true, true => 0
  have hsum2 {α : Type} [AddCommMonoid α] (f : (Fin 2 → Bool) → α) :
      ∑ x : Fin 2 → Bool, f x =
        f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
    let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
      { toFun := fun p ↦ ![p.1, p.2]
        invFun := fun x ↦ (x 0, x 1)
        left_inv := fun ⟨a, b⟩ ↦ rfl
        right_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]
    abel
  have hφ'_norm_sq : ‖φ'‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, hsum2]
    simp only [φ', Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_inv, inv_pow, norm_one_add_I_sq, norm_one, one_pow, norm_zero, zero_pow two_ne_zero]
    norm_num
  have hφ'_norm : ‖φ'‖ = Real.sqrt 2 := by
    rw [← hφ'_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hφ'_bw : φ' ∈ barnesWallLattice 2 := by
    rw [mem_barnesWallLattice_iff_ketTilde_inner]
    intro x
    have hx_eq : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hx_eq]
    have hinner_eval (a b : Bool) :
        (1 - Complex.I) ^ 2 * inner ℂ (ketTilde 2 ![a, b]) φ' =
          (1 - Complex.I) ^ 2 *
            (φ'.ofLp ![false, false] * star ((ketTilde 2 ![a, b]).ofLp ![false, false]) +
             φ'.ofLp ![false, true] * star ((ketTilde 2 ![a, b]).ofLp ![false, true]) +
             φ'.ofLp ![true, false] * star ((ketTilde 2 ![a, b]).ofLp ![true, false]) +
             φ'.ofLp ![true, true] * star ((ketTilde 2 ![a, b]).ofLp ![true, true])) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hsum2]
      rfl
    have hstar_inv : star ((1 + Complex.I)⁻¹) = (1 - Complex.I)⁻¹ := by
      rw [Complex.star_def, map_inv₀, map_add, map_one, Complex.conj_I, sub_eq_add_neg]
    cases x 0 <;> cases x 1
    · refine ⟨⟨-1, -1⟩, ?_⟩
      rw [hinner_eval, GaussianInt.toComplex_def']
      simp [φ', ketTildeBit_false_apply]
      field_simp [one_add_I_ne_zero]
      apply Complex.ext <;> simp [sq]
    · refine ⟨⟨1, -2⟩, ?_⟩
      rw [hinner_eval, GaussianInt.toComplex_def']
      simp [φ', ketTildeBit_false_apply, ketTildeBit_true_apply, hstar_inv]
      field_simp [one_add_I_ne_zero, one_sub_I_ne_zero]
      apply Complex.ext <;> simp <;> norm_num
    · refine ⟨⟨0, -2⟩, ?_⟩
      rw [hinner_eval, GaussianInt.toComplex_def']
      simp [φ', ketTildeBit_false_apply, ketTildeBit_true_apply, hstar_inv]
      field_simp [one_add_I_ne_zero, one_sub_I_ne_zero]
      apply Complex.ext <;> simp <;> norm_num
    · refine ⟨⟨2, -1⟩, ?_⟩
      rw [hinner_eval, GaussianInt.toComplex_def']
      simp [φ', ketTildeBit_true_apply, hstar_inv]
      field_simp [one_add_I_ne_zero, one_sub_I_ne_zero]
      apply Complex.ext <;> simp <;> norm_num
  have hφ'_ne : φ' ≠ 0 := norm_ne_zero_iff.mp (by rw [hφ'_norm]; positivity)
  have hφ'_min : IsPropMinimal φ' := by
    rw [lem_gcd_prop_min hφ'_bw hφ'_ne]
    intro d hd
    have h00 : bwDualCoord φ' hφ'_bw ![false, false] = ⟨-1, -1⟩ := by
      apply gaussianInt_toComplex_injective
      rw [bwDualCoord_spec hφ'_bw, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hsum2,
        GaussianInt.toComplex_def']
      simp [φ', ketTildeBit_false_apply]
      field_simp [one_add_I_ne_zero]
      apply Complex.ext <;> simp [sq]
    have h01 : bwDualCoord φ' hφ'_bw ![false, true] = ⟨1, -2⟩ := by
      apply gaussianInt_toComplex_injective
      rw [bwDualCoord_spec hφ'_bw, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hsum2,
        GaussianInt.toComplex_def']
      have hstar_inv : star ((1 + Complex.I)⁻¹) = (1 - Complex.I)⁻¹ := by
        rw [Complex.star_def, map_inv₀, map_add, map_one, Complex.conj_I, sub_eq_add_neg]
      simp [φ', ketTildeBit_false_apply, ketTildeBit_true_apply, hstar_inv]
      field_simp [one_add_I_ne_zero, one_sub_I_ne_zero]
      apply Complex.ext <;> simp <;> norm_num
    have hd1 : d.norm ∣ (⟨-1, -1⟩ : GaussianInt).norm := by
      rcases hd ![false, false] with ⟨q, hq⟩
      rw [h00] at hq
      exact ⟨q.norm, by rw [hq, Zsqrtd.norm_mul]⟩
    have hd2 : d.norm ∣ (⟨1, -2⟩ : GaussianInt).norm := by
      rcases hd ![false, true] with ⟨q, hq⟩
      rw [h01] at hq
      exact ⟨q.norm, by rw [hq, Zsqrtd.norm_mul]⟩
    have hn1 : (⟨-1, -1⟩ : GaussianInt).norm = 2 := by simp [Zsqrtd.norm]
    have hn2 : (⟨1, -2⟩ : GaussianInt).norm = 5 := by simp [Zsqrtd.norm]
    rw [hn1] at hd1
    rw [hn2] at hd2
    have hdn_nn : 0 ≤ d.norm := by rw [Zsqrtd.norm]; nlinarith [sq_nonneg d.re, sq_nonneg d.im]
    have hd1_nat : d.norm.natAbs ∣ 2 := Int.natAbs_dvd_natAbs.mpr hd1
    have hd2_nat : d.norm.natAbs ∣ 5 := Int.natAbs_dvd_natAbs.mpr hd2
    have hnat1 : d.norm.natAbs = 1 := by
      have h := Nat.dvd_gcd hd1_nat hd2_nat
      norm_num at h
      exact h
    rw [isUnit_gaussianInt_iff_norm_eq_one]
    omega
  have hbw_φ' : bwNorm φ' = 2 := by
    rw [bwNorm_eq_of_isPropMinimal hφ'_ne hφ'_min, hφ'_norm_sq]
    norm_num
  let φ : Qubits 2 := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • φ'
  have hc_ne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
  have hφ_norm : ‖φ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hφ'_norm,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']
  have hbw_φ : bwNorm φ = 2 := by rw [bwNorm_smul hc_ne, hbw_φ']
  have hm0 : moveToFirstEquiv (0 : Fin 2) = Equiv.refl (Fin 2) := by
    ext i; fin_cases i <;> rfl
  have hpost_eq (b : Bool) : pauliMeasureUnnorm 0 .Z b φ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • sliceFirst b φ' := by
    ext x
    simp only [pauliMeasureUnnorm, pauliBasisChange, map_one, unitaryEquiv_one, hm0,
      Equiv.refl_symm, Equiv.coe_refl, Function.comp_id, sliceFirst_apply, PiLp.smul_apply,
      smul_eq_mul, φ]
  have hs0_norm_sq : ‖sliceFirst false φ'‖ ^ 2 = 3 / 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum1 {α : Type} [AddCommMonoid α] (f : (Fin 1 → Bool) → α) :
        ∑ x : Fin 1 → Bool, f x = f (fun _ ↦ false) + f (fun _ ↦ true) := by
      let e : Bool ≃ (Fin 1 → Bool) :=
        ⟨fun b _ ↦ b, fun x ↦ x 0, fun _ ↦ rfl, fun x ↦ funext fun i ↦ by rw [Fin.eq_zero i]⟩
      rw [← e.sum_comp, Fintype.sum_bool, add_comm]; rfl
    rw [hsum1]
    simp [sliceFirst_apply, φ', norm_one_add_I_sq]
    norm_num
  have hs1_norm_sq : ‖sliceFirst true φ'‖ ^ 2 = 1 / 2 := by
    have h := norm_sq_eq_sliceFirst φ'
    linarith [hφ'_norm_sq, hs0_norm_sq]
  have hp0 : pauliMeasureProb 0 .Z false φ = 3 / 4 := by
    rw [pauliMeasureProb, hpost_eq, hφ_norm, one_pow, div_one, norm_smul, mul_pow,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by norm_num), hs0_norm_sq]
    norm_num
  have hp1 : pauliMeasureProb 0 .Z true φ = 1 / 4 := by
    rw [pauliMeasureProb, hpost_eq, hφ_norm, one_pow, div_one, norm_smul, mul_pow,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by norm_num), hs1_norm_sq]
    norm_num
  let v0 : Qubits 1 := (1 + Complex.I) • sliceFirst false φ'
  have hv0_bw : v0 ∈ barnesWallLattice 1 := (barnesWall_sliceFirst_props hφ'_bw).1
  have hv0_norm_sq : ‖v0‖ ^ 2 = 3 := by
    rw [norm_smul, mul_pow, norm_one_add_I_sq, hs0_norm_sq]; norm_num
  have hv0_ne : v0 ≠ 0 :=
    norm_ne_zero_iff.mp (fun h ↦ by rw [h] at hv0_norm_sq; norm_num at hv0_norm_sq)
  have hv0_min : IsPropMinimal v0 := by
    rw [lem_gcd_prop_min hv0_bw hv0_ne]
    intro d hd
    have hsum1 {α : Type} [AddCommMonoid α] (f : (Fin 1 → Bool) → α) :
        ∑ x : Fin 1 → Bool, f x = f (fun _ ↦ false) + f (fun _ ↦ true) := by
      let e : Bool ≃ (Fin 1 → Bool) :=
        ⟨fun b _ ↦ b, fun x ↦ x 0, fun _ ↦ rfl, fun x ↦ funext fun i ↦ by rw [Fin.eq_zero i]⟩
      rw [← e.sum_comp, Fintype.sum_bool, add_comm]; rfl
    have hc0 : bwDualCoord v0 hv0_bw (fun _ ↦ false) = ⟨1, -1⟩ := by
      apply gaussianInt_toComplex_injective
      rw [bwDualCoord_spec hv0_bw, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hsum1,
        GaussianInt.toComplex_def']
      simp only [v0, sliceFirst_apply, φ', Fin.cons_zero, PiLp.smul_apply, smul_eq_mul, pow_one,
        Pi.star_apply, ketTilde_apply, univ_unique, Fin.default_eq_zero, Fin.isValue,
        ketTildeBit_false_apply, Bool.false_eq_true, ↓reduceIte, prod_const_one, star_one,
        mul_one, prod_const, card_singleton, star_zero, mul_zero, add_zero, Int.cast_one,
        Int.reduceNeg, Int.cast_neg, neg_mul, one_mul]
      field_simp [one_add_I_ne_zero]
      apply Complex.ext
      · simp [Complex.normSq_apply]
      · simp [Complex.normSq_apply]; norm_num
    have hc1 : bwDualCoord v0 hv0_bw (fun _ ↦ true) = ⟨2, 1⟩ := by
      apply gaussianInt_toComplex_injective
      rw [bwDualCoord_spec hv0_bw, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hsum1,
        GaussianInt.toComplex_def']
      have hstar_inv : star ((1 + Complex.I)⁻¹) = (1 - Complex.I)⁻¹ := by
        rw [Complex.star_def, map_inv₀, map_add, map_one, Complex.conj_I, sub_eq_add_neg]
      simp [v0, sliceFirst_apply, φ', ketTilde_apply, ketTildeBit_true_apply, hstar_inv,
        mul_inv_cancel₀ one_add_I_ne_zero]
      field_simp [one_sub_I_ne_zero]
      apply Complex.ext <;> simp; norm_num
    have hd1 : d.norm ∣ (⟨1, -1⟩ : GaussianInt).norm := by
      rcases hd (fun _ ↦ false) with ⟨q, hq⟩
      rw [hc0] at hq; exact ⟨q.norm, by rw [hq, Zsqrtd.norm_mul]⟩
    have hd2 : d.norm ∣ (⟨2, 1⟩ : GaussianInt).norm := by
      rcases hd (fun _ ↦ true) with ⟨q, hq⟩
      rw [hc1] at hq; exact ⟨q.norm, by rw [hq, Zsqrtd.norm_mul]⟩
    have hn1 : (⟨1, -1⟩ : GaussianInt).norm = 2 := by simp [Zsqrtd.norm]
    have hn2 : (⟨2, 1⟩ : GaussianInt).norm = 5 := by simp [Zsqrtd.norm]
    rw [hn1] at hd1; rw [hn2] at hd2
    have hdn_nn : 0 ≤ d.norm := by rw [Zsqrtd.norm]; nlinarith [sq_nonneg d.re, sq_nonneg d.im]
    have hnat1 : d.norm.natAbs = 1 := by
      have h := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hd1) (Int.natAbs_dvd_natAbs.mpr hd2)
      norm_num at h; exact h
    rw [isUnit_gaussianInt_iff_norm_eq_one]; omega
  have hbw_post0 : bwNorm (pauliMeasureUnnorm 0 .Z false φ) = 3 := by
    rw [hpost_eq, bwNorm_smul hc_ne, ← bwNorm_smul one_add_I_ne_zero]
    change bwNorm v0 = 3
    rw [bwNorm_eq_of_isPropMinimal hv0_ne hv0_min, hv0_norm_sq]
    norm_num
  have hbw_post1 : bwNorm (pauliMeasureUnnorm 0 .Z true φ) = 1 := by
    have hs1_eq : (1 + Complex.I) • sliceFirst true φ' = ketZero 1 := by
      ext x
      cases hx : x 0
      · have hxf : x = fun _ ↦ false := funext fun i ↦ by rw [Fin.eq_zero i, hx]
        simp [sliceFirst_apply, φ', hxf, ketZero_eq_ket, ket_apply,
          mul_inv_cancel₀ one_add_I_ne_zero]
      · have hxt : x ≠ fun _ ↦ false := fun h ↦ by have := congrFun h 0; simp [hx] at this
        simp [sliceFirst_apply, φ', hx, hxt, ketZero_eq_ket, ket_apply]
    rw [hpost_eq, bwNorm_smul hc_ne, ← bwNorm_smul one_add_I_ne_zero, hs1_eq,
      bwNorm_eq_one_iff_isStabilizerStateUpToPhase (norm_ketZero 1)]
    exact (isStabilizerState_ketZero 1).upToPhase
  refine ⟨φ, hφ_norm, hbw_φ, hp0, hp1, hbw_post0, hbw_post1, ?_⟩
  rw [hbw_φ, hp0, hp1, hbw_post0, hbw_post1]
  have hrhs : ENNReal.ofReal (3 / 4) * 3 + ENNReal.ofReal (1 / 4) * 1 = ENNReal.ofReal (5 / 2) := by
    rw [show (3 : ENNReal) = ENNReal.ofReal 3 by norm_num,
      show (1 : ENNReal) = ENNReal.ofReal 1 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [hrhs, show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)

/-- Theorem `thm_magic_props` (`main.tex:210-222, 548-595`): bundled summary of all seven
magic-monotone properties of `𝒩` and `𝒩_δ`, with the sharp unweighted-sum repair for (vi)
(since the literal expectation bound is refuted by `thm_magic_props_vi_literal_counterexample`). -/
theorem thm_magic_props :
    (∀ {n : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ}, U ∈ cliffordGroup n →
      ∀ (φ : Qubits n) (δ : ℝ),
        bwNorm (unitaryEquiv U φ) = bwNorm φ ∧
          approxBwNorm δ (unitaryEquiv U φ) = approxBwNorm δ φ) ∧
    (∀ {n : ℕ} {φ : Qubits n}, ‖φ‖ = 1 →
      1 ≤ bwNorm φ ∧ (bwNorm φ = 1 ↔ IsStabilizerStateUpToPhase φ)) ∧
    (∀ {n m : ℕ} {φ : Qubits n} {ψ : Qubits m},
      φ ≠ 0 → ψ ≠ 0 → bwNorm φ < ⊤ → bwNorm ψ < ⊤ →
        bwNorm (tensorState φ ψ) = bwNorm φ * bwNorm ψ) ∧
    (∀ {m : ℕ} {φ : Qubits m}, ‖φ‖ = 1 → ¬ IsStabilizerStateUpToPhase φ →
      ∃ c : ℝ, 0 < c ∧
        ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (c * (k : ℝ))) ≤ bwNorm (tensorPower φ k)) ∧
    (∀ {n : ℕ} (j : Fin (n + 1)) (P : PauliBasis) {φ : Qubits (n + 1)},
      φ ≠ 0 → bwNorm φ < ⊤ →
        pauliMeasureProb j P false φ = pauliMeasureProb j P true φ →
        ∀ b : Bool,
          bwNorm (pauliMeasureUnnorm j P b φ) ≤ bwNorm φ ∧
            ∃ k : ℕ, 1 ≤ k ∧ bwNorm φ = (k : ENNReal) * bwNorm (pauliMeasureUnnorm j P b φ)) ∧
    (∀ {n : ℕ} (j : Fin (n + 1)) (P : PauliBasis) {φ : Qubits (n + 1)},
      φ ≠ 0 →
        bwNorm (pauliMeasureUnnorm j P false φ) + bwNorm (pauliMeasureUnnorm j P true φ) ≤
          2 * bwNorm φ) ∧
    (∀ {n : ℕ} (φ : Qubits n),
      bwNorm φ = ⊤ ∨
        ∃ c : GaussianInt, ((bwNorm φ).toReal : ℂ) = (c : ℂ) / (1 + Complex.I) ^ n) :=
  ⟨fun {_ _} hU φ δ ↦ ⟨bwNorm_clifford hU φ, approxBwNorm_clifford δ hU φ⟩,
   fun {_ _} hφ ↦ ⟨one_le_bwNorm (norm_ne_zero_iff.mp (by rw [hφ]; norm_num)),
     bwNorm_eq_one_iff_isStabilizerStateUpToPhase hφ⟩,
   fun {_ _ _ _} hφ0 hψ0 hφ hψ ↦ bwNorm_tensorState hφ0 hψ0 hφ hψ,
   fun {_ _} hφ hns ↦ bwNorm_tensorPower_exp_growth hφ hns,
   fun {_} j P {_} hφ0 hlt hunif b ↦ bwNorm_uniform_pauli_measure j P hφ0 hlt hunif b,
   fun {_} j P {_} hφ0 ↦ bwNorm_pauli_measure_sum_le j P hφ0,
   fun {_} φ ↦ bwNorm_eq_top_or_gaussianInt_div φ⟩


/-! ### Section 4.2: Lattice Approximation and `𝒩_{δ + δ₀}` vs. `χ_δ` (`main.tex:598-660`) -/

/-- Lemma (`main.tex:599-604`): in any real inner product space, every vector in the `ℝ`-span of
`k` unit vectors `v₁, ..., v_k` lies within Euclidean distance `√k` of the `ℤ`-lattice they
generate. -/
theorem lem_z_lattice_approx {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (v : Fin k → E) (hv : ∀ i, ‖v i‖ = 1) (c : Fin k → ℝ) :
    ∃ a : Fin k → ℤ, ‖(∑ i, c i • v i) - (∑ i, (a i : ℝ) • v i)‖ ≤ Real.sqrt k := by
  suffices h : ∃ ε : Fin k → ℤ,
      ‖∑ i : Fin k, (Int.fract (c i) - (ε i : ℝ)) • v i‖ ^ 2 ≤ (k : ℝ) by
    rcases h with ⟨ε, hε⟩
    refine ⟨fun i ↦ ⌊c i⌋ + ε i, ?_⟩
    have hdiff : (∑ i : Fin k, c i • v i) - (∑ i : Fin k, ((⌊c i⌋ + ε i : ℤ) : ℝ) • v i) =
        ∑ i : Fin k, (Int.fract (c i) - (ε i : ℝ)) • v i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul]
      congr 1
      simp only [Int.fract, Int.cast_add]
      ring
    rw [hdiff]
    exact Real.le_sqrt_of_sq_le hε
  induction k with
  | zero =>
    refine ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨ε', hε'⟩ := ih (fun i ↦ v i.castSucc) (fun i ↦ hv i.castSucc) (fun i ↦ c i.castSucc)
    let u : E := ∑ i : Fin k, (Int.fract (c i.castSucc) - (ε' i : ℝ)) • v i.castSucc
    let x : ℝ := Int.fract (c (Fin.last k))
    let w : E := v (Fin.last k)
    have hx0 : 0 ≤ x := Int.fract_nonneg _
    have hx1 : x < 1 := Int.fract_lt_one _
    have hw : ‖w‖ = 1 := hv (Fin.last k)
    have hcomb : (1 - x) * ‖u + x • w‖ ^ 2 + x * ‖u + (x - 1) • w‖ ^ 2 =
        ‖u‖ ^ 2 + x * (1 - x) * ‖w‖ ^ 2 := by
      have h1 := norm_add_sq_real u (x • w)
      have h2 := norm_add_sq_real u ((x - 1) • w)
      rw [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1 h2
      rw [h1, h2]
      ring
    have hcomb_le : (1 - x) * ‖u + x • w‖ ^ 2 + x * ‖u + (x - 1) • w‖ ^ 2 ≤ (k : ℝ) + 1 := by
      rw [hcomb, hw, one_pow, mul_one]
      have hx_quad : x * (1 - x) ≤ 1 := by nlinarith
      linarith
    have hchoice : ‖u + x • w‖ ^ 2 ≤ (k : ℝ) + 1 ∨ ‖u + (x - 1) • w‖ ^ 2 ≤ (k : ℝ) + 1 := by
      by_contra hboth
      push Not at hboth
      have hgt1 : (1 - x) * ((k : ℝ) + 1) < (1 - x) * ‖u + x • w‖ ^ 2 :=
        mul_lt_mul_of_pos_left hboth.1 (by linarith)
      have hgt2 : x * ((k : ℝ) + 1) ≤ x * ‖u + (x - 1) • w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hboth.2.le hx0
      linarith
    rcases hchoice with h0 | h1
    · refine ⟨Fin.snoc ε' 0, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simpa [u, x, w, Nat.cast_succ] using h0
    · refine ⟨Fin.snoc ε' 1, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simpa [u, x, w, Nat.cast_succ] using h1

/-- Corollary `cor_vec_latt_approx` (`main.tex:635-646`): every vector in the `ℂ`-span of `k` unit
vectors `v₁, ..., v_k` in `Qubits n` lies within Euclidean distance `√(2k)` of the `ℤ[i]`-lattice
they generate. -/
theorem cor_vec_latt_approx {n k : ℕ} (v : Fin k → Qubits n) (hv : ∀ i, ‖v i‖ = 1)
    (c : Fin k → ℂ) :
    ∃ a : Fin k → GaussianInt,
      ‖(∑ i, c i • v i) - (∑ i, (a i : ℂ) • v i)‖ ≤ Real.sqrt (2 * k) := by
  let eR : Qubits n →ₗᵢ[ℝ] EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool)) :=
    { toLinearMap :=
        (TauCeti.complexToRealEuclidean (Fin n → Bool)).toLinearMap.comp
          ((WithLp.linearEquiv 2 ℂ ((Fin n → Bool) → ℂ)).toLinearMap.restrictScalars ℝ)
      norm_map' := fun x ↦ by
        have hsq : ‖TauCeti.complexToRealEuclidean (Fin n → Bool) x.ofLp‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, TauCeti.inner_complexToRealEuclidean]
          have h1 : (star x.ofLp ⬝ᵥ x.ofLp).re = (inner ℂ x x).re := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
            congr 1; refine Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
          rw [h1, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
            Complex.ofReal_re]
        change ‖TauCeti.complexToRealEuclidean (Fin n → Bool) x.ofLp‖ = ‖x‖
        nlinarith [norm_nonneg (TauCeti.complexToRealEuclidean (Fin n → Bool) x.ofLp),
          norm_nonneg x] }
  let eqv : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
    finSumFinEquiv.trans (finCongr (by omega : k + k = 2 * k))
  let wR : Fin (2 * k) → EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool)) := fun idx ↦
    match eqv.symm idx with
    | Sum.inl i => eR (v i)
    | Sum.inr i => eR (Complex.I • v i)
  let cR : Fin (2 * k) → ℝ := fun idx ↦
    match eqv.symm idx with
    | Sum.inl i => (c i).re
    | Sum.inr i => (c i).im
  have hwR_norm : ∀ idx, ‖wR idx‖ = 1 := fun idx ↦ by
    dsimp only [wR]
    cases eqv.symm idx with
    | inl i => rw [eR.norm_map, hv i]
    | inr i => rw [eR.norm_map, norm_smul, Complex.norm_I, one_mul, hv i]
  obtain ⟨aR, haR⟩ := lem_z_lattice_approx wR hwR_norm cR
  let a : Fin k → GaussianInt := fun i ↦ ⟨aR (eqv (Sum.inl i)), aR (eqv (Sum.inr i))⟩
  refine ⟨a, ?_⟩
  have hsum_c : ∑ idx : Fin (2 * k), cR idx • wR idx = eR (∑ i : Fin k, c i • v i) := by
    rw [← eqv.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [cR, wR, Equiv.symm_apply_apply]
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    have hre : ((c i).re : ℂ) • v i + ((c i).im : ℂ) • (Complex.I • v i) = c i • v i := by
      rw [smul_smul, ← add_smul, Complex.re_add_im]
    simpa [Complex.real_smul] using hre
  have hsum_a : ∑ idx : Fin (2 * k), (aR idx : ℝ) • wR idx =
      eR (∑ i : Fin k, (a i : ℂ) • v i) := by
    rw [← eqv.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [wR, Equiv.symm_apply_apply]
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    change (((aR (eqv (Sum.inl i)) : ℤ) : ℝ) : ℂ) • v i +
        (((aR (eqv (Sum.inr i)) : ℤ) : ℝ) : ℂ) • (Complex.I • v i) = (a i : ℂ) • v i
    rw [Complex.ofReal_intCast, Complex.ofReal_intCast, smul_smul, ← add_smul,
      GaussianInt.toComplex_def']
  rw [hsum_c, hsum_a, ← map_sub, eR.norm_map, Nat.cast_mul, Nat.cast_ofNat] at haR
  exact haR

/-- Theorem `thm_monotone_vs_rank` (`main.tex:236-238, 648-660`): for every unit state `φ`,
`δ ≥ 0`, and `δ₀ > 0`, `𝒩_{δ + δ₀}(|φ⟩) ≤ 2 χ_δ(|φ⟩) / δ₀²`. -/
theorem thm_monotone_vs_rank {n : ℕ} {φ : Qubits n} (hφ : ‖φ‖ = 1)
    {δ δ₀ : ℝ} (hδ : 0 ≤ δ) (hδ₀ : 0 < δ₀) :
    approxBwNorm (δ + δ₀) φ ≤ ENNReal.ofReal (2 * (approxStabilizerRank δ φ : ℝ) / δ₀ ^ 2) := by
  obtain ⟨σ, hσ_norm, hσ_rk, hσ_dist⟩ := exists_witness_of_approxStabilizerRank hδ hφ
  set k : ℕ := approxStabilizerRank δ φ
  have hσ0 : σ ≠ 0 := norm_ne_zero_iff.mp (by rw [hσ_norm]; norm_num)
  have hk_pos : 0 < k := hσ_rk ▸ stabilizerRank_pos hσ0
  obtain ⟨s, coeff, hs, -, hσ_dec⟩ := exists_linearIndependent_stabilizerDecomp σ
  have hphase : ∀ i : Fin (stabilizerRank σ), ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω • s i ∈ barnesWallLattice n :=
    fun i ↦ isStabilizerState_mem_barnesWallLattice_upToPhase (hs i)
  choose ω hω hω_bw using hphase
  let s' : Fin (stabilizerRank σ) → Qubits n := fun i ↦ ω i • s i
  let c' : Fin (stabilizerRank σ) → ℂ := fun i ↦ (ω i)⁻¹ * coeff i
  have hs'_norm : ∀ i, ‖s' i‖ = 1 := fun i ↦ by
    rw [norm_smul, hω i, (hs i).norm_eq_one, mul_one]
  have hσ_dec' : σ = ∑ i, c' i • s' i := by
    calc σ = ∑ i, coeff i • s i := hσ_dec
      _ = ∑ i, c' i • s' i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hω0 : ω i ≠ 0 := norm_ne_zero_iff.mp (by rw [hω i]; norm_num)
        dsimp only [s', c']
        rw [smul_smul, mul_assoc, mul_comm (coeff i), ← mul_assoc, inv_mul_cancel₀ hω0, one_mul]
  let c : ℝ := Real.sqrt (2 * k) / δ₀
  have hc_pos : 0 < c := by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    positivity
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  obtain ⟨a, ha⟩ := cor_vec_latt_approx s' hs'_norm (fun i ↦ (c : ℂ) * c' i)
  let v : Qubits n := ∑ i, (a i : ℂ) • s' i
  have hv_bw : v ∈ barnesWallLattice n :=
    (barnesWallLattice n).sum_mem fun i _ ↦ gaussianInt_smul_mem_barnesWallLattice (a i) (hω_bw i)
  have hcσ_eq : (c : ℂ) • σ = ∑ i, ((c : ℂ) * c' i) • s' i := by
    calc (c : ℂ) • σ = (c : ℂ) • ∑ i, c' i • s' i := congrArg ((c : ℂ) • ·) hσ_dec'
      _ = ∑ i, (c : ℂ) • (c' i • s' i) := Finset.smul_sum
      _ = ∑ i, ((c : ℂ) * c' i) • s' i :=
        Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
  have ha' : ‖(c : ℂ) • σ - v‖ ≤ Real.sqrt (2 * (k : ℝ)) := by
    have h1 : ‖(c : ℂ) • σ - v‖ ≤ Real.sqrt (2 * (stabilizerRank σ : ℝ)) := by
      simpa only [hcσ_eq, v] using ha
    rwa [hσ_rk] at h1
  let ψ : Qubits n := ((c⁻¹ : ℝ) : ℂ) • v - φ
  have hmem_v : (c : ℂ) • (φ + ψ) ∈ barnesWallLattice n := by
    have heq : (c : ℂ) • (φ + ψ) = v := by
      dsimp only [ψ]
      rw [add_sub_cancel, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne',
        Complex.ofReal_one, one_smul]
    rwa [heq]
  have hψ_dist : ‖ψ‖ ≤ (δ + δ₀) * ‖φ‖ := by
    rw [hφ, mul_one]
    have h1 : ψ = ((c⁻¹ : ℝ) : ℂ) • (v - (c : ℂ) • σ) + (σ - φ) := by
      dsimp only [ψ]
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne',
        Complex.ofReal_one, one_smul]
      abel
    calc ‖ψ‖ ≤ ‖((c⁻¹ : ℝ) : ℂ) • (v - (c : ℂ) • σ)‖ + ‖σ - φ‖ := by
          rw [h1]; exact norm_add_le _ _
      _ = c⁻¹ * ‖(c : ℂ) • σ - v‖ + ‖φ - σ‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
            norm_sub_rev v, norm_sub_rev σ]
      _ ≤ c⁻¹ * Real.sqrt (2 * k) + δ :=
          add_le_add (mul_le_mul_of_nonneg_left ha' (inv_nonneg.mpr hc_pos.le)) hσ_dist
      _ = δ + δ₀ := by
          dsimp only [c]
          have hsq_pos : 0 < Real.sqrt (2 * (k : ℝ)) := by
            have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
            positivity
          field_simp [hδ₀.ne', hsq_pos.ne']
          ring
  have hbound := approxBwNorm_le_of_witness hc_ne hψ_dist hmem_v
  have hnorm_c : ‖(c : ℂ) • φ‖ ^ 2 = 2 * (k : ℝ) / δ₀ ^ 2 := by
    rw [norm_smul, hφ, mul_one, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    dsimp only [c]
    rw [div_pow, Real.sq_sqrt (by positivity)]
  rwa [hnorm_c] at hbound

end Papers.arxiv_2503_04101

end
