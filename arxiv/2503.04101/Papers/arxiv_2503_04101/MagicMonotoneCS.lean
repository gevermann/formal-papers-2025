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

public import Papers.arxiv_2503_04101.MagicMonotoneMeasure
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relating the Barnes–Wall Monotone `𝒩` to `CS`-Count for Exact State Preparation

This module formalizes Section 4.3 (`main.tex:663-686`) and Theorem `thm_monotone_CS_count`
(`main.tex:226-232`):
- `bwNorm_ketCS`: `𝒩(|CS⟩) = 2` (`main.tex:672`).
- `bwNorm_gateCS_divides`: explicit `CS`-gate injection gadget using `|CS⟩`, two `CNOT` gates,
  and two uniform single-qubit `Z`-basis measurements (`main.tex:665-671`), proving
  `∃ k ≥ 1, 2 * 𝒩(|ψ⟩) = k * 𝒩(CS_{i,j}|ψ⟩)`.
- `CliffordCSCircuit` and `thm_monotone_CS_count_unitary` / `thm_monotone_CS_count_unitary_ancilla`:
  any state `|φ⟩` prepared exactly from `|0⟩^{⊗ n}` (with optional clean `|0⟩` ancillas) by
  Clifford operations and `m` `CS` gates without intermediate measurements satisfies
  `∃ d : ℕ, 𝒩(|φ⟩) = d ∧ d ∣ 2 ^ m`.
- `AdaptiveCliffordCSProg` and `thm_monotone_CS_count_adaptive`: with intermediate adaptive
  single-qubit Pauli measurements and ancillas, `𝒩(|φ⟩) ≤ 2 ^ m`.
- `thm_monotone_CS_count_tight`: tightness witness preparing `|CS⟩^{⊗ m}` with `m` `CS` gates
  achieving `𝒩(|CS⟩^{⊗ m}) = 2 ^ m`.
-/

public section

namespace Papers.arxiv_2503_04101

open Cslib.Quantum Matrix Finset

/-! ### Barnes–Wall Norm of the Magic State `|CS⟩` (`main.tex:672`) -/

/-- Exact Barnes–Wall norm of the two-qubit magic state `|CS⟩`: `𝒩(|CS⟩) = 2`
(`main.tex:229, 672`). -/
theorem bwNorm_ketCS : bwNorm ketCS = 2 := by
  let v : Qubits 2 := (1 + Complex.I) • ketCS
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
  have hv_norm_sq : ‖v‖ ^ 2 = 2 := by
    dsimp only [v]
    rw [norm_smul, mul_pow, norm_one_add_I_sq, norm_ketCS, one_pow, mul_one]
  have hv_ne : v ≠ 0 :=
    norm_ne_zero_iff.mp (fun h ↦ by rw [h] at hv_norm_sq; norm_num at hv_norm_sq)
  have hstar_inv : star ((1 + Complex.I)⁻¹) = (1 - Complex.I)⁻¹ := by
    rw [Complex.star_def, map_inv₀, map_add, map_one, Complex.conj_I, sub_eq_add_neg]
  have hv_bw : v ∈ barnesWallLattice 2 := by
    rw [mem_barnesWallLattice_iff_ketTilde_inner]
    intro x
    have hx_eq : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hx_eq]
    have hinner_eval (a b : Bool) :
        (1 - Complex.I) ^ 2 * inner ℂ (ketTilde 2 ![a, b]) v =
          (1 - Complex.I) ^ 2 *
            (v.ofLp ![false, false] * star ((ketTilde 2 ![a, b]).ofLp ![false, false]) +
             v.ofLp ![false, true] * star ((ketTilde 2 ![a, b]).ofLp ![false, true]) +
             v.ofLp ![true, false] * star ((ketTilde 2 ![a, b]).ofLp ![true, false]) +
             v.ofLp ![true, true] * star ((ketTilde 2 ![a, b]).ofLp ![true, true])) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hsum2]
      rfl
    cases x 0 <;> cases x 1
    · refine ⟨⟨1, -1⟩, ?_⟩
      rw [hinner_eval, GaussianInt.toComplex_def']
      simp only [v, PiLp.smul_apply, smul_eq_mul, ketCS_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Bool.false_and, Bool.and_true, ↓reduceIte, ketTilde_apply,
        Fin.prod_univ_two, ketTildeBit_false_apply, Bool.false_eq_true, mul_one, mul_zero,
        star_one, star_zero, add_zero, Int.cast_one, Int.reduceNeg, Int.cast_neg,
        neg_mul, one_mul]
      apply Complex.ext <;> simp [sq] <;> norm_num
    · refine ⟨⟨2, 0⟩, ?_⟩
      rw [hinner_eval, GaussianInt.toComplex_def']
      simp [v, ketTildeBit_false_apply, ketTildeBit_true_apply, hstar_inv]
      field_simp [one_sub_I_ne_zero]
      apply Complex.ext <;> simp <;> norm_num
    · refine ⟨⟨2, 0⟩, ?_⟩
      rw [hinner_eval, GaussianInt.toComplex_def']
      simp [v, ketTildeBit_false_apply, ketTildeBit_true_apply, hstar_inv]
      field_simp [one_sub_I_ne_zero]
      apply Complex.ext <;> simp <;> norm_num
    · refine ⟨⟨1, 2⟩, ?_⟩
      rw [hinner_eval, GaussianInt.toComplex_def']
      simp [v, ketTildeBit_true_apply, hstar_inv]
      field_simp [one_sub_I_ne_zero]
      apply Complex.ext <;> simp <;> norm_num
  have hv_min : IsPropMinimal v := by
    rw [lem_gcd_prop_min hv_bw hv_ne]
    intro d hd
    have h00 : bwDualCoord v hv_bw ![false, false] = ⟨1, -1⟩ := by
      apply gaussianInt_toComplex_injective
      rw [bwDualCoord_spec hv_bw, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hsum2,
        GaussianInt.toComplex_def']
      simp only [v, PiLp.smul_apply, smul_eq_mul, ketCS_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Bool.false_and, ↓reduceIte, Pi.star_apply, ketTilde_apply,
        Fin.prod_univ_two, ketTildeBit_false_apply, Bool.false_eq_true, mul_one, mul_zero,
        star_one, star_zero, add_zero, Int.cast_one, Int.reduceNeg, Int.cast_neg,
        neg_mul, one_mul]
      apply Complex.ext <;> simp [sq] <;> norm_num
    have h11 : bwDualCoord v hv_bw ![true, true] = ⟨1, 2⟩ := by
      apply gaussianInt_toComplex_injective
      rw [bwDualCoord_spec hv_bw, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hsum2,
        GaussianInt.toComplex_def']
      simp [v, ketTildeBit_true_apply, hstar_inv]
      field_simp [one_sub_I_ne_zero]
      apply Complex.ext <;> simp <;> norm_num
    have hd1 : d.norm ∣ (⟨1, -1⟩ : GaussianInt).norm := by
      rcases hd ![false, false] with ⟨q, hq⟩
      rw [h00] at hq
      exact ⟨q.norm, by rw [hq, Zsqrtd.norm_mul]⟩
    have hd2 : d.norm ∣ (⟨1, 2⟩ : GaussianInt).norm := by
      rcases hd ![true, true] with ⟨q, hq⟩
      rw [h11] at hq
      exact ⟨q.norm, by rw [hq, Zsqrtd.norm_mul]⟩
    have hn1 : (⟨1, -1⟩ : GaussianInt).norm = 2 := by simp [Zsqrtd.norm]
    have hn2 : (⟨1, 2⟩ : GaussianInt).norm = 5 := by simp [Zsqrtd.norm]
    rw [hn1] at hd1
    rw [hn2] at hd2
    have hdn_nn : 0 ≤ d.norm := by rw [Zsqrtd.norm]; nlinarith [sq_nonneg d.re, sq_nonneg d.im]
    have hnat1 : d.norm.natAbs = 1 := by
      have h := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hd1) (Int.natAbs_dvd_natAbs.mpr hd2)
      norm_num at h
      exact h
    rw [isUnit_gaussianInt_iff_norm_eq_one]
    omega
  rw [← bwNorm_smul one_add_I_ne_zero ketCS]
  change bwNorm v = 2
  rw [bwNorm_eq_of_isPropMinimal hv_ne hv_min, hv_norm_sq]
  norm_num

/-! ### Explicit `CS`-Gate Injection Gadget (`main.tex:665-671`) -/

/-- Action of a `CS` gate on `𝒩` via the magic-state injection gadget (`main.tex:665-683`):
injecting `|CS⟩` with two `CNOT` gates and two uniform `Z`-basis measurements yields
`∃ k ≥ 1, 2 * 𝒩(|ψ⟩) = k * 𝒩(CS_A |ψ⟩)`. -/
theorem bwNorm_gateCS_divides {n : ℕ} (A : Fin 2 ↪ Fin n) {ψ : Qubits n}
    (hψ0 : ψ ≠ 0) (hlt : bwNorm ψ < ⊤) :
    bwNorm (unitaryEquiv (place A gateCS) ψ) ≤ 2 * bwNorm ψ ∧
      ∃ k : ℕ, 1 ≤ k ∧ 2 * bwNorm ψ = (k : ENNReal) * bwNorm (unitaryEquiv (place A gateCS) ψ) := by
  let Φ : Qubits (n + 2) := tensorState ψ ketCS
  have hketCS_ne : ketCS ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_ketCS]; norm_num)
  have hketCS_lt : bwNorm ketCS < ⊤ := by rw [bwNorm_ketCS]; exact ENNReal.ofNat_lt_top
  have hΦ0 : Φ ≠ 0 := by
    have hnorm : ‖Φ‖ = ‖ψ‖ * ‖ketCS‖ := norm_tensorState ψ ketCS
    exact norm_ne_zero_iff.mp (by rw [hnorm, norm_ketCS, mul_one]; exact norm_ne_zero_iff.mpr hψ0)
  have hbw_Φ : bwNorm Φ = 2 * bwNorm ψ := by
    rw [bwNorm_tensorState hψ0 hketCS_ne hlt hketCS_lt, bwNorm_ketCS, mul_comm]
  have hΦ_lt : bwNorm Φ < ⊤ := by
    rw [hbw_Φ]
    exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top hlt
  let emb₁ : Fin 2 ↪ Fin (n + 2) :=
    { toFun := ![Fin.castAdd 2 (A 0), Fin.natAdd n (0 : Fin 2)]
      inj' := fun a b hab ↦ by
        have hlt0 := (A 0).isLt
        fin_cases a <;> fin_cases b <;> try rfl
        · exfalso; have h := congrArg Fin.val hab; dsimp at h; omega
        · exfalso; have h := congrArg Fin.val hab; dsimp at h; omega }
  let emb₂ : Fin 2 ↪ Fin (n + 2) :=
    { toFun := ![Fin.castAdd 2 (A 1), Fin.natAdd n (1 : Fin 2)]
      inj' := fun a b hab ↦ by
        have hlt1 := (A 1).isLt
        fin_cases a <;> fin_cases b <;> try rfl
        · exfalso; have h := congrArg Fin.val hab; dsimp at h; omega
        · exfalso; have h := congrArg Fin.val hab; dsimp at h; omega }
  let C : Matrix.unitaryGroup (Fin (n + 2) → Bool) ℂ :=
    place emb₂ gateCX * place emb₁ gateCX
  have hC : C ∈ cliffordGroup (n + 2) :=
    (cliffordGroup (n + 2)).mul_mem (place_gateCX_mem_cliffordGroup emb₂)
      (place_gateCX_mem_cliffordGroup emb₁)
  let Φ' : Qubits (n + 2) := unitaryEquiv C Φ
  have hΦ'0 : Φ' ≠ 0 := by
    intro h0
    have := (unitaryEquiv C).norm_map Φ
    rw [show (unitaryEquiv C) Φ = 0 from h0, norm_zero] at this
    exact hΦ0 (norm_eq_zero.mp this.symm)
  have hbw_Φ' : bwNorm Φ' = 2 * bwNorm ψ := by
    rw [bwNorm_clifford hC, hbw_Φ]
  have hΦ'_lt : bwNorm Φ' < ⊤ := hbw_Φ'.symm ▸ (hbw_Φ ▸ hΦ_lt)
  have hΦ'_apply (x : Fin n → Bool) (a b : Bool) :
      Φ'.ofLp (Fin.snoc (Fin.snoc x a) b) =
        ψ.ofLp x * ((2 : ℂ)⁻¹ *
          if (a ^^ x (A 0)) && (b ^^ x (A 1)) then Complex.I else 1) := by
    dsimp only [Φ', C]
    rw [unitaryEquiv_mul, unitaryEquiv_place_gateCX, unitaryEquiv_place_gateCX]
    dsimp only [Φ]
    rw [tensorState_apply, ketCS_apply]
    have hA0_ne_n0 : Fin.castAdd 2 (A 0) ≠ Fin.natAdd n 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hA0_ne_n1 : Fin.castAdd 2 (A 0) ≠ Fin.natAdd n 1 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hA1_ne_n0 : Fin.castAdd 2 (A 1) ≠ Fin.natAdd n 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hA1_ne_n1 : Fin.castAdd 2 (A 1) ≠ Fin.natAdd n 1 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hn0_ne_n1 : Fin.natAdd n (0 : Fin 2) ≠ Fin.natAdd n (1 : Fin 2) := by
      intro h; have := congrArg Fin.val h; simp at this
    have hcast_eq (i : Fin n) :
        Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) x a) b (Fin.castAdd 2 i) =
          x i := by
      have h1 : Fin.castAdd 2 i = (Fin.castSucc (Fin.castSucc i)) := by ext; simp
      rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hn0_eq :
        Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) x a) b
          (Fin.natAdd n (0 : Fin 2)) = a := by
      have h1 : Fin.natAdd n (0 : Fin 2) = (Fin.last n).castSucc := by ext; simp
      rw [h1, Fin.snoc_castSucc, Fin.snoc_last]
    have hn1_eq :
        Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) x a) b
          (Fin.natAdd n (1 : Fin 2)) = b := by
      have h1 : Fin.natAdd n (1 : Fin 2) = Fin.last (n + 1) := by ext; simp
      rw [h1, Fin.snoc_last]
    let y₀ : Fin (n + 2) → Bool :=
      Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) x a) b
    let y₁ : Fin (n + 2) → Bool :=
      Function.update y₀ (emb₂ 1) (y₀ (emb₂ 1) ^^ y₀ (emb₂ 0))
    let y₂ : Fin (n + 2) → Bool :=
      Function.update y₁ (emb₁ 1) (y₁ (emb₁ 1) ^^ y₁ (emb₁ 0))
    have hleft : (fun i : Fin n ↦ y₂ (Fin.castAdd 2 i)) = x := by
      funext i
      have hi_lt := i.isLt
      have hi0 : Fin.castAdd 2 i ≠ emb₁ 1 := by
        intro h
        have hv : (Fin.castAdd 2 i).val = (Fin.natAdd n (0 : Fin 2)).val := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      have hi1 : Fin.castAdd 2 i ≠ emb₂ 1 := by
        intro h
        have hv : (Fin.castAdd 2 i).val = (Fin.natAdd n (1 : Fin 2)).val := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      dsimp only [y₂, y₁]
      rw [Function.update_of_ne hi0, Function.update_of_ne hi1]
      exact hcast_eq i
    have hright0 : y₂ (Fin.natAdd n 0) = (a ^^ x (A 0)) := by
      have he11 : emb₁ 1 = Fin.natAdd n (0 : Fin 2) := rfl
      have he10 : emb₁ 0 = Fin.castAdd 2 (A 0) := rfl
      have he21 : emb₂ 1 = Fin.natAdd n (1 : Fin 2) := rfl
      dsimp only [y₂, y₁]
      rw [he11, he10, he21, Function.update_self, Function.update_of_ne hn0_ne_n1,
        Function.update_of_ne hA0_ne_n1]
      exact congrArg₂ Bool.xor hn0_eq (hcast_eq (A 0))
    have hright1 : y₂ (Fin.natAdd n 1) = (b ^^ x (A 1)) := by
      have he11 : emb₁ 1 = Fin.natAdd n (0 : Fin 2) := rfl
      have he21 : emb₂ 1 = Fin.natAdd n (1 : Fin 2) := rfl
      have he20 : emb₂ 0 = Fin.castAdd 2 (A 1) := rfl
      dsimp only [y₂, y₁]
      rw [he11, he21, he20, Function.update_of_ne hn0_ne_n1.symm, Function.update_self]
      exact congrArg₂ Bool.xor hn1_eq (hcast_eq (A 1))
    change ψ.ofLp (fun i : Fin n ↦ y₂ (Fin.castAdd 2 i)) *
        ((2 : ℂ)⁻¹ * if y₂ (Fin.natAdd n 0) && y₂ (Fin.natAdd n 1) then Complex.I else 1) = _
    rw [hleft, hright0, hright1]
  have hnorm_phase (u : Bool) : ‖(if u then Complex.I else (1 : ℂ))‖ = 1 := by
    cases u <;> simp
  -- Step 1: measure qubit `Fin.last (n + 1)` in `Z` basis (uniform probability `1/2`).
  have hnorm_meas1 (b : Bool) :
      ‖pauliMeasureUnnorm (Fin.last (n + 1)) .Z b Φ'‖ ^ 2 = (1 / 2) * ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    let eS : ((Fin n → Bool) × Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun y ↦ (fun i ↦ y i.castSucc, y (Fin.last n))
        left_inv := fun ⟨x, a⟩ ↦ Prod.ext (funext fun i ↦ by simp) (by simp)
        right_inv := fun y ↦ funext fun i ↦ by
          refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp }
    rw [← eS.sum_comp, Fintype.sum_prod_type]
    have hterm (x : Fin n → Bool) (a : Bool) :
        ‖(pauliMeasureUnnorm (Fin.last (n + 1)) .Z b Φ').ofLp (Fin.snoc x a)‖ ^ 2 =
          (1 / 4 : ℝ) * ‖ψ.ofLp x‖ ^ 2 := by
      rw [pauliMeasureUnnorm_last_Z_apply, hΦ'_apply, norm_mul, norm_mul, hnorm_phase, mul_one,
        norm_inv, Complex.norm_ofNat, mul_pow]
      ring
    simp only [eS, Equiv.coe_fn_mk, hterm, Fintype.sum_bool, ← Finset.mul_sum]
    rw [Finset.sum_add_distrib, ← EuclideanSpace.norm_sq_eq]
    ring
  have hunif1 :
      pauliMeasureProb (Fin.last (n + 1)) .Z false Φ' =
        pauliMeasureProb (Fin.last (n + 1)) .Z true Φ' := by
    simp only [pauliMeasureProb_eq, hnorm_meas1]
  let Φ₁ : Qubits (n + 1) := pauliMeasureUnnorm (Fin.last (n + 1)) .Z false Φ'
  obtain ⟨hΦ₁_le, k₁, hk₁, hk₁_eq⟩ :=
    bwNorm_uniform_pauli_measure (Fin.last (n + 1)) .Z hΦ'0 hΦ'_lt hunif1 false
  have hΦ₁0 : Φ₁ ≠ 0 := by
    have hsq := hnorm_meas1 false
    intro h0
    rw [show pauliMeasureUnnorm (Fin.last (n + 1)) .Z false Φ' = 0 from h0, norm_zero,
      zero_pow two_ne_zero] at hsq
    have hψ_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ0)
    linarith
  have hΦ₁_lt : bwNorm Φ₁ < ⊤ := hΦ₁_le.trans_lt hΦ'_lt
  -- Step 2: measure qubit `Fin.last n` in `Z` basis (uniform probability `1/2`).
  have hnorm_meas2 (a : Bool) :
      ‖pauliMeasureUnnorm (Fin.last n) .Z a Φ₁‖ ^ 2 = (1 / 4) * ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pauliMeasureUnnorm_last_Z_apply]
    dsimp only [Φ₁]
    rw [pauliMeasureUnnorm_last_Z_apply, hΦ'_apply, norm_mul, norm_mul, hnorm_phase, mul_one,
      norm_inv, Complex.norm_ofNat, mul_pow]
    ring
  have hunif2 :
      pauliMeasureProb (Fin.last n) .Z false Φ₁ = pauliMeasureProb (Fin.last n) .Z true Φ₁ := by
    simp only [pauliMeasureProb_eq, hnorm_meas2]
  obtain ⟨_, k₂, hk₂, hk₂_eq⟩ :=
    bwNorm_uniform_pauli_measure (Fin.last n) .Z hΦ₁0 hΦ₁_lt hunif2 false
  -- Outcome `(false, false)` equals `(1/2) • CS_A |ψ⟩`.
  have hfinal_eq :
      pauliMeasureUnnorm (Fin.last n) .Z false Φ₁ =
        (2 : ℂ)⁻¹ • unitaryEquiv (place A gateCS) ψ := by
    ext x
    rw [pauliMeasureUnnorm_last_Z_apply]
    dsimp only [Φ₁]
    rw [pauliMeasureUnnorm_last_Z_apply, hΦ'_apply, PiLp.smul_apply, smul_eq_mul,
      unitaryEquiv_place_gateCS]
    simp only [Bool.false_xor]
    ring
  have hbw_final :
      bwNorm (pauliMeasureUnnorm (Fin.last n) .Z false Φ₁) =
        bwNorm (unitaryEquiv (place A gateCS) ψ) := by
    rw [hfinal_eq, bwNorm_smul (inv_ne_zero (by norm_num : (2 : ℂ) ≠ 0))]
  have hmul_eq :
      2 * bwNorm ψ = ((k₁ * k₂ : ℕ) : ENNReal) * bwNorm (unitaryEquiv (place A gateCS) ψ) := by
    rw [← hbw_Φ', hk₁_eq, hk₂_eq, hbw_final, Nat.cast_mul, mul_assoc]
  have hk12 : 1 ≤ k₁ * k₂ := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
  refine ⟨?_, k₁ * k₂, hk12, hmul_eq⟩
  rw [hmul_eq]
  have h1 : (1 : ENNReal) ≤ ((k₁ * k₂ : ℕ) : ENNReal) := Nat.one_le_cast.mpr hk12
  calc bwNorm (unitaryEquiv (place A gateCS) ψ)
      = 1 * bwNorm (unitaryEquiv (place A gateCS) ψ) := (one_mul _).symm
    _ ≤ ((k₁ * k₂ : ℕ) : ENNReal) * bwNorm (unitaryEquiv (place A gateCS) ψ) :=
        mul_le_mul_of_nonneg_right h1 bot_le

/-- Key divisibility step: if `2 * d = k * 𝒩(|φ⟩)` with `d ∣ 2^m`, `k ≥ 1`, and `φ ≠ 0`, then
`𝒩(|φ⟩)` is a natural number dividing `2^{m + 1}` (in fact a power of `2`). -/
private theorem bwNorm_power_of_two_step {n m k d : ℕ} {φ : Qubits n} (hφ0 : φ ≠ 0)
    (hk : 1 ≤ k) (hd : d ∣ 2 ^ m)
    (heq : 2 * (d : ENNReal) = (k : ENNReal) * bwNorm φ) :
    ∃ d' : ℕ, bwNorm φ = (d' : ENNReal) ∧ d' ∣ 2 ^ (m + 1) := by
  have hk_ne : (k : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlt : bwNorm φ < ⊤ := by
    by_contra hnot
    have htop : bwNorm φ = ⊤ := top_le_iff.mp (le_of_not_gt hnot)
    rw [htop, ENNReal.mul_top hk_ne] at heq
    have hfin : 2 * (d : ENNReal) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.natCast_lt_top d)
    exact hfin.ne heq
  let r : ℝ := (bwNorm φ).toReal
  have hr_ge1 : 1 ≤ r := by
    dsimp only [r]
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hlt.ne (one_le_bwNorm hφ0)
  have hkr : (k : ℝ) * r = 2 * (d : ℝ) := by
    have h := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast] at h
    exact h.symm
  -- Property (vii): `2^n * r` is a positive integer.
  rcases bwNorm_eq_top_or_gaussianInt_div φ with htop | ⟨c, hc⟩
  · exact absurd htop hlt.ne
  let g : GaussianInt := (⟨1, -1⟩ : GaussianInt) ^ n * c
  have h2n_r : (2 ^ n : ℝ) * r = (g.re : ℝ) := by
    have h1 : ((1 - Complex.I) : ℂ) * (1 + Complex.I) = 2 := by
      apply Complex.ext <;> simp; norm_num
    have h2 : ((1 - Complex.I) ^ n : ℂ) * (1 + Complex.I) ^ n = (2 ^ n : ℂ) := by
      rw [← mul_pow, h1]
    have hmul : (r : ℂ) * (1 + Complex.I) ^ n = (c : ℂ) := by
      rwa [eq_div_iff (pow_ne_zero n one_add_I_ne_zero)] at hc
    have hg_cast : (g : ℂ) = (1 - Complex.I) ^ n * (c : ℂ) := by
      dsimp only [g]
      rw [GaussianInt.toComplex_mul]
      congr 1
      have hpow_g : ∀ t : ℕ, (((⟨1, -1⟩ : GaussianInt) ^ t : GaussianInt) : ℂ) =
          (1 - Complex.I) ^ t := fun t ↦ by
        induction t with
        | zero => simp
        | succ s ih =>
          have hbase : ((⟨1, -1⟩ : GaussianInt) : ℂ) = 1 - Complex.I := by
            rw [GaussianInt.toComplex_def']; simp [sub_eq_add_neg]
          rw [pow_succ, pow_succ, GaussianInt.toComplex_mul, ih, hbase]
      exact hpow_g n
    have hC : (((2 ^ n : ℝ) * r : ℝ) : ℂ) = (g : ℂ) := by
      push_cast
      calc ((2 : ℂ) ^ n) * (r : ℂ)
          = (1 - Complex.I) ^ n * (1 + Complex.I) ^ n * (r : ℂ) := by rw [← h2]
        _ = (1 - Complex.I) ^ n * ((r : ℂ) * (1 + Complex.I) ^ n) := by ring
        _ = (1 - Complex.I) ^ n * (c : ℂ) := by rw [hmul]
        _ = (g : ℂ) := hg_cast.symm
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re] at hre
    have hre_g : ∀ w : GaussianInt, (w : ℂ).re = (w.re : ℝ) := fun w ↦ by
      rw [GaussianInt.toComplex_def']
      simp
    exact hre.trans (hre_g g)
  have hg_pos : 0 ≤ g.re := by
    have hpos : (0 : ℝ) < (2 ^ n : ℝ) * r := by positivity
    rw [h2n_r] at hpos
    exact_mod_cast hpos.le
  let z : ℕ := g.re.natAbs
  have hz_eq : (z : ℝ) = (2 ^ n : ℝ) * r := by
    rw [h2n_r]
    have h1 : (z : ℤ) = g.re := Int.natAbs_of_nonneg hg_pos
    rw [← h1, Int.cast_natCast]
  have hkz : k * z = 2 ^ n * (2 * d) := by
    have hreal : ((k * z : ℕ) : ℝ) = ((2 ^ n * (2 * d) : ℕ) : ℝ) := by
      push_cast
      rw [hz_eq]
      calc (k : ℝ) * (2 ^ n * r) = 2 ^ n * ((k : ℝ) * r) := by ring
        _ = 2 ^ n * (2 * d) := by rw [hkr]
    exact_mod_cast hreal
  obtain ⟨a, ha_le, ha_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hk_dvd : k ∣ 2 ^ (n + m + 1) := by
    refine ⟨z * 2 ^ (m - a), ?_⟩
    calc 2 ^ (n + m + 1) = 2 ^ n * (2 * (2 ^ a * 2 ^ (m - a))) := by
          rw [← pow_add, Nat.add_sub_of_le ha_le, ← pow_succ', ← pow_add]; ring_nf
      _ = 2 ^ n * (2 * d) * 2 ^ (m - a) := by rw [← ha_eq]; ring
      _ = k * z * 2 ^ (m - a) := by rw [← hkz]
      _ = k * (z * 2 ^ (m - a)) := by ring
  obtain ⟨j, -, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk_dvd
  have hkr' : (2 ^ j : ℝ) * r = (2 ^ (a + 1) : ℝ) := by
    have h1 : (k : ℝ) * r = 2 * (d : ℝ) := hkr
    rw [hj_eq, ha_eq] at h1
    push_cast at h1
    rw [pow_succ']
    exact h1
  have hj_le : j ≤ a + 1 := by
    by_contra hgt
    push Not at hgt
    have h2j : (2 ^ (a + 1) : ℝ) < (2 ^ j : ℝ) := by
      exact_mod_cast Nat.pow_lt_pow_right (by norm_num) hgt
    have h2j_pos : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
    nlinarith
  let d' : ℕ := 2 ^ (a + 1 - j)
  refine ⟨d', ?_, ?_⟩
  · have hr_eq : r = (d' : ℝ) := by
      have h2j_ne : (2 ^ j : ℝ) ≠ 0 := by positivity
      have hmul : (2 ^ j : ℝ) * r = (2 ^ j : ℝ) * (d' : ℝ) := by
        rw [hkr']
        dsimp only [d']
        norm_cast
        rw [← pow_add, Nat.add_sub_of_le hj_le]
      exact mul_left_cancel₀ h2j_ne hmul
    rw [← ENNReal.ofReal_toReal hlt.ne]
    change ENNReal.ofReal r = (d' : ENNReal)
    rw [hr_eq, ENNReal.ofReal_natCast]
  · refine (Nat.dvd_prime_pow Nat.prime_two).mpr ⟨a + 1 - j, by omega, rfl⟩

/-! ### Unitary Clifford + `CS` Circuits (`main.tex:226-230, 673-683`) -/

/-- A unitary quantum circuit built from `n`-qubit Clifford operations and `CS` gates without
intermediate measurements (`main.tex:227, 674`). -/
inductive CliffordCSCircuit (n : ℕ) : Type
  | id : CliffordCSCircuit n
  | clifford (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hU : U ∈ cliffordGroup n) :
      CliffordCSCircuit n
  | cs (A : Fin 2 ↪ Fin n) : CliffordCSCircuit n
  | seq (c₁ c₂ : CliffordCSCircuit n) : CliffordCSCircuit n

/-- Number of `CS` gates used in a `CliffordCSCircuit`. -/
def CliffordCSCircuit.csCount {n : ℕ} : CliffordCSCircuit n → ℕ
  | .id => 0
  | .clifford _ _ => 0
  | .cs _ => 1
  | .seq c₁ c₂ => c₁.csCount + c₂.csCount

/-- Unitary operator realized by a `CliffordCSCircuit` (applying `c₁` then `c₂`). -/
noncomputable def CliffordCSCircuit.unitary {n : ℕ} :
    CliffordCSCircuit n → Matrix.unitaryGroup (Fin n → Bool) ℂ
  | .id => 1
  | .clifford U _ => U
  | .cs A => place A gateCS
  | .seq c₁ c₂ => c₂.unitary * c₁.unitary

/-- State evolution of a `CliffordCSCircuit` on `ψ : Qubits n`. -/
noncomputable def CliffordCSCircuit.eval {n : ℕ} (c : CliffordCSCircuit n) (ψ : Qubits n) :
    Qubits n :=
  unitaryEquiv c.unitary ψ

theorem CliffordCSCircuit.eval_seq {n : ℕ} (c₁ c₂ : CliffordCSCircuit n) (ψ : Qubits n) :
    (CliffordCSCircuit.seq c₁ c₂).eval ψ = c₂.eval (c₁.eval ψ) := by
  simp [CliffordCSCircuit.eval, CliffordCSCircuit.unitary, unitaryEquiv_mul]

theorem CliffordCSCircuit.norm_eval {n : ℕ} (c : CliffordCSCircuit n) (ψ : Qubits n) :
    ‖c.eval ψ‖ = ‖ψ‖ :=
  (unitaryEquiv c.unitary).norm_map ψ

/-- Divisibility invariant along any `CliffordCSCircuit`: starting from a state with
`𝒩(|ψ⟩) = d ∣ 2^m`, applying `c` produces a state with `𝒩(c|ψ⟩) = d' ∣ 2^{m + c.csCount}`. -/
theorem CliffordCSCircuit.bwNorm_dvd_of_dvd {n m d : ℕ} (c : CliffordCSCircuit n)
    {ψ : Qubits n} (hψ0 : ψ ≠ 0) (hbw : bwNorm ψ = (d : ENNReal)) (hd : d ∣ 2 ^ m) :
    ∃ d' : ℕ, bwNorm (c.eval ψ) = (d' : ENNReal) ∧ d' ∣ 2 ^ (m + c.csCount) := by
  induction c generalizing m d ψ with
  | id =>
    refine ⟨d, ?_, by simpa [CliffordCSCircuit.csCount] using hd⟩
    simpa [CliffordCSCircuit.eval, CliffordCSCircuit.unitary] using hbw
  | clifford U hU =>
    refine ⟨d, ?_, by simpa [CliffordCSCircuit.csCount] using hd⟩
    simpa [CliffordCSCircuit.eval, CliffordCSCircuit.unitary, bwNorm_clifford hU] using hbw
  | cs A =>
    have hlt : bwNorm ψ < ⊤ := by rw [hbw]; exact ENNReal.natCast_lt_top d
    obtain ⟨_, k, hk, hmul⟩ := bwNorm_gateCS_divides A hψ0 hlt
    rw [hbw] at hmul
    have hne : unitaryEquiv (place A gateCS) ψ ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [(unitaryEquiv _).norm_map]; exact norm_ne_zero_iff.mpr hψ0)
    exact bwNorm_power_of_two_step hne hk hd hmul
  | seq c₁ c₂ ih₁ ih₂ =>
    obtain ⟨d₁, hbw₁, hd₁⟩ := ih₁ hψ0 hbw hd
    have h1_ne : c₁.eval ψ ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [c₁.norm_eval]; exact norm_ne_zero_iff.mpr hψ0)
    obtain ⟨d₂, hbw₂, hd₂⟩ := ih₂ h1_ne hbw₁ hd₁
    refine ⟨d₂, ?_, ?_⟩
    · rwa [CliffordCSCircuit.eval_seq]
    · simpa [CliffordCSCircuit.csCount, Nat.add_assoc] using hd₂

/-- Theorem `thm_monotone_CS_count`, unitary part (`main.tex:226-230, 673-683`): if `|φ⟩` can be
prepared exactly from `|0⟩^{⊗ n}` with `m` `CS` gates and Clifford operations without intermediate
measurements, then `𝒩(|φ⟩)` is a natural number dividing `𝒩(|CS⟩)^m = 2^m`. -/
theorem thm_monotone_CS_count_unitary {n : ℕ} (c : CliffordCSCircuit n) :
    ∃ d : ℕ, bwNorm (c.eval (ketZero n)) = (d : ENNReal) ∧ d ∣ 2 ^ c.csCount := by
  have h0 : ketZero n ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_ketZero]; norm_num)
  have hbw0 : bwNorm (ketZero n) = ((1 : ℕ) : ENNReal) := by
    rw [Nat.cast_one, bwNorm_eq_one_iff_isStabilizerStateUpToPhase (norm_ketZero n)]
    exact (isStabilizerState_ketZero n).upToPhase
  simpa using c.bwNorm_dvd_of_dvd h0 hbw0 (by simp : (1 : ℕ) ∣ 2 ^ 0)

/-- Corollary with clean `|0⟩^{⊗ a}` ancillas: if a unitary Clifford + `CS` circuit on `n + a`
qubits prepares `|φ⟩ ⊗ |0⟩^{⊗ a}` from `|0⟩^{⊗ (n + a)}`, then `𝒩(|φ⟩)` is a natural number
dividing `2 ^ c.csCount`. -/
theorem thm_monotone_CS_count_unitary_ancilla {n a : ℕ} (c : CliffordCSCircuit (n + a))
    {φ : Qubits n} (hprep : c.eval (ketZero (n + a)) = tensorState φ (ketZero a)) :
    ∃ d : ℕ, bwNorm φ = (d : ENNReal) ∧ d ∣ 2 ^ c.csCount := by
  obtain ⟨d, hbw_tot, hd⟩ := thm_monotone_CS_count_unitary c
  rw [hprep] at hbw_tot
  have hφ0 : φ ≠ 0 := by
    intro h0
    have hnorm := c.norm_eval (ketZero (n + a))
    rw [hprep, h0, norm_tensorState, norm_zero, zero_mul, norm_ketZero] at hnorm
    norm_num at hnorm
  have hanc0 : ketZero a ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_ketZero]; norm_num)
  have hbw_anc : bwNorm (ketZero a) = 1 :=
    (bwNorm_eq_one_iff_isStabilizerStateUpToPhase (norm_ketZero a)).mpr
      (isStabilizerState_ketZero a).upToPhase
  have hφ_lt : bwNorm φ < ⊤ := by
    by_contra hnot
    have htop : bwNorm φ = ⊤ := top_le_iff.mp (le_of_not_gt hnot)
    have hrat_tot : bwNorm (tensorState φ (ketZero a)) < ⊤ := by
      rw [hbw_tot]; exact ENNReal.natCast_lt_top d
    have hrat := (bwNorm_lt_top_iff_comp_ratios_mem_gaussianField
      (norm_ne_zero_iff.mp (by
        rw [norm_tensorState, norm_ketZero, mul_one]; exact norm_ne_zero_iff.mpr hφ0))).mp hrat_tot
    have hφ_fin : bwNorm φ < ⊤ := by
      rw [bwNorm_lt_top_iff_comp_ratios_mem_gaussianField hφ0]
      intro x y hy
      let x' : Fin (n + a) → Bool := Fin.append x (fun _ ↦ false)
      let y' : Fin (n + a) → Bool := Fin.append y (fun _ ↦ false)
      have hx' : (tensorState φ (ketZero a)).ofLp x' = φ.ofLp x := by
        rw [tensorState_apply]
        have h1 : (fun i : Fin n ↦ x' (Fin.castAdd a i)) = x := funext fun i ↦ Fin.append_left _ _ i
        have h2 : (fun j : Fin a ↦ x' (Fin.natAdd n j)) = fun _ ↦ false :=
          funext fun j ↦ Fin.append_right _ _ j
        simp [h1, h2, ketZero_eq_ket, ket_apply]
      have hy' : (tensorState φ (ketZero a)).ofLp y' = φ.ofLp y := by
        rw [tensorState_apply]
        have h1 : (fun i : Fin n ↦ y' (Fin.castAdd a i)) = y := funext fun i ↦ Fin.append_left _ _ i
        have h2 : (fun j : Fin a ↦ y' (Fin.natAdd n j)) = fun _ ↦ false :=
          funext fun j ↦ Fin.append_right _ _ j
        simp [h1, h2, ketZero_eq_ket, ket_apply]
      have hy'_ne : (tensorState φ (ketZero a)).ofLp y' ≠ 0 := by rwa [hy']
      have hres := hrat x' y' hy'_ne
      rwa [hx', hy'] at hres
    exact hnot hφ_fin
  rw [bwNorm_tensorState hφ0 hanc0 hφ_lt (by rw [hbw_anc]; exact ENNReal.one_lt_top),
    hbw_anc, mul_one] at hbw_tot
  exact ⟨d, hbw_tot, hd⟩

/-! ### Adaptive Clifford + `CS` Protocols with Measurements (`main.tex:231, 678-685`) -/

/-- Adaptive quantum state-preparation protocol from `n` qubits to `k` qubits using Clifford
unitaries, `CS` gates, fresh `|0⟩` ancillas, and adaptive single-qubit Pauli measurements
(`main.tex:231, 678-685`). -/
inductive AdaptiveCliffordCSProg : ℕ → ℕ → Type
  | done {n : ℕ} : AdaptiveCliffordCSProg n n
  | clifford {n k : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hU : U ∈ cliffordGroup n)
      (next : AdaptiveCliffordCSProg n k) : AdaptiveCliffordCSProg n k
  | cs {n k : ℕ} (A : Fin 2 ↪ Fin n) (next : AdaptiveCliffordCSProg n k) :
      AdaptiveCliffordCSProg n k
  | addAncilla {n k : ℕ} (next : AdaptiveCliffordCSProg (n + 1) k) :
      AdaptiveCliffordCSProg n k
  | measure {n k : ℕ} (j : Fin (n + 1)) (P : PauliBasis)
      (onFalse onTrue : AdaptiveCliffordCSProg n k) : AdaptiveCliffordCSProg (n + 1) k

/-- Worst-case `CS`-gate budget along any adaptive measurement branch. -/
def AdaptiveCliffordCSProg.csBudget : ∀ {n k : ℕ}, AdaptiveCliffordCSProg n k → ℕ
  | _, _, .done => 0
  | _, _, .clifford _ _ next => next.csBudget
  | _, _, .cs _ next => 1 + next.csBudget
  | _, _, .addAncilla next => next.csBudget
  | _, _, .measure _ _ onFalse onTrue => max onFalse.csBudget onTrue.csBudget

/-- Semantics of exact state preparation: starting from `ψ : Qubits n`, every nonzero-probability
measurement trajectory terminates at a nonzero scalar multiple of `φ : Qubits k`. -/
def AdaptiveCliffordCSProg.PreparesExact :
    ∀ {n k : ℕ}, AdaptiveCliffordCSProg n k → Qubits n → Qubits k → Prop
  | _, _, .done, ψ, φ => ∃ c : ℂ, c ≠ 0 ∧ ψ = c • φ
  | _, _, .clifford U _ next, ψ, φ => next.PreparesExact (unitaryEquiv U ψ) φ
  | _, _, .cs A next, ψ, φ => next.PreparesExact (unitaryEquiv (place A gateCS) ψ) φ
  | _, _, .addAncilla next, ψ, φ => next.PreparesExact (tensorState ψ (ketZero 1)) φ
  | _, _, .measure j P onFalse onTrue, ψ, φ =>
      (0 < pauliMeasureProb j P false ψ →
        onFalse.PreparesExact (pauliMeasureUnnorm j P false ψ) φ) ∧
      (0 < pauliMeasureProb j P true ψ →
        onTrue.PreparesExact (pauliMeasureUnnorm j P true ψ) φ)

/-- Inductive bound for adaptive Clifford + `CS` + Pauli-measurement protocols:
`𝒩(|φ⟩) ≤ 2^{prog.csBudget} * 𝒩(|ψ⟩)`. -/
theorem AdaptiveCliffordCSProg.bwNorm_le_of_preparesExact {n k : ℕ}
    (prog : AdaptiveCliffordCSProg n k) {ψ : Qubits n} {φ : Qubits k}
    (hψ0 : ψ ≠ 0) (hprep : prog.PreparesExact ψ φ) :
    bwNorm φ ≤ (2 : ENNReal) ^ prog.csBudget * bwNorm ψ := by
  induction prog with
  | done =>
    rcases hprep with ⟨c, hc, rfl⟩
    simp only [AdaptiveCliffordCSProg.csBudget, pow_zero, one_mul, bwNorm_smul hc]
    exact le_rfl
  | clifford U hU next ih =>
    have hU0 : unitaryEquiv U ψ ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [(unitaryEquiv U).norm_map]; exact norm_ne_zero_iff.mpr hψ0)
    simpa [AdaptiveCliffordCSProg.csBudget, bwNorm_clifford hU] using ih hU0 hprep
  | cs A next ih =>
    have hCS0 : unitaryEquiv (place A gateCS) ψ ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [(unitaryEquiv _).norm_map]; exact norm_ne_zero_iff.mpr hψ0)
    have hstep := ih hCS0 hprep
    by_cases hlt : bwNorm ψ < ⊤
    · have hle := (bwNorm_gateCS_divides A hψ0 hlt).1
      calc bwNorm φ
          ≤ (2 : ENNReal) ^ next.csBudget * bwNorm (unitaryEquiv (place A gateCS) ψ) := hstep
        _ ≤ (2 : ENNReal) ^ next.csBudget * (2 * bwNorm ψ) :=
            mul_le_mul_of_nonneg_left hle bot_le
        _ = (2 : ENNReal) ^ (1 + next.csBudget) * bwNorm ψ := by
            rw [pow_add, pow_one]; ring
    · have htop : bwNorm ψ = ⊤ := top_le_iff.mp (le_of_not_gt hlt)
      rw [htop, ENNReal.mul_top (by positivity)]
      exact le_top
  | addAncilla next ih =>
    have hanc0 : ketZero 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_ketZero]; norm_num)
    have ht0 : tensorState ψ (ketZero 1) ≠ 0 :=
      norm_ne_zero_iff.mp (by
        rw [norm_tensorState, norm_ketZero, mul_one]; exact norm_ne_zero_iff.mpr hψ0)
    have hstep := ih ht0 hprep
    by_cases hlt : bwNorm ψ < ⊤
    · have hbw_anc : bwNorm (ketZero 1) = 1 :=
        (bwNorm_eq_one_iff_isStabilizerStateUpToPhase (norm_ketZero 1)).mpr
          (isStabilizerState_ketZero 1).upToPhase
      have hbw_t : bwNorm (tensorState ψ (ketZero 1)) = bwNorm ψ := by
        rw [bwNorm_tensorState hψ0 hanc0 hlt (by rw [hbw_anc]; exact ENNReal.one_lt_top),
          hbw_anc, mul_one]
      simpa [AdaptiveCliffordCSProg.csBudget, hbw_t] using hstep
    · have htop : bwNorm ψ = ⊤ := top_le_iff.mp (le_of_not_gt hlt)
      rw [htop, ENNReal.mul_top (by positivity)]
      exact le_top
  | measure j P onFalse onTrue ihF ihT =>
    obtain ⟨b, hb_pos, hb_le⟩ := bwNorm_pauli_measure_exists_le j P hψ0
    have hpost0 : pauliMeasureUnnorm j P b ψ ≠ 0 := by
      intro h0
      rw [pauliMeasureProb_eq, h0, norm_zero, zero_pow two_ne_zero, zero_div] at hb_pos
      exact lt_irrefl 0 hb_pos
    have h2ge1 : (1 : ENNReal) ≤ 2 := by norm_num
    cases b with
    | false =>
      have hsub := ihF hpost0 (hprep.1 hb_pos)
      have hpow : (2 : ENNReal) ^ onFalse.csBudget ≤
          (2 : ENNReal) ^ max onFalse.csBudget onTrue.csBudget :=
        pow_le_pow_right₀ h2ge1 (le_max_left _ _)
      calc bwNorm φ
          ≤ (2 : ENNReal) ^ onFalse.csBudget * bwNorm (pauliMeasureUnnorm j P false ψ) := hsub
        _ ≤ (2 : ENNReal) ^ max onFalse.csBudget onTrue.csBudget * bwNorm ψ :=
            mul_le_mul' hpow hb_le
    | true =>
      have hsub := ihT hpost0 (hprep.2 hb_pos)
      have hpow : (2 : ENNReal) ^ onTrue.csBudget ≤
          (2 : ENNReal) ^ max onFalse.csBudget onTrue.csBudget :=
        pow_le_pow_right₀ h2ge1 (le_max_right _ _)
      calc bwNorm φ
          ≤ (2 : ENNReal) ^ onTrue.csBudget * bwNorm (pauliMeasureUnnorm j P true ψ) := hsub
        _ ≤ (2 : ENNReal) ^ max onFalse.csBudget onTrue.csBudget * bwNorm ψ :=
            mul_le_mul' hpow hb_le

/-- Theorem `thm_monotone_CS_count`, adaptive-measurement part (`main.tex:231, 678-685`):
if `|φ⟩` is prepared exactly from `|0⟩^{⊗ n}` by an adaptive Clifford + `CS` protocol with
ancillas and single-qubit Pauli measurements using at most `m = prog.csBudget` `CS` gates, then
`𝒩(|φ⟩) ≤ 2 ^ m`. -/
theorem thm_monotone_CS_count_adaptive {n k : ℕ} (prog : AdaptiveCliffordCSProg n k)
    {φ : Qubits k} (hprep : prog.PreparesExact (ketZero n) φ) :
    bwNorm φ ≤ (2 : ENNReal) ^ prog.csBudget := by
  have h0 : ketZero n ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_ketZero]; norm_num)
  have hbw0 : bwNorm (ketZero n) = 1 :=
    (bwNorm_eq_one_iff_isStabilizerStateUpToPhase (norm_ketZero n)).mpr
      (isStabilizerState_ketZero n).upToPhase
  simpa [hbw0] using prog.bwNorm_le_of_preparesExact h0 hprep

/-! ### Tightness Witness: `|CS⟩^{⊗ m}` Prepared with `m` `CS` Gates -/

/-- Exact unitary Clifford + `CS` preparation of `|CS⟩^{⊗ m}` using `m` `CS` gates, achieving
tightness `𝒩(|CS⟩^{⊗ m}) = 2 ^ m` in Theorem `thm_monotone_CS_count`. -/
theorem thm_monotone_CS_count_tight (m : ℕ) :
    ∃ c : CliffordCSCircuit (2 * m),
      c.csCount = m ∧
        c.eval (ketZero (2 * m)) = tensorPower ketCS m ∧
        bwNorm (c.eval (ketZero (2 * m))) = (2 : ENNReal) ^ m := by
  let singleEmb (i : Fin (2 * m)) : Fin 1 ↪ Fin (2 * m) :=
    ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
  let allH : Matrix.unitaryGroup (Fin (2 * m) → Bool) ℂ :=
    (List.finRange (2 * m)).foldr (fun i acc ↦ place (singleEmb i) gateH * acc) 1
  have hallH_mem : allH ∈ cliffordGroup (2 * m) := by
    suffices ∀ L : List (Fin (2 * m)),
        L.foldr (fun i acc ↦ place (singleEmb i) gateH * acc) 1 ∈ cliffordGroup (2 * m) from
      this (List.finRange (2 * m))
    intro L
    induction L with
    | nil => exact (cliffordGroup (2 * m)).one_mem
    | cons i t ih =>
      exact (cliffordGroup (2 * m)).mul_mem (place_gateH_mem_cliffordGroup (singleEmb i)) ih
  have hallH_ketZero : ∀ y : Fin (2 * m) → Bool,
      (unitaryEquiv allH (ketZero (2 * m))).ofLp y =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 * m) := by
    suffices hL : ∀ (L : List (Fin (2 * m))), L.Nodup →
        ∀ y : Fin (2 * m) → Bool,
          (unitaryEquiv (L.foldr (fun i acc ↦ place (singleEmb i) gateH * acc) 1)
            (ketZero (2 * m))).ofLp y =
            if ∀ j, j ∉ L → y j = false then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L.length else 0 by
      intro y
      have h := hL (List.finRange (2 * m)) (List.nodup_finRange (2 * m)) y
      simpa [allH, List.mem_finRange, List.length_finRange] using h
    intro L hnd
    induction L with
    | nil =>
      intro y
      simp only [List.foldr_nil, unitaryEquiv_one, List.not_mem_nil, not_false_eq_true,
        forall_const, List.length_nil, pow_zero, ketZero_eq_ket, ket_apply]
      by_cases hy : y = fun _ ↦ false
      · subst hy; simp
      · have hnot : ¬ ∀ j : Fin (2 * m), y j = false := fun h ↦ hy (funext h)
        simp [hy, hnot]
    | cons i t ih =>
      rw [List.nodup_cons] at hnd
      intro y
      simp only [List.foldr_cons, unitaryEquiv_mul, unitaryEquiv_place_gateH]
      have h0 := ih hnd.2 (Function.update y i false)
      have h1 := ih hnd.2 (Function.update y i true)
      change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((unitaryEquiv (t.foldr (fun k acc ↦ place (singleEmb k) gateH * acc) 1)
            (ketZero (2 * m))).ofLp (Function.update y i false) +
           (if y i then -1 else 1) *
            (unitaryEquiv (t.foldr (fun k acc ↦ place (singleEmb k) gateH * acc) 1)
              (ketZero (2 * m))).ofLp (Function.update y i true)) = _
      rw [h0, h1]
      have hcond_f :
          (∀ j, j ∉ t → Function.update y i false j = false) ↔
            (∀ j, j ∉ i :: t → y j = false) := by
        constructor
        · intro h j hj
          have hne : j ≠ i := fun hEq ↦ hj (by simp [hEq])
          have hnt : j ∉ t := fun hmem ↦ hj (by simp [hmem])
          simpa [Function.update_of_ne hne] using h j hnt
        · intro h j hnt
          by_cases hji : j = i
          · subst hji; simp
          · rw [Function.update_of_ne hji]
            exact h j (by simp [hji, hnt])
      have hcond_t : ¬ ∀ j, j ∉ t → Function.update y i true j = false := by
        intro h
        have := h i hnd.1
        simp at this
      simp only [hcond_t, ↓reduceIte, mul_zero, add_zero, hcond_f, List.length_cons, pow_succ']
      split_ifs <;> ring
  let pairEmb (j : Fin m) : Fin 2 ↪ Fin (2 * m) :=
    { toFun := fun a ↦ finProdFinEquiv (a, j)
      inj' := fun a b hab ↦ congrArg Prod.fst (finProdFinEquiv.injective hab) }
  let csChain (L : List (Fin m)) : CliffordCSCircuit (2 * m) :=
    L.foldr (fun j acc ↦ .seq (.cs (pairEmb j)) acc) .id
  have hcsChain_count (L : List (Fin m)) : (csChain L).csCount = L.length := by
    induction L with
    | nil => rfl
    | cons j t ih =>
      change 1 + (csChain t).csCount = t.length + 1
      omega
  have hcsChain_eval (L : List (Fin m)) (hnd : L.Nodup) (ψ : Qubits (2 * m))
      (y : Fin (2 * m) → Bool) :
      ((csChain L).eval ψ).ofLp y =
        (∏ j ∈ L.toFinset,
          if y (finProdFinEquiv (0, j)) && y (finProdFinEquiv (1, j)) then Complex.I else 1) *
          ψ.ofLp y := by
    induction L generalizing ψ with
    | nil =>
      simp [csChain, CliffordCSCircuit.eval, CliffordCSCircuit.unitary]
    | cons j t ih =>
      rw [List.nodup_cons] at hnd
      change ((CliffordCSCircuit.seq (.cs (pairEmb j)) (csChain t)).eval ψ).ofLp y = _
      rw [CliffordCSCircuit.eval_seq, ih hnd.2]
      change (∏ k ∈ t.toFinset, _) * (unitaryEquiv (place (pairEmb j) gateCS) ψ).ofLp y = _
      rw [unitaryEquiv_place_gateCS]
      have hnotmem : j ∉ t.toFinset := by simpa using hnd.1
      rw [List.toFinset_cons, Finset.prod_insert hnotmem]
      have hp0 : pairEmb j 0 = finProdFinEquiv (0, j) := rfl
      have hp1 : pairEmb j 1 = finProdFinEquiv (1, j) := rfl
      rw [hp0, hp1]
      ring
  let c : CliffordCSCircuit (2 * m) :=
    .seq (.clifford allH hallH_mem) (csChain (List.finRange m))
  have hc_count : c.csCount = m := by
    simp [c, CliffordCSCircuit.csCount, hcsChain_count]
  have hc_eval : c.eval (ketZero (2 * m)) = tensorPower ketCS m := by
    ext y
    change ((CliffordCSCircuit.seq (.clifford allH hallH_mem)
      (csChain (List.finRange m))).eval (ketZero (2 * m))).ofLp y = _
    rw [CliffordCSCircuit.eval_seq, hcsChain_eval _ (List.nodup_finRange m)]
    change (∏ j ∈ (List.finRange m).toFinset, _) * (unitaryEquiv allH (ketZero (2 * m))).ofLp y = _
    rw [hallH_ketZero, tensorPower_apply]
    have hfin : (List.finRange m).toFinset = Finset.univ := by
      ext j; simp
    rw [hfin]
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 * m) = ((2 : ℂ)⁻¹) ^ m := by
      rw [pow_mul]
      congr 1
      rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
      push_cast
      rfl
    have h2m : ((2 : ℂ)⁻¹) ^ m = ∏ _j : Fin m, (2 : ℂ)⁻¹ := by simp
    rw [hsq, h2m, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [ketCS_apply]
    ring
  have hketCS_ne : ketCS ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_ketCS]; norm_num)
  have hketCS_lt : bwNorm ketCS < ⊤ := by rw [bwNorm_ketCS]; exact ENNReal.ofNat_lt_top
  refine ⟨c, hc_count, hc_eval, ?_⟩
  rw [hc_eval, bwNorm_tensorPower hketCS_ne hketCS_lt m, bwNorm_ketCS]

end Papers.arxiv_2503_04101

end
