module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas T. Anderson, Andrew Connelly, Mason
   Lovejoy-Johnson, "Affine Equivalence in the Clifford Hierarchy", arXiv:2507.14370,
   https://arxiv.org/abs/2507.14370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14370.BeigiShor
public import Papers.arxiv_2507_14370.PermClassification
public import Papers.arxiv_2507_14370.WireMismatch
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Semi-Clifford Theorem ($\mathcal{CH}_3^{n=4} \subseteq \mathcal{SC}$)

This module proves the main semi-Clifford theorems of `arXiv:2507.14370`:
- **Main Theorem (`main.tex:349`, Table 1)**: Every 4-qubit gate in the third level of the Clifford
  hierarchy $\mathcal{CH}_3^{n=4}$ is semi-Clifford (`ch3_four_qubit_isSemiClifford`), proved
  unconditionally via Beigi–Shor (`BeigiShor.lean`), the unconditional classification of 4-qubit
  $\mathcal{CH}_3$ permutations (`PermClassification.lean`), and an exact 9-equation $\bmod\, 8$
  Möbius elimination for $CCX_{2,3,4} \cdot D \in \mathcal{CH}_3^4$.
- **Lower-qubit theorems (`main.tex:172`, Table 1)**: Unconditional proofs that
  $\mathcal{CH}_3^n \subseteq \mathcal{SC}^n$ for $n = 1, 2, 3$
  (`ch3_one_qubit_isSemiClifford`, `ch3_two_qubit_isSemiClifford`,
  `ch3_three_qubit_isSemiClifford`).
-/

public section

namespace Papers.arxiv_2507_14370

open Matrix Cslib.BitString

/-! ### Local Computable Möbius Helpers for `ZMod 8` Elimination -/

private def suppOf {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = true)

private def indOf {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

private def mc8 {n : ℕ} (f : (Fin n → Bool) → ZMod (2 ^ 3)) (S : Finset (Fin n)) :
    ZMod (2 ^ 3) :=
  ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • f (indOf T)

private theorem suppOf_eq {n : ℕ} (x : Fin n → Bool) : suppOf x = bitSupp x := by
  ext i; simp [suppOf]

private theorem indOf_eq {n : ℕ} (S : Finset (Fin n)) : indOf S = bitInd S := by
  ext i; simp [indOf]

private theorem mc8_eq {n : ℕ} (f : (Fin n → Bool) → ZMod (2 ^ 3)) (S : Finset (Fin n)) :
    mc8 f S = mobiusCoeff f S := by
  rw [mobiusCoeff_eq, mc8]
  apply Finset.sum_congr rfl; intro T _
  rw [indOf_eq]

/-- Linear expansion of `mobiusCoeff (fun x => f (σ x + a) - f (σ x) - f a) S` in terms of
`mobiusCoeff f U`, with explicit computable `ZMod 8` coefficients independent of `f`. -/
private theorem mobiusCoeff_perm_conj_eq {n : ℕ} (fn : (Fin n → Bool) → (Fin n → Bool))
    (a : Fin n → Bool) (f : (Fin n → Bool) → ZMod (2 ^ 3)) (S : Finset (Fin n)) :
    mobiusCoeff (fun x => f (fn x + a) - f (fn x) - f a) S =
      ∑ U : Finset (Fin n),
        mc8 (fun x =>
          (if U ⊆ suppOf (fn x + a) then (1 : ZMod (2 ^ 3)) else 0) -
          (if U ⊆ suppOf (fn x) then 1 else 0) -
          (if U ⊆ suppOf a then 1 else 0)) S * mobiusCoeff f U := by
  have hf_exp : ∀ y : Fin n → Bool,
      f y = ∑ U : Finset (Fin n),
        (if U ⊆ suppOf y then (1 : ZMod (2 ^ 3)) else 0) * mobiusCoeff f U := by
    intro y
    rw [← mobiusEval_mobiusCoeff f y, mobiusEval_eq, ← suppOf_eq y]
    have hpow : (suppOf y).powerset = Finset.univ.filter (fun U => U ⊆ suppOf y) := by
      ext U; simp
    rw [hpow, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro U _
    split_ifs <;> simp
  rw [mobiusCoeff_eq]
  have hterm : ∀ T ∈ S.powerset,
      ((-1 : ℤ) ^ (S.card - T.card)) •
        (f (fn (bitInd T) + a) - f (fn (bitInd T)) - f a) =
      ∑ U : Finset (Fin n),
        ((-1 : ℤ) ^ (S.card - T.card)) •
          ((if U ⊆ suppOf (fn (indOf T) + a) then (1 : ZMod (2 ^ 3)) else 0) -
           (if U ⊆ suppOf (fn (indOf T)) then 1 else 0) -
           (if U ⊆ suppOf a then 1 else 0)) * mobiusCoeff f U := by
    intro T _
    rw [← indOf_eq T, hf_exp (fn (indOf T) + a), hf_exp (fn (indOf T)), hf_exp a,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro U _
    rw [← sub_mul, ← sub_mul, smul_mul_assoc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro U _
  rw [mc8, Finset.sum_mul]

/-- From `permUnitaryHom n σ * diagRootUnitary f ∈ cliffordHierarchy n 3` (with `σ 0 = 0`,
`f 0 = 0`, `σ⁻¹ = σ`), the difference function `g a x = f (σ x + a) - f (σ x) - f a` satisfies
`mobiusCoeff (g a) S = 0` for `|S| ≥ 3` and `(4 : ZMod 8) ∣ mobiusCoeff (g a) S` for `|S| = 2`. -/
private theorem ch3_monomial_diff_constraints {n : ℕ} {σ : Equiv.Perm (Fin n → Bool)}
    (hσ0 : σ 0 = 0) (hσ_inv : σ⁻¹ = σ)
    (hσ_ch3 : permUnitaryHom n σ ∈ cliffordHierarchy n 3)
    {f : (Fin n → Bool) → ZMod (2 ^ 3)} (hf0 : f 0 = 0)
    (hCH : permUnitaryHom n σ * diagRootUnitary f ∈ cliffordHierarchy n 3)
    (a : Fin n → Bool) :
    let g : (Fin n → Bool) → ZMod (2 ^ 3) := fun x => f (σ x + a) - f (σ x) - f a
    (∀ S : Finset (Fin n), 3 ≤ S.card → mobiusCoeff g S = 0) ∧
      (∀ S : Finset (Fin n), S.card = 2 → (4 : ZMod (2 ^ 3)) ∣ mobiusCoeff g S) := by
  intro g
  have hC : permUnitaryHom n σ * pauliXUnitary a * diagRootUnitary f * pauliXUnitary a *
      (diagRootUnitary f)⁻¹ * (permUnitaryHom n σ)⁻¹ ∈ cliffordGroup n :=
    (perm_mul_diag_mem_cliffordHierarchy_three_iff hσ_ch3 (diagRootUnitary_isDiagonal f)).mp hCH a
  let E : QubitUnitary n :=
    permUnitaryHom n σ * pauliXUnitary a * diagRootUnitary f * pauliXUnitary a *
      (diagRootUnitary f)⁻¹ * (permUnitaryHom n σ)⁻¹
  have hE_eq : E = permUnitaryHom n σ *
      (pauliXUnitary a * diagRootUnitary f * (pauliXUnitary a)⁻¹ * (diagRootUnitary f)⁻¹) *
      (permUnitaryHom n σ)⁻¹ := by
    simp only [E, pauliXUnitary_inv]; group
  have hE_diag : IsDiagonal E := by
    rw [hE_eq, pauliXUnitary_eq_permUnitaryHom]
    exact (((diagRootUnitary_isDiagonal f).conj_perm _).mul
      (diagRootUnitary_isDiagonal f).inv).conj_perm σ
  have hE_entry : ∀ x : Fin n → Bool, diagEntry E x = zmodRoot 3 (f (σ x + a) - f (σ x)) := by
    intro x
    rw [hE_eq, diagEntry_conj_perm, hσ_inv, pauliXUnitary_eq_permUnitaryHom,
      ((diagRootUnitary_isDiagonal f).conj_perm _).diagEntry_mul (diagRootUnitary_isDiagonal f).inv,
      diagEntry_conj_perm, (diagRootUnitary_isDiagonal f).diagEntry_inv,
      diagEntry_diagRootUnitary, diagEntry_diagRootUnitary]
    have hinv : (Equiv.addRight a)⁻¹ (σ x) = σ x + a := by
      change Equiv.addRight (-a) (σ x) = σ x + a
      have hneg : (-a : Fin n → Bool) = a := by
        ext i; exact (add_eq_zero_iff_eq_neg.mp (Cslib.BitString.add_self a) ▸ rfl)
      simp [Equiv.addRight, hneg]
    rw [hinv, zmodRoot_sub]
  have hphase_eq : phaseUnitary n (zmodRoot 3 (-f a)) (zmodRoot_unit 3 (-f a)) * E =
      diagRootUnitary g := by
    apply IsDiagonal.ext ((phaseUnitary_isDiagonal _ _).mul hE_diag) (diagRootUnitary_isDiagonal g)
    intro x
    rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul hE_diag, diagEntry_phaseUnitary,
      hE_entry x, diagEntry_diagRootUnitary, ← zmodRoot_add]
    congr 1; dsimp only [g]; abel
  have hg_mem : diagRootUnitary g ∈ diagHierarchySet n 2 := by
    rw [mem_diagHierarchySet_iff]
    refine ⟨diagRootUnitary_isDiagonal g, ?_, ?_⟩
    · rw [diagEntry_diagRootUnitary]; simp [g, hσ0, hf0]
    · rw [← hphase_eq]
      exact (phaseUnitary_mul_mem_cliffordHierarchy_iff (by omega) _ _ _).mpr
        ((mem_cliffordGroup_iff E).mp hC)
  rcases (mem_diagHierarchySet_iff_isDiagHierarchyCoeff (by omega : 1 ≤ 2) _).mp hg_mem with
    ⟨h, hh, hgh⟩
  have hlift : g = fun x => doubleLift 2 (h x) := by
    apply diagRootUnitary_injective n 3
    apply IsDiagonal.ext (diagRootUnitary_isDiagonal _) (diagRootUnitary_isDiagonal _)
    intro x
    have hx := congr_arg (fun U : QubitUnitary n => diagEntry U x) hgh
    rw [diagEntry_diagRootUnitary, diagEntry_diagRootUnitary] at hx
    rw [diagEntry_diagRootUnitary, diagEntry_diagRootUnitary, zmodRoot_doubleLift, hx]
  have hcoeff : ∀ S, mobiusCoeff g S = doubleLift 2 (mobiusCoeff h S) := fun S => by
    rw [hlift]; exact mobiusCoeff_map (doubleLift 2) h S
  have hh' := (isDiagHierarchyCoeff_iff 2 h).mp hh
  refine ⟨fun S hS3 => ?_, fun S hS2 => ?_⟩
  · have hhdvd := hh'.2 S (Finset.card_pos.mp (by omega))
    have hpow0 : ((2 : ZMod (2 ^ 2)) ^ (S.card - 1)) = 0 := by
      have hcast : ((2 : ZMod (2 ^ 2)) ^ (S.card - 1)) =
          ((2 ^ (S.card - 1) : ℕ) : ZMod (2 ^ 2)) := by push_cast; rfl
      rw [hcast, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow 2 (by omega)
    rw [hpow0, zero_dvd_iff] at hhdvd
    rw [hcoeff S, hhdvd, map_zero]
  · have hhdvd := hh'.2 S (Finset.card_pos.mp (by omega))
    rw [hS2] at hhdvd
    have h4 := (two_pow_succ_dvd_doubleLift_iff 2 1 (mobiusCoeff h S)).mpr hhdvd
    rw [← hcoeff S] at h4
    rwa [show ((2 : ZMod (2 ^ 3)) ^ (1 + 1)) = 4 by decide] at h4

/-! ### Diagonalization & Clifford Factorization Helpers -/

/-- A `ZMod 8` diagonal unitary whose Möbius coefficients satisfy `2 ∣ c_S` (`|S| = 1`),
`4 ∣ c_S` (`|S| = 2`), and `c_S = 0` (`|S| ≥ 3`) lies in `cliffordGroup n`. -/
private theorem diagRootUnitary_mem_cliffordGroup_of_coeffs {n : ℕ}
    (f : (Fin n → Bool) → ZMod (2 ^ 3)) (hf0 : f 0 = 0)
    (h1 : ∀ S : Finset (Fin n), S.card = 1 → (2 : ZMod (2 ^ 3)) ∣ mobiusCoeff f S)
    (h2 : ∀ S : Finset (Fin n), S.card = 2 → (4 : ZMod (2 ^ 3)) ∣ mobiusCoeff f S)
    (h3 : ∀ S : Finset (Fin n), 3 ≤ S.card → mobiusCoeff f S = 0) :
    diagRootUnitary f ∈ cliffordGroup n := by
  have heven : ∀ S : Finset (Fin n), ∃ d : ZMod (2 ^ 2), doubleLift 2 d = mobiusCoeff f S := by
    intro S
    rw [mem_range_doubleLift_iff 2]
    by_cases h0 : S.card = 0
    · rw [Finset.card_eq_zero.mp h0, mobiusCoeff_empty, hf0]; exact dvd_zero _
    · by_cases hc1 : S.card = 1
      · exact h1 S hc1
      · by_cases hc2 : S.card = 2
        · exact dvd_trans (show (2 : ZMod (2 ^ 3)) ∣ 4 from ⟨2, by decide⟩) (h2 S hc2)
        · rw [h3 S (by omega)]; exact dvd_zero _
  choose d hd using heven
  let h : (Fin n → Bool) → ZMod (2 ^ 2) := mobiusEval d
  have hlift : ∀ x : Fin n → Bool, doubleLift 2 (h x) = f x := fun x => by
    dsimp only [h]
    rw [← mobiusEval_mobiusCoeff f x, mobiusEval_eq, mobiusEval_eq, map_sum]
    apply Finset.sum_congr rfl; intro S _
    exact hd S
  have hdhc : IsDiagHierarchyCoeff 2 h := by
    rw [isDiagHierarchyCoeff_iff]
    refine ⟨?_, fun S hSne => ?_⟩
    · apply doubleLift_injective 2
      rw [map_zero, hlift 0, hf0]
    · rw [mobiusCoeff_mobiusEval]
      by_cases hc1 : S.card = 1
      · rw [hc1]; simp
      · by_cases hc2 : S.card = 2
        · rw [hc2]
          have h4 := h2 S hc2
          rw [← hd S] at h4
          have h4' : ((2 : ZMod (2 ^ 3)) ^ (1 + 1)) ∣ doubleLift 2 (d S) := by
            rwa [show ((2 : ZMod (2 ^ 3)) ^ (1 + 1)) = 4 by decide]
          exact (two_pow_succ_dvd_doubleLift_iff 2 1 (d S)).mp h4'
        · have hpos : 0 < S.card := Finset.card_pos.mpr hSne
          have hd0 : d S = 0 := by
            apply doubleLift_injective 2
            rw [map_zero, hd S, h3 S (by omega)]
          rw [hd0]; exact dvd_zero _
  have heq : diagRootUnitary f = diagRootUnitary h := by
    apply IsDiagonal.ext (diagRootUnitary_isDiagonal _) (diagRootUnitary_isDiagonal _)
    intro x
    rw [diagEntry_diagRootUnitary, diagEntry_diagRootUnitary, ← hlift x, zmodRoot_doubleLift]
  rw [heq]
  have hmem := (mem_diagHierarchySet_iff_isDiagHierarchyCoeff (by omega : 1 ≤ 2)
    (diagRootUnitary h)).mpr ⟨h, hdhc, rfl⟩
  exact (mem_cliffordGroup_iff _).mpr ((mem_diagHierarchySet_iff _).mp hmem).2.2

/-- `singleH t` commutes with any diagonal unitary whose entries do not depend on wire `t`. -/
private theorem singleH_mul_diag_comm {n : ℕ} (t : Fin n) {D : QubitUnitary n}
    (hD : IsDiagonal D) (hind : ∀ x b, diagEntry D (Function.update x t b) = diagEntry D x) :
    singleH t * D = D * singleH t := by
  apply Subtype.ext; ext y x
  rw [unitary_mul_val, unitary_mul_val, hD.val_eq_diagonal, Matrix.mul_diagonal,
    Matrix.diagonal_mul, singleH_apply]
  by_cases hoff : ∀ j, j ≠ t → y j = x j
  · have hyx : y = Function.update x t (y t) := by
      ext j
      by_cases hj : j = t
      · subst hj; simp
      · simp [hj, hoff j hj]
    rw [hyx, hind x (y t)]
    ring
  · simp [hoff]

/-- Conjugating a controlled-`X` times controlled-`Z` (`CCX * CCZ = CCiY` on wire `t`) by
`singleS t * singleH t` produces a diagonal unitary (`main.tex:313`). -/
private theorem singleH_singleS_conj_toffoli_mul_ccz_isDiagonal {n : ℕ} (t : Fin n)
    (cond : (Fin n → Bool) → Bool)
    (hcond : ∀ x b, cond (Function.update x t b) = cond x)
    (σ : Equiv.Perm (Fin n → Bool))
    (hσ : ∀ x, σ x = Function.update x t (x t ^^ cond x))
    (C : QubitUnitary n) (hC : IsDiagonal C)
    (hC_entry : ∀ x, diagEntry C x = if cond x && x t then (-1 : ℂ) else 1) :
    IsDiagonal ((singleH t * (singleS t)⁻¹) * (permUnitaryHom n σ * C) *
      (singleS t * singleH t)) := by
  let M : QubitUnitary n := (singleS t)⁻¹ * (permUnitaryHom n σ * C) * singleS t
  have hM_apply : ∀ y z : Fin n → Bool,
      M.1 y z = if y = σ z then
          (if y t then (-Complex.I) else 1) * diagEntry C z * (if z t then Complex.I else 1)
        else 0 := by
    intro y z
    have hSinv : diagEntry (singleS t)⁻¹ y = if y t then -Complex.I else 1 := by
      rw [(singleS_isDiagonal t).diagEntry_inv, diagEntry_singleS]
      cases y t <;> simp
    have hM1 : M = ((singleS t)⁻¹ * permUnitaryHom n σ) * (C * singleS t) := by
      simp only [M]; group
    rw [hM1, unitary_mul_val, (hC.mul (singleS_isDiagonal t)).val_eq_diagonal, Matrix.mul_diagonal,
      unitary_mul_val, (singleS_isDiagonal t).inv.val_eq_diagonal, Matrix.diagonal_mul,
      permUnitaryHom_apply, hC.diagEntry_mul (singleS_isDiagonal t), hSinv, diagEntry_singleS]
    by_cases hyz : y = σ z
    · simp [hyz, mul_assoc]
    · simp [hyz]
  have hoff_zero : ∀ y x : Fin n → Bool, y ≠ x →
      ((singleH t * (singleS t)⁻¹) * (permUnitaryHom n σ * C) *
        (singleS t * singleH t)).1 y x = 0 := by
    intro y x hyx
    have hrew : ((singleH t * (singleS t)⁻¹) * (permUnitaryHom n σ * C) *
        (singleS t * singleH t)) = (singleH t * M) * singleH t := by
      simp only [M]; group
    rw [hrew, unitary_mul_val, Matrix.mul_apply]
    by_cases hoff : ∀ j, j ≠ t → y j = x j
    · have hyti : y t ≠ x t := fun heq => hyx (funext fun j =>
        if hj : j = t then hj ▸ heq else hoff j hj)
      let z0 : Fin n → Bool := Function.update x t false
      let z1 : Fin n → Bool := Function.update x t true
      have hz01 : z0 ≠ z1 := fun h => by have := congr_fun h t; simp [z0, z1] at this
      have hM_mul : ∀ z : Fin n → Bool,
          (singleH t * M).1 y z = (singleH t).1 y (σ z) *
            ((if (σ z) t then (-Complex.I) else 1) * diagEntry C z *
              (if z t then Complex.I else 1)) := by
        intro z
        rw [unitary_mul_val, Matrix.mul_apply, Finset.sum_eq_single (σ z)]
        · rw [hM_apply (σ z) z]; simp
        · intro w _ hw; rw [hM_apply w z, ite_eq_right hw, mul_zero]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have hout : ∀ z : Fin n → Bool, z ∉ ({z0, z1} : Finset _) →
          (singleH t * M).1 y z * (singleH t).1 z x = 0 := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        have hnot : ¬ (∀ j, j ≠ t → z j = x j) := by
          intro hzx
          cases hzt : z t
          · apply hz.1; ext j
            by_cases hj : j = t
            · subst hj; simp [z0, hzt]
            · simp [z0, hj, hzx j hj]
          · apply hz.2; ext j
            by_cases hj : j = t
            · subst hj; simp [z1, hzt]
            · simp [z1, hj, hzx j hj]
        simp [singleH_apply, hnot]
      rw [← Finset.sum_subset (Finset.subset_univ {z0, z1}) (fun z _ hz => hout z hz),
        Finset.sum_pair hz01, hM_mul z0, hM_mul z1]
      have hz0y : ∀ j, j ≠ t → y j = σ z0 j := fun j hj => by
        rw [hσ, Function.update_of_ne hj]; simp [z0, hj, hoff j hj]
      have hz1y : ∀ j, j ≠ t → y j = σ z1 j := fun j hj => by
        rw [hσ, Function.update_of_ne hj]; simp [z1, hj, hoff j hj]
      have hz0x : ∀ j, j ≠ t → z0 j = x j := fun j hj => by simp [z0, hj]
      have hz1x : ∀ j, j ≠ t → z1 j = x j := fun j hj => by simp [z1, hj]
      have hcz0 : cond z0 = cond x := hcond x false
      have hcz1 : cond z1 = cond x := hcond x true
      have hσ0 : σ z0 t = cond x := by
        rw [hσ, Function.update_self, hcz0]; simp [z0]
      have hσ1 : σ z1 t = !cond x := by
        rw [hσ, Function.update_self, hcz1]; simp [z1]
      have hzt0 : z0 t = false := by simp [z0]
      have hzt1 : z1 t = true := by simp [z1]
      simp only [singleH_apply, eq_true hz0y, eq_true hz1y, eq_true hz0x, eq_true hz1x, ↓reduceIte,
        hC_entry, hcz0, hcz1, hσ0, hσ1, hzt0, hzt1]
      cases hc : cond x <;> cases hyt : y t <;> cases hxt : x t
      · exact absurd (hyt.trans hxt.symm) hyti
      · simp only [Bool.and_false, Bool.and_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte]; ring_nf; rw [Complex.I_sq]; ring
      · simp only [Bool.and_false, Bool.and_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte]; ring_nf; rw [Complex.I_sq]; ring
      · exact absurd (hyt.trans hxt.symm) hyti
      · exact absurd (hyt.trans hxt.symm) hyti
      · simp only [Bool.and_false, Bool.and_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]; ring_nf
      · simp only [Bool.and_false, Bool.and_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]; ring_nf
      · exact absurd (hyt.trans hxt.symm) hyti
    · apply Finset.sum_eq_zero; intro z _
      by_cases hzx : ∀ j, j ≠ t → z j = x j
      · rw [unitary_mul_val, Matrix.mul_apply, Finset.sum_eq_single (σ z)]
        · have hnot : ¬ (∀ j, j ≠ t → y j = σ z j) := fun hyz => hoff fun j hj => by
            have h1 := hyz j hj
            rw [hσ, Function.update_of_ne hj] at h1
            exact h1.trans (hzx j hj)
          simp [singleH_apply, hnot]
        · intro w _ hw; rw [hM_apply w z, ite_eq_right hw, mul_zero]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · simp [singleH_apply, hzx]
  let W : QubitUnitary n :=
    (singleH t * (singleS t)⁻¹) * (permUnitaryHom n σ * C) * (singleS t * singleH t)
  have hunit : ∀ x : Fin n → Bool, star (W.1 x x) * W.1 x x = 1 := fun x => by
    have h1 : (W⁻¹ * W).1 x x = 1 := by simp
    rw [unitary_mul_val, unitary_inv_val, Matrix.mul_apply, Finset.sum_eq_single x] at h1
    · simpa [Matrix.conjTranspose_apply] using h1
    · intro y _ hyx; rw [hoff_zero y x hyx, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hW_eq : W = diagUnitary (fun x => W.1 x x) hunit := by
    apply Subtype.ext; ext y x
    rw [diagUnitary_val]
    by_cases h : y = x
    · subst h; simp
    · rw [Matrix.diagonal_apply_ne _ h]; exact hoff_zero y x h
  change IsDiagonal W
  rw [hW_eq]
  exact diagUnitary_isDiagonal _ _

/-! ### Exact Mod-8 Elimination for 3-Qubit and 4-Qubit Toffoli Monomials -/

private def ccx012Fn (x : Fin 3 → Bool) : Fin 3 → Bool :=
  Function.update x 2 (x 2 ^^ (x 0 && x 1))

private def ccx234Fn (x : Fin 4 → Bool) : Fin 4 → Bool :=
  Function.update x 3 (x 3 ^^ (x 1 && x 2))

private theorem zmod8_two_dvd_iff (c : ZMod (2 ^ 3)) :
    (2 : ZMod (2 ^ 3)) ∣ c ↔ 4 * c = 0 := by
  constructor
  · rintro ⟨q, rfl⟩; revert q; decide
  · intro h
    have hcases : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 := by revert c h; decide
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩

private theorem zmod8_four_dvd_iff (c : ZMod (2 ^ 3)) :
    (4 : ZMod (2 ^ 3)) ∣ c ↔ 2 * c = 0 := by
  constructor
  · rintro ⟨q, rfl⟩; revert q; decide
  · intro h
    have hcases : c = 0 ∨ c = 4 := by revert c h; decide
    rcases hcases with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

private theorem zmod8_four_dvd_cases (c : ZMod (2 ^ 3)) :
    (4 : ZMod (2 ^ 3)) ∣ c → c = 0 ∨ c = 4 := by
  rintro ⟨q, rfl⟩; revert q; decide

private theorem zmod8_toffoli_solve {a b1 b2 c d : ZMod (2 ^ 3)}
    (ha : (2 : ZMod (2 ^ 3)) ∣ a) (hc : (4 : ZMod (2 ^ 3)) ∣ c)
    (h1 : (4 : ZMod (2 ^ 3)) ∣ (6 * a + 7 * b1 + 7 * c))
    (h2 : (4 : ZMod (2 ^ 3)) ∣ (6 * a + 7 * b2 + 7 * c))
    (h3 : (4 : ZMod (2 ^ 3)) ∣ (6 * d + 6 * b1 + 6 * b2 + 7 * c)) :
    (4 : ZMod (2 ^ 3)) ∣ b1 ∧ (4 : ZMod (2 ^ 3)) ∣ b2 ∧ (2 : ZMod (2 ^ 3)) ∣ d := by
  have hstep : ∀ x y z : ZMod (2 ^ 3),
      4 * x = 0 → 2 * z = 0 → 2 * (6 * x + 7 * y + 7 * z) = 0 → 2 * y = 0 := by decide
  have hb1 : (4 : ZMod (2 ^ 3)) ∣ b1 := (zmod8_four_dvd_iff _).mpr
    (hstep a b1 c ((zmod8_two_dvd_iff _).mp ha) ((zmod8_four_dvd_iff _).mp hc)
      ((zmod8_four_dvd_iff _).mp h1))
  have hb2 : (4 : ZMod (2 ^ 3)) ∣ b2 := (zmod8_four_dvd_iff _).mpr
    (hstep a b2 c ((zmod8_two_dvd_iff _).mp ha) ((zmod8_four_dvd_iff _).mp hc)
      ((zmod8_four_dvd_iff _).mp h2))
  have hd : (2 : ZMod (2 ^ 3)) ∣ d := by
    rcases zmod8_four_dvd_cases b1 hb1 with rfl | rfl <;>
      rcases zmod8_four_dvd_cases b2 hb2 with rfl | rfl <;>
      rcases zmod8_four_dvd_cases c hc with rfl | rfl <;>
      · rw [zmod8_two_dvd_iff]
        rw [zmod8_four_dvd_iff] at h3
        revert d h3; decide
  exact ⟨hb1, hb2, hd⟩

/-- Every 3-qubit level-3 monomial gate `ccx012Perm * diagRootUnitary f ∈ CH_3^3` is
semi-Clifford. -/
private theorem ccx012_mul_diag_isSemiClifford {f : (Fin 3 → Bool) → ZMod (2 ^ 3)}
    (hf0 : f 0 = 0)
    (heven : ∀ S : Finset (Fin 3), 2 ≤ S.card → (2 : ZMod (2 ^ 3)) ∣ mobiusCoeff f S)
    (hCH : permUnitaryHom 3 ccx012Perm * diagRootUnitary f ∈ cliffordHierarchy 3 3) :
    IsSemiClifford (permUnitaryHom 3 ccx012Perm * diagRootUnitary f) := by
  let c : Finset (Fin 3) → ZMod (2 ^ 3) := mobiusCoeff f
  have hdiff : ∀ (j : Fin 3) (S : Finset (Fin 3)), S.card = 2 →
      (4 : ZMod (2 ^ 3)) ∣
        ∑ U : Finset (Fin 3),
          mc8 (fun x =>
            (if U ⊆ suppOf (ccx012Fn x + singleBit j) then (1 : ZMod (2 ^ 3)) else 0) -
            (if U ⊆ suppOf (ccx012Fn x) then 1 else 0) -
            (if U ⊆ suppOf (singleBit j) then 1 else 0)) S * c U := by
    intro j S hS2
    have h0 : ccx012Perm 0 = 0 := by rw [ccx012Perm_apply]; ext i; fin_cases i <;> rfl
    have hcon := (ch3_monomial_diff_constraints h0 ccx012Perm_inv
      ccx012Perm_mem_cliffordHierarchy_three hf0 hCH (singleBit j)).2 S hS2
    have heq : (fun x => f (ccx012Perm x + singleBit j) - f (ccx012Perm x) - f (singleBit j)) =
        (fun x => f (ccx012Fn x + singleBit j) - f (ccx012Fn x) - f (singleBit j)) := by
      ext x; rw [ccx012Perm_apply]; rfl
    rw [heq, mobiusCoeff_perm_conj_eq] at hcon
    exact hcon
  -- Evaluate the 4 triangular equations via computable `mc8` + `decide`
  have hEq1 : (4 : ZMod (2 ^ 3)) ∣ c {0, 1, 2} := by
    have hraw := hdiff 0 {1, 2} (by decide)
    have hcoef : ∀ U : Finset (Fin 3),
        mc8 (fun x =>
          (if U ⊆ suppOf (ccx012Fn x + indOf {0}) then (1 : ZMod (2 ^ 3)) else 0) -
          (if U ⊆ suppOf (ccx012Fn x) then 1 else 0) -
          (if U ⊆ suppOf (indOf {0}) then 1 else 0)) {1, 2} =
        if U = {0, 1, 2} then 1 else 0 := by decide
    have hsb : singleBit (0 : Fin 3) = indOf {0} := by rw [← bitInd_singleton, indOf_eq]
    rw [hsb] at hraw
    simp_rw [hcoef] at hraw
    simpa using hraw
  have hEq2 : (4 : ZMod (2 ^ 3)) ∣
      (6 * c {0, 1} + 7 * c {0, 2} + 7 * c {0, 1, 2}) := by
    have hraw := hdiff 0 {0, 1} (by decide)
    have hcoef : ∀ U : Finset (Fin 3),
        mc8 (fun x =>
          (if U ⊆ suppOf (ccx012Fn x + indOf {0}) then (1 : ZMod (2 ^ 3)) else 0) -
          (if U ⊆ suppOf (ccx012Fn x) then 1 else 0) -
          (if U ⊆ suppOf (indOf {0}) then 1 else 0)) {0, 1} =
        if U = {0, 1} then 6 else if U = {0, 2} then 7 else
          if U = {0, 1, 2} then 7 else 0 := by decide
    have hsb : singleBit (0 : Fin 3) = indOf {0} := by rw [← bitInd_singleton, indOf_eq]
    rw [hsb] at hraw
    simp_rw [hcoef] at hraw
    have hsum : ∑ U : Finset (Fin 3),
        (if U = {0, 1} then (6 : ZMod (2 ^ 3)) else if U = {0, 2} then 7 else
          if U = {0, 1, 2} then 7 else 0) * c U =
        6 * c {0, 1} + 7 * c {0, 2} + 7 * c {0, 1, 2} := by
      have hsub : ∀ U : Finset (Fin 3), U ∉ ({({0, 1} : Finset (Fin 3)), {0, 2}, {0, 1, 2}} :
          Finset _) →
          (if U = {0, 1} then (6 : ZMod (2 ^ 3)) else if U = {0, 2} then 7 else
            if U = {0, 1, 2} then 7 else 0) * c U = 0 := by
        intro U hU; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hU
        simp [hU.1, hU.2.1, hU.2.2]
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun U _ hU => hsub U hU)]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [↓reduceIte, show ({0, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
        show ({0, 1, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
        show ({0, 1, 2} : Finset (Fin 3)) ≠ {0, 2} by decide]
      abel
    rwa [hsum] at hraw
  have hEq3 : (4 : ZMod (2 ^ 3)) ∣
      (6 * c {0, 1} + 7 * c {1, 2} + 7 * c {0, 1, 2}) := by
    have hraw := hdiff 1 {0, 1} (by decide)
    have hcoef : ∀ U : Finset (Fin 3),
        mc8 (fun x =>
          (if U ⊆ suppOf (ccx012Fn x + indOf {1}) then (1 : ZMod (2 ^ 3)) else 0) -
          (if U ⊆ suppOf (ccx012Fn x) then 1 else 0) -
          (if U ⊆ suppOf (indOf {1}) then 1 else 0)) {0, 1} =
        if U = {0, 1} then 6 else if U = {1, 2} then 7 else
          if U = {0, 1, 2} then 7 else 0 := by decide
    have hsb : singleBit (1 : Fin 3) = indOf {1} := by rw [← bitInd_singleton, indOf_eq]
    rw [hsb] at hraw
    simp_rw [hcoef] at hraw
    have hsum : ∑ U : Finset (Fin 3),
        (if U = {0, 1} then (6 : ZMod (2 ^ 3)) else if U = {1, 2} then 7 else
          if U = {0, 1, 2} then 7 else 0) * c U =
        6 * c {0, 1} + 7 * c {1, 2} + 7 * c {0, 1, 2} := by
      have hsub : ∀ U : Finset (Fin 3), U ∉ ({({0, 1} : Finset (Fin 3)), {1, 2}, {0, 1, 2}} :
          Finset _) →
          (if U = {0, 1} then (6 : ZMod (2 ^ 3)) else if U = {1, 2} then 7 else
            if U = {0, 1, 2} then 7 else 0) * c U = 0 := by
        intro U hU; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hU
        simp [hU.1, hU.2.1, hU.2.2]
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun U _ hU => hsub U hU)]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [↓reduceIte, show ({1, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
        show ({0, 1, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
        show ({0, 1, 2} : Finset (Fin 3)) ≠ {1, 2} by decide]
      abel
    rwa [hsum] at hraw
  have hEq4 : (4 : ZMod (2 ^ 3)) ∣
      (6 * c {2} + 6 * c {0, 2} + 6 * c {1, 2} + 7 * c {0, 1, 2}) := by
    have hraw := hdiff 2 {0, 1} (by decide)
    have hcoef : ∀ U : Finset (Fin 3),
        mc8 (fun x =>
          (if U ⊆ suppOf (ccx012Fn x + indOf {2}) then (1 : ZMod (2 ^ 3)) else 0) -
          (if U ⊆ suppOf (ccx012Fn x) then 1 else 0) -
          (if U ⊆ suppOf (indOf {2}) then 1 else 0)) {0, 1} =
        if U = {2} then 6 else if U = {0, 2} then 6 else
          if U = {1, 2} then 6 else if U = {0, 1, 2} then 7 else 0 := by decide
    have hsb : singleBit (2 : Fin 3) = indOf {2} := by rw [← bitInd_singleton, indOf_eq]
    rw [hsb] at hraw
    simp_rw [hcoef] at hraw
    have hsum : ∑ U : Finset (Fin 3),
        (if U = {2} then (6 : ZMod (2 ^ 3)) else if U = {0, 2} then 6 else
          if U = {1, 2} then 6 else if U = {0, 1, 2} then 7 else 0) * c U =
        6 * c {2} + 6 * c {0, 2} + 6 * c {1, 2} + 7 * c {0, 1, 2} := by
      have hsub : ∀ U : Finset (Fin 3),
          U ∉ ({({2} : Finset (Fin 3)), {0, 2}, {1, 2}, {0, 1, 2}} : Finset _) →
          (if U = {2} then (6 : ZMod (2 ^ 3)) else if U = {0, 2} then 6 else
            if U = {1, 2} then 6 else if U = {0, 1, 2} then 7 else 0) * c U = 0 := by
        intro U hU; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hU
        simp [hU.1, hU.2.1, hU.2.2.1, hU.2.2.2]
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun U _ hU => hsub U hU)]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [↓reduceIte,
        show ({0, 2} : Finset (Fin 3)) ≠ {2} by decide,
        show ({1, 2} : Finset (Fin 3)) ≠ {2} by decide,
        show ({1, 2} : Finset (Fin 3)) ≠ {0, 2} by decide,
        show ({0, 1, 2} : Finset (Fin 3)) ≠ {2} by decide,
        show ({0, 1, 2} : Finset (Fin 3)) ≠ {0, 2} by decide,
        show ({0, 1, 2} : Finset (Fin 3)) ≠ {1, 2} by decide]
      abel
    rwa [hsum] at hraw
  -- Solve the mod-8 divisibilities
  have hev01 : (2 : ZMod (2 ^ 3)) ∣ c {0, 1} := heven {0, 1} (by decide)
  rcases zmod8_toffoli_solve hev01 hEq1 hEq2 hEq3 hEq4 with ⟨hc02, hc12, hc2⟩
  -- Split `f = f_off + f_ccz + f_cliff`
  let f_off : (Fin 3 → Bool) → ZMod (2 ^ 3) :=
    mobiusEval (fun U => if (2 : Fin 3) ∉ U then c U else 0)
  let f_ccz : (Fin 3 → Bool) → ZMod (2 ^ 3) :=
    mobiusEval (fun U => if U = {0, 1, 2} then c U else 0)
  let f_cliff : (Fin 3 → Bool) → ZMod (2 ^ 3) :=
    mobiusEval (fun U => if (2 : Fin 3) ∈ U ∧ U ≠ {0, 1, 2} then c U else 0)
  have hf_split : f = f_off + f_ccz + f_cliff := by
    ext x
    rw [Pi.add_apply, Pi.add_apply, ← mobiusEval_mobiusCoeff f x]
    simp only [f_off, f_ccz, f_cliff, mobiusEval_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro U _
    by_cases h2 : (2 : Fin 3) ∈ U
    · by_cases hall : U = {0, 1, 2} <;> simp [h2, hall, c]
    · have hne : U ≠ {0, 1, 2} := fun h => h2 (by rw [h]; decide)
      simp [h2, hne, c]
  have hD_cliff : diagRootUnitary f_cliff ∈ cliffordGroup 3 := by
    apply diagRootUnitary_mem_cliffordGroup_of_coeffs
    · simp [f_cliff, mobiusEval_eq]
    · intro S hS1
      rw [mobiusCoeff_mobiusEval]
      split_ifs with hcond
      · have hS2 : S = {2} := by
          rcases Finset.card_eq_one.mp hS1 with ⟨a, rfl⟩
          have : (2 : Fin 3) = a := Finset.mem_singleton.mp hcond.1
          rw [this]
        rw [hS2]; exact hc2
      · exact dvd_zero _
    · intro S hS2
      rw [mobiusCoeff_mobiusEval]
      split_ifs with hcond
      · have hcases : S = {0, 2} ∨ S = {1, 2} := by
          revert S hS2 hcond; decide
        rcases hcases with rfl | rfl
        · exact hc02
        · exact hc12
      · exact dvd_zero _
    · intro S hS3
      rw [mobiusCoeff_mobiusEval]
      have hU : S = {0, 1, 2} := by
        have hle : S ⊆ {0, 1, 2} := fun x _ => by fin_cases x <;> decide
        exact Finset.eq_of_subset_of_card_le hle (by simpa using hS3)
      simp [hU]
  have hD_off_comm : singleH (2 : Fin 3) * diagRootUnitary f_off =
      diagRootUnitary f_off * singleH (2 : Fin 3) := by
    apply singleH_mul_diag_comm 2 (diagRootUnitary_isDiagonal _)
    intro x b
    rw [diagEntry_diagRootUnitary, diagEntry_diagRootUnitary]
    congr 1
    simp only [f_off, mobiusEval_eq]
    rw [← Finset.sum_filter (p := fun U => (2 : Fin 3) ∉ U),
      ← Finset.sum_filter (p := fun U => (2 : Fin 3) ∉ U)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, mem_bitSupp_iff]
    constructor
    · rintro ⟨hsub, h2⟩
      refine ⟨fun i hi => ?_, h2⟩
      have hne : i ≠ 2 := fun h => h2 (h ▸ hi)
      simpa [Function.update_of_ne hne] using hsub hi
    · rintro ⟨hsub, h2⟩
      refine ⟨fun i hi => ?_, h2⟩
      have hne : i ≠ 2 := fun h => h2 (h ▸ hi)
      rw [Function.update_of_ne hne]; exact hsub hi
  have hsplitU : permUnitaryHom 3 ccx012Perm * diagRootUnitary f =
      (permUnitaryHom 3 ccx012Perm * diagRootUnitary f_ccz) * diagRootUnitary f_off *
        diagRootUnitary f_cliff := by
    rw [hf_split, diagRootUnitary_add, diagRootUnitary_add]
    have hcomm := (diagRootUnitary_isDiagonal f_off).mul_comm (diagRootUnitary_isDiagonal f_ccz)
    calc permUnitaryHom 3 ccx012Perm *
          (diagRootUnitary f_off * diagRootUnitary f_ccz * diagRootUnitary f_cliff)
        = permUnitaryHom 3 ccx012Perm *
            ((diagRootUnitary f_ccz * diagRootUnitary f_off) * diagRootUnitary f_cliff) := by
              rw [hcomm]
      _ = _ := by group
  rw [hsplitU]
  rcases zmod8_four_dvd_cases (c {0, 1, 2}) hEq1 with hccz0 | hccz4
  · -- Case `c {0, 1, 2} = 0`: `H_2` diagonalizes `ccx012Perm * diagRootUnitary f_off`!
    have hf_ccz1 : diagRootUnitary f_ccz = 1 := by
      apply IsDiagonal.ext (diagRootUnitary_isDiagonal _) (isDiagonal_one 3)
      intro x; rw [diagEntry_diagRootUnitary, diagEntry_one]
      have h0 : f_ccz x = 0 := by
        simp only [f_ccz, mobiusEval_eq]
        apply Finset.sum_eq_zero; intro U _; split_ifs with h <;> simp [h, hccz0]
      rw [h0, zmodRoot_zero]
    rw [hf_ccz1, mul_one]
    let g : MCNOTGate 3 := ⟨2, ![some true, some true, none], by decide⟩
    have hg_act : ∀ x : Fin 3 → Bool, g.active x = (x 0 && x 1) := fun x => by
      apply Bool.eq_iff_iff.mpr
      rw [MCNOTGate.active_eq_true_iff, Bool.and_eq_true]
      constructor
      · intro h; exact ⟨h 0 true rfl, h 1 true rfl⟩
      · rintro ⟨h0, h1⟩ i b hi
        fin_cases i
        · cases hi; exact h0
        · cases hi; exact h1
        · cases hi
    have hgPerm : g.toPerm = ccx012Perm := by
      apply Equiv.ext; intro x
      rw [MCNOTGate.toPerm_apply, ccx012Perm_apply, hg_act x]
      change Function.update x 2 (if (x 0 && x 1) = true then !x 2 else x 2) = _
      cases (x 0 && x 1) <;> simp
    have hdiagH : IsDiagonal (singleH (2 : Fin 3) * permUnitaryHom 3 ccx012Perm *
        singleH (2 : Fin 3)) := by
      have h1 : permUnitaryHom 3 ccx012Perm = g.toUnitary := by
        rw [MCNOTGate.toUnitary_eq, hgPerm]
      rw [h1, show (2 : Fin 3) = g.target from rfl, singleH_conj_mcnot_eq_diag g]
      exact diagUnitary_isDiagonal _ _
    rw [isSemiClifford_iff]
    refine ⟨singleH 2, singleH_mem_cliffordGroup 2,
      singleH 2 * diagRootUnitary f_cliff,
      (cliffordGroup 3).mul_mem (singleH_mem_cliffordGroup 2) hD_cliff,
      (singleH 2 * permUnitaryHom 3 ccx012Perm * singleH 2) * diagRootUnitary f_off,
      (mem_diagSubgroup_iff _).mpr (hdiagH.mul (diagRootUnitary_isDiagonal _)), ?_⟩
    calc permUnitaryHom 3 ccx012Perm * diagRootUnitary f_off * diagRootUnitary f_cliff
        = (singleH 2 * singleH 2) * permUnitaryHom 3 ccx012Perm * (singleH 2 * singleH 2) *
            diagRootUnitary f_off * diagRootUnitary f_cliff := by simp
      _ = singleH 2 * (singleH 2 * permUnitaryHom 3 ccx012Perm * singleH 2) *
            (singleH 2 * diagRootUnitary f_off) * diagRootUnitary f_cliff := by group
      _ = singleH 2 * (singleH 2 * permUnitaryHom 3 ccx012Perm * singleH 2) *
            (diagRootUnitary f_off * singleH 2) * diagRootUnitary f_cliff := by rw [hD_off_comm]
      _ = _ := by group
  · -- Case `c {0, 1, 2} = 4`: `H_2 * S_2⁻¹` diagonalizes `ccx012Perm * CCZ * diagRootUnitary f_off`
    have hf_ccz_entry : ∀ x, diagEntry (diagRootUnitary f_ccz) x =
        if (x 0 && x 1) && x 2 then (-1 : ℂ) else 1 := by
      intro x
      rw [diagEntry_diagRootUnitary]
      have hval : f_ccz x = if (x 0 && x 1) && x 2 then 4 else 0 := by
        simp only [f_ccz, mobiusEval_eq, Finset.sum_ite_eq', Finset.mem_powerset]
        have hiff : ({0, 1, 2} : Finset (Fin 3)) ⊆ bitSupp x ↔ ((x 0 && x 1) && x 2) = true := by
          rw [← suppOf_eq]; revert x; decide
        by_cases h : ((x 0 && x 1) && x 2) = true
        · simp [h, hiff.mpr h, hccz4]
        · have h' : ¬ ({0, 1, 2} : Finset (Fin 3)) ⊆ bitSupp x := fun hs => h (hiff.mp hs)
          simp [h, h']
      rw [hval]
      split_ifs
      · have h4 : zmodRoot 3 (4 : ZMod (2 ^ 3)) = -1 := by
          have hcast : (4 : ZMod (2 ^ 3)) = ((4 : ℕ) : ZMod (2 ^ 3)) := rfl
          rw [hcast, zmodRoot_natCast, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, zeta2Pow_succ_sq,
            zeta2Pow_succ_sq, zeta2Pow_one]
        exact h4
      · exact zmodRoot_zero 3
    have hdiagHS : IsDiagonal ((singleH (2 : Fin 3) * (singleS 2)⁻¹) *
        (permUnitaryHom 3 ccx012Perm * diagRootUnitary f_ccz) * (singleS 2 * singleH 2)) :=
      singleH_singleS_conj_toffoli_mul_ccz_isDiagonal 2 (fun x => x 0 && x 1)
        (fun x b => by simp) ccx012Perm ccx012Perm_apply (diagRootUnitary f_ccz)
        (diagRootUnitary_isDiagonal _) hf_ccz_entry
    rw [isSemiClifford_iff]
    refine ⟨singleS 2 * singleH 2,
      (cliffordGroup 3).mul_mem (singleS_mem_cliffordGroup 2) (singleH_mem_cliffordGroup 2),
      (singleH 2 * (singleS 2)⁻¹) * diagRootUnitary f_cliff,
      (cliffordGroup 3).mul_mem ((cliffordGroup 3).mul_mem (singleH_mem_cliffordGroup 2)
        ((cliffordGroup 3).inv_mem (singleS_mem_cliffordGroup 2))) hD_cliff,
      ((singleH 2 * (singleS 2)⁻¹) * (permUnitaryHom 3 ccx012Perm * diagRootUnitary f_ccz) *
        (singleS 2 * singleH 2)) * diagRootUnitary f_off,
      (mem_diagSubgroup_iff _).mpr (hdiagHS.mul (diagRootUnitary_isDiagonal _)), ?_⟩
    have hinv_SH : (singleS (2 : Fin 3) * singleH 2) * (singleH 2 * (singleS 2)⁻¹) = 1 := by
      calc singleS 2 * singleH 2 * (singleH 2 * (singleS 2)⁻¹)
          = singleS 2 * (singleH 2 * singleH 2) * (singleS 2)⁻¹ := by group
        _ = singleS 2 * (singleS 2)⁻¹ := by rw [singleH_mul_self, mul_one]
        _ = 1 := mul_inv_cancel _
    have hcomm_SH_inv : (singleH (2 : Fin 3) * (singleS 2)⁻¹) * diagRootUnitary f_off =
        diagRootUnitary f_off * (singleH (2 : Fin 3) * (singleS 2)⁻¹) := by
      have hSi_comm : (singleS (2 : Fin 3))⁻¹ * diagRootUnitary f_off =
          diagRootUnitary f_off * (singleS (2 : Fin 3))⁻¹ :=
        (singleS_isDiagonal 2).inv.mul_comm (diagRootUnitary_isDiagonal _)
      calc singleH 2 * (singleS 2)⁻¹ * diagRootUnitary f_off
          = singleH 2 * ((singleS 2)⁻¹ * diagRootUnitary f_off) := by group
        _ = singleH 2 * (diagRootUnitary f_off * (singleS 2)⁻¹) := by rw [hSi_comm]
        _ = (singleH 2 * diagRootUnitary f_off) * (singleS 2)⁻¹ := by group
        _ = (diagRootUnitary f_off * singleH 2) * (singleS 2)⁻¹ := by rw [hD_off_comm]
        _ = _ := by group
    calc permUnitaryHom 3 ccx012Perm * diagRootUnitary f_ccz * diagRootUnitary f_off *
          diagRootUnitary f_cliff
        = ((singleS 2 * singleH 2) * (singleH 2 * (singleS 2)⁻¹)) *
            (permUnitaryHom 3 ccx012Perm * diagRootUnitary f_ccz) *
            ((singleS 2 * singleH 2) * (singleH 2 * (singleS 2)⁻¹)) *
            diagRootUnitary f_off * diagRootUnitary f_cliff := by rw [hinv_SH, one_mul, mul_one]
      _ = (singleS 2 * singleH 2) *
            ((singleH 2 * (singleS 2)⁻¹) * (permUnitaryHom 3 ccx012Perm * diagRootUnitary f_ccz) *
              (singleS 2 * singleH 2)) *
            ((singleH 2 * (singleS 2)⁻¹) * diagRootUnitary f_off) *
            diagRootUnitary f_cliff := by group
      _ = (singleS 2 * singleH 2) *
            ((singleH 2 * (singleS 2)⁻¹) * (permUnitaryHom 3 ccx012Perm * diagRootUnitary f_ccz) *
              (singleS 2 * singleH 2)) *
            (diagRootUnitary f_off * (singleH 2 * (singleS 2)⁻¹)) *
            diagRootUnitary f_cliff := by rw [hcomm_SH_inv]
      _ = _ := by group

/-- **Core 4-Qubit Elimination**: Every 4-qubit level-3 monomial gate
`ccx234Perm * diagRootUnitary f ∈ CH_3^4` is semi-Clifford (replaces the 4,096-case sweep of
Algorithm 1 at `main.tex:327–349` with an exact 9-equation $\bmod\, 8$ proof). -/
private theorem ccx234_mul_diag_isSemiClifford {f : (Fin 4 → Bool) → ZMod (2 ^ 3)}
    (hf0 : f 0 = 0)
    (heven : ∀ S : Finset (Fin 4), 2 ≤ S.card → (2 : ZMod (2 ^ 3)) ∣ mobiusCoeff f S)
    (hCH : permUnitaryHom 4 ccx234Perm * diagRootUnitary f ∈ cliffordHierarchy 4 3) :
    IsSemiClifford (permUnitaryHom 4 ccx234Perm * diagRootUnitary f) := by
  let c : Finset (Fin 4) → ZMod (2 ^ 3) := mobiusCoeff f
  have h0 : ccx234Perm 0 = 0 := by rw [ccx234Perm_apply]; ext i; fin_cases i <;> rfl
  have hdiff3 : ∀ (j : Fin 4) (S : Finset (Fin 4)), 3 ≤ S.card →
      ∑ U : Finset (Fin 4),
        mc8 (fun x =>
          (if U ⊆ suppOf (ccx234Fn x + indOf {j}) then (1 : ZMod (2 ^ 3)) else 0) -
          (if U ⊆ suppOf (ccx234Fn x) then 1 else 0) -
          (if U ⊆ suppOf (indOf {j}) then 1 else 0)) S * c U = 0 := by
    intro j S hS3
    have hcon := (ch3_monomial_diff_constraints h0 ccx234Perm_inv
      ccx234Perm_mem_cliffordHierarchy_three hf0 hCH (singleBit j)).1 S hS3
    have hsb : singleBit j = indOf {j} := by rw [← bitInd_singleton, indOf_eq]
    have heq : (fun x => f (ccx234Perm x + singleBit j) - f (ccx234Perm x) - f (singleBit j)) =
        (fun x => f (ccx234Fn x + indOf {j}) - f (ccx234Fn x) - f (indOf {j})) := by
      ext x; rw [ccx234Perm_apply, hsb]; rfl
    rw [heq, mobiusCoeff_perm_conj_eq] at hcon
    exact hcon
  have hdiff2 : ∀ (j : Fin 4) (S : Finset (Fin 4)), S.card = 2 →
      (4 : ZMod (2 ^ 3)) ∣
        ∑ U : Finset (Fin 4),
          mc8 (fun x =>
            (if U ⊆ suppOf (ccx234Fn x + indOf {j}) then (1 : ZMod (2 ^ 3)) else 0) -
            (if U ⊆ suppOf (ccx234Fn x) then 1 else 0) -
            (if U ⊆ suppOf (indOf {j}) then 1 else 0)) S * c U := by
    intro j S hS2
    have hcon := (ch3_monomial_diff_constraints h0 ccx234Perm_inv
      ccx234Perm_mem_cliffordHierarchy_three hf0 hCH (singleBit j)).2 S hS2
    have hsb : singleBit j = indOf {j} := by rw [← bitInd_singleton, indOf_eq]
    have heq : (fun x => f (ccx234Perm x + singleBit j) - f (ccx234Perm x) - f (singleBit j)) =
        (fun x => f (ccx234Fn x + indOf {j}) - f (ccx234Fn x) - f (indOf {j})) := by
      ext x; rw [ccx234Perm_apply, hsb]; rfl
    rw [heq, mobiusCoeff_perm_conj_eq] at hcon
    exact hcon
  -- Helper to reduce a `Finset (Fin 4)` sum over `Finset.univ` against an explicit support list
  have hsum_single : ∀ (A : Finset (Fin 4)) (v : ZMod (2 ^ 3)),
      ∑ U : Finset (Fin 4), (if U = A then v else 0) * c U = v * c A := fun A v => by
    simp
  -- Equation 1 (`j=1, S={0,2,3}`): `c {0,1,2,3} = 0`
  have hc0123 : c {0, 1, 2, 3} = 0 := by
    have hraw := hdiff3 1 {0, 2, 3} (by decide)
    have hcoef : ∀ U : Finset (Fin 4),
        mc8 (fun x =>
          (if U ⊆ suppOf (ccx234Fn x + indOf {1}) then (1 : ZMod (2 ^ 3)) else 0) -
          (if U ⊆ suppOf (ccx234Fn x) then 1 else 0) -
          (if U ⊆ suppOf (indOf {1}) then 1 else 0)) {0, 2, 3} =
        if U = {0, 1, 2, 3} then 1 else 0 := by decide
    simp_rw [hcoef] at hraw; simpa using hraw
  -- Equation 2 (`j=1, S={0,2}`): `4 ∣ c {0,1,2}`
  have hc012_4 : (4 : ZMod (2 ^ 3)) ∣ c {0, 1, 2} := by
    have hraw := hdiff2 1 {0, 2} (by decide)
    have hcoef : ∀ U : Finset (Fin 4),
        mc8 (fun x =>
          (if U ⊆ suppOf (ccx234Fn x + indOf {1}) then (1 : ZMod (2 ^ 3)) else 0) -
          (if U ⊆ suppOf (ccx234Fn x) then 1 else 0) -
          (if U ⊆ suppOf (indOf {1}) then 1 else 0)) {0, 2} =
        if U = {0, 1, 2} then 1 else 0 := by decide
    simp_rw [hcoef] at hraw; simpa using hraw
  -- Equation 3 (`j=1, S={0,1,2}`): `6 c_{012} + 7 c_{013} + 7 c_{0123} = 0` ⇒ `c_{013} = 0`
  have hEq3 : 6 * c {0, 1, 2} + 7 * c {0, 1, 3} + 7 * c {0, 1, 2, 3} = 0 := by
    have hraw := hdiff3 1 {0, 1, 2} (by decide)
    have hcoef : ∀ U : Finset (Fin 4),
        mc8 (fun x =>
          (if U ⊆ suppOf (ccx234Fn x + indOf {1}) then (1 : ZMod (2 ^ 3)) else 0) -
          (if U ⊆ suppOf (ccx234Fn x) then 1 else 0) -
          (if U ⊆ suppOf (indOf {1}) then 1 else 0)) {0, 1, 2} =
        if U = {0, 1, 2} then 6 else if U = {0, 1, 3} then 7 else
          if U = {0, 1, 2, 3} then 7 else 0 := by decide
    simp_rw [hcoef] at hraw
    have hsub : ∀ U : Finset (Fin 4),
        U ∉ ({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {0, 1, 2, 3}} : Finset _) →
        (if U = {0, 1, 2} then (6 : ZMod (2 ^ 3)) else if U = {0, 1, 3} then 7 else
          if U = {0, 1, 2, 3} then 7 else 0) * c U = 0 := by
      intro U hU; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hU
      simp [hU.1, hU.2.1, hU.2.2]
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun U _ hU => hsub U hU),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hraw
    simp only [↓reduceIte,
      show ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({0, 1, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({0, 1, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 3} by decide] at hraw
    simpa [add_assoc] using hraw
  -- Equation 4 (`j=2, S={0,1,2}`): `6 c_{012} + 7 c_{023} + 7 c_{0123} = 0` ⇒ `c_{023} = 0`
  have hEq4 : 6 * c {0, 1, 2} + 7 * c {0, 2, 3} + 7 * c {0, 1, 2, 3} = 0 := by
    have hraw := hdiff3 2 {0, 1, 2} (by decide)
    have hcoef : ∀ U : Finset (Fin 4),
        mc8 (fun x =>
          (if U ⊆ suppOf (ccx234Fn x + indOf {2}) then (1 : ZMod (2 ^ 3)) else 0) -
          (if U ⊆ suppOf (ccx234Fn x) then 1 else 0) -
          (if U ⊆ suppOf (indOf {2}) then 1 else 0)) {0, 1, 2} =
        if U = {0, 1, 2} then 6 else if U = {0, 2, 3} then 7 else
          if U = {0, 1, 2, 3} then 7 else 0 := by decide
    simp_rw [hcoef] at hraw
    have hsub : ∀ U : Finset (Fin 4),
        U ∉ ({({0, 1, 2} : Finset (Fin 4)), {0, 2, 3}, {0, 1, 2, 3}} : Finset _) →
        (if U = {0, 1, 2} then (6 : ZMod (2 ^ 3)) else if U = {0, 2, 3} then 7 else
          if U = {0, 1, 2, 3} then 7 else 0) * c U = 0 := by
      intro U hU; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hU
      simp [hU.1, hU.2.1, hU.2.2]
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun U _ hU => hsub U hU),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hraw
    simp only [↓reduceIte,
      show ({0, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({0, 1, 2, 3} : Finset (Fin 4)) ≠ {0, 1, 2} by decide,
      show ({0, 1, 2, 3} : Finset (Fin 4)) ≠ {0, 2, 3} by decide] at hraw
    simpa [add_assoc] using hraw
  -- Equation 5 (`j=0, S={1,2}`): `4 ∣ c_{03} + c_{012} + c_{013} + c_{023} + c_{0123}`
  have hEq5 : (4 : ZMod (2 ^ 3)) ∣
      (c {0, 3} + c {0, 1, 2} + c {0, 1, 3} + c {0, 2, 3} + c {0, 1, 2, 3}) := by
    have hraw := hdiff2 0 {1, 2} (by decide)
    have hcoef : ∀ U : Finset (Fin 4),
        mc8 (fun x =>
          (if U ⊆ suppOf (ccx234Fn x + indOf {0}) then (1 : ZMod (2 ^ 3)) else 0) -
          (if U ⊆ suppOf (ccx234Fn x) then 1 else 0) -
          (if U ⊆ suppOf (indOf {0}) then 1 else 0)) {1, 2} =
        if U ∈ ({({0, 3} : Finset (Fin 4)), {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 1, 2, 3}} :
          Finset _) then 1 else 0 := by decide
    simp_rw [hcoef] at hraw
    let S5 : Finset (Finset (Fin 4)) := {{0, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 1, 2, 3}}
    have hsub : ∀ U : Finset (Fin 4), U ∉ S5 →
        (if U ∈ S5 then (1 : ZMod (2 ^ 3)) else 0) * c U = 0 := fun U hU => by simp [hU]
    rw [← Finset.sum_subset (Finset.subset_univ S5) (fun U _ hU => hsub U hU)] at hraw
    have hsum : ∑ U ∈ S5, (if U ∈ S5 then (1 : ZMod (2 ^ 3)) else 0) * c U =
        c {0, 3} + c {0, 1, 2} + c {0, 1, 3} + c {0, 2, 3} + c {0, 1, 2, 3} := by
      have h1 : ∑ U ∈ S5, (if U ∈ S5 then (1 : ZMod (2 ^ 3)) else 0) * c U = ∑ U ∈ S5, c U :=
        Finset.sum_congr rfl fun U hU => by simp [hU]
      rw [h1]
      dsimp only [S5]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      abel
    rwa [hsum] at hraw
  -- Equation 6 (`j=1, S={2,3}`): `4 ∣ c_{123}`
  have hc123_4 : (4 : ZMod (2 ^ 3)) ∣ c {1, 2, 3} := by
    have hraw := hdiff2 1 {2, 3} (by decide)
    have hcoef : ∀ U : Finset (Fin 4),
        mc8 (fun x =>
          (if U ⊆ suppOf (ccx234Fn x + indOf {1}) then (1 : ZMod (2 ^ 3)) else 0) -
          (if U ⊆ suppOf (ccx234Fn x) then 1 else 0) -
          (if U ⊆ suppOf (indOf {1}) then 1 else 0)) {2, 3} =
        if U = {1, 2, 3} then 1 else 0 := by decide
    simp_rw [hcoef] at hraw; simpa using hraw
  -- Equation 7 (`j=1, S={1,2}`): `4 ∣ 6 c_{12} + 7 c_{13} + 7 c_{123}`
  have hEq7 : (4 : ZMod (2 ^ 3)) ∣ (6 * c {1, 2} + 7 * c {1, 3} + 7 * c {1, 2, 3}) := by
    have hraw := hdiff2 1 {1, 2} (by decide)
    have hcoef : ∀ U : Finset (Fin 4),
        mc8 (fun x =>
          (if U ⊆ suppOf (ccx234Fn x + indOf {1}) then (1 : ZMod (2 ^ 3)) else 0) -
          (if U ⊆ suppOf (ccx234Fn x) then 1 else 0) -
          (if U ⊆ suppOf (indOf {1}) then 1 else 0)) {1, 2} =
        if U = {1, 2} then 6 else if U = {1, 3} then 7 else
          if U = {1, 2, 3} then 7 else 0 := by decide
    simp_rw [hcoef] at hraw
    have hsub : ∀ U : Finset (Fin 4),
        U ∉ ({({1, 2} : Finset (Fin 4)), {1, 3}, {1, 2, 3}} : Finset _) →
        (if U = {1, 2} then (6 : ZMod (2 ^ 3)) else if U = {1, 3} then 7 else
          if U = {1, 2, 3} then 7 else 0) * c U = 0 := by
      intro U hU; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hU
      simp [hU.1, hU.2.1, hU.2.2]
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun U _ hU => hsub U hU),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hraw
    simp only [↓reduceIte,
      show ({1, 3} : Finset (Fin 4)) ≠ {1, 2} by decide,
      show ({1, 2, 3} : Finset (Fin 4)) ≠ {1, 2} by decide,
      show ({1, 2, 3} : Finset (Fin 4)) ≠ {1, 3} by decide] at hraw
    simpa [add_assoc] using hraw
  -- Equation 8 (`j=2, S={1,2}`): `4 ∣ 6 c_{12} + 7 c_{23} + 7 c_{123}`
  have hEq8 : (4 : ZMod (2 ^ 3)) ∣ (6 * c {1, 2} + 7 * c {2, 3} + 7 * c {1, 2, 3}) := by
    have hraw := hdiff2 2 {1, 2} (by decide)
    have hcoef : ∀ U : Finset (Fin 4),
        mc8 (fun x =>
          (if U ⊆ suppOf (ccx234Fn x + indOf {2}) then (1 : ZMod (2 ^ 3)) else 0) -
          (if U ⊆ suppOf (ccx234Fn x) then 1 else 0) -
          (if U ⊆ suppOf (indOf {2}) then 1 else 0)) {1, 2} =
        if U = {1, 2} then 6 else if U = {2, 3} then 7 else
          if U = {1, 2, 3} then 7 else 0 := by decide
    simp_rw [hcoef] at hraw
    have hsub : ∀ U : Finset (Fin 4),
        U ∉ ({({1, 2} : Finset (Fin 4)), {2, 3}, {1, 2, 3}} : Finset _) →
        (if U = {1, 2} then (6 : ZMod (2 ^ 3)) else if U = {2, 3} then 7 else
          if U = {1, 2, 3} then 7 else 0) * c U = 0 := by
      intro U hU; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hU
      simp [hU.1, hU.2.1, hU.2.2]
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun U _ hU => hsub U hU),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hraw
    simp only [↓reduceIte,
      show ({2, 3} : Finset (Fin 4)) ≠ {1, 2} by decide,
      show ({1, 2, 3} : Finset (Fin 4)) ≠ {1, 2} by decide,
      show ({1, 2, 3} : Finset (Fin 4)) ≠ {2, 3} by decide] at hraw
    simpa [add_assoc] using hraw
  -- Equation 9 (`j=3, S={1,2}`): `4 ∣ 6 c_3 + 6 c_{13} + 6 c_{23} + 7 c_{123}`
  have hEq9 : (4 : ZMod (2 ^ 3)) ∣
      (6 * c {3} + 6 * c {1, 3} + 6 * c {2, 3} + 7 * c {1, 2, 3}) := by
    have hraw := hdiff2 3 {1, 2} (by decide)
    have hcoef : ∀ U : Finset (Fin 4),
        mc8 (fun x =>
          (if U ⊆ suppOf (ccx234Fn x + indOf {3}) then (1 : ZMod (2 ^ 3)) else 0) -
          (if U ⊆ suppOf (ccx234Fn x) then 1 else 0) -
          (if U ⊆ suppOf (indOf {3}) then 1 else 0)) {1, 2} =
        if U = {3} then 6 else if U = {1, 3} then 6 else
          if U = {2, 3} then 6 else if U = {1, 2, 3} then 7 else 0 := by decide
    simp_rw [hcoef] at hraw
    have hsub : ∀ U : Finset (Fin 4),
        U ∉ ({({3} : Finset (Fin 4)), {1, 3}, {2, 3}, {1, 2, 3}} : Finset _) →
        (if U = {3} then (6 : ZMod (2 ^ 3)) else if U = {1, 3} then 6 else
          if U = {2, 3} then 6 else if U = {1, 2, 3} then 7 else 0) * c U = 0 := by
      intro U hU; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hU
      simp [hU.1, hU.2.1, hU.2.2.1, hU.2.2.2]
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun U _ hU => hsub U hU),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hraw
    simp only [↓reduceIte,
      show ({1, 3} : Finset (Fin 4)) ≠ {3} by decide,
      show ({2, 3} : Finset (Fin 4)) ≠ {3} by decide,
      show ({2, 3} : Finset (Fin 4)) ≠ {1, 3} by decide,
      show ({1, 2, 3} : Finset (Fin 4)) ≠ {3} by decide,
      show ({1, 2, 3} : Finset (Fin 4)) ≠ {1, 3} by decide,
      show ({1, 2, 3} : Finset (Fin 4)) ≠ {2, 3} by decide] at hraw
    simpa [add_assoc] using hraw
  -- Solve the two decoupled finite mod-8 systems cleanly
  rw [hc0123] at hEq3 hEq4 hEq5
  have hsolveA : ∀ a012 a013 a023 a03 : ZMod (2 ^ 3),
      (4 : ZMod (2 ^ 3)) ∣ a012 →
      6 * a012 + 7 * a013 + 7 * 0 = 0 →
      6 * a012 + 7 * a023 + 7 * 0 = 0 →
      (4 : ZMod (2 ^ 3)) ∣ (a03 + a012 + a013 + a023 + 0) →
      a013 = 0 ∧ a023 = 0 ∧ (4 : ZMod (2 ^ 3)) ∣ a03 := by
    intro a012 a013 a023 a03 ha012 h3 h4 h5
    rcases zmod8_four_dvd_cases a012 ha012 with rfl | rfl
    · have h13 : a013 = 0 :=
        (by decide : ∀ x : ZMod (2 ^ 3), 6 * 0 + 7 * x + 7 * 0 = 0 → x = 0) a013 h3
      have h23 : a023 = 0 :=
        (by decide : ∀ x : ZMod (2 ^ 3), 6 * 0 + 7 * x + 7 * 0 = 0 → x = 0) a023 h4
      subst h13; subst h23
      exact ⟨rfl, rfl, by simpa using h5⟩
    · have h13 : a013 = 0 :=
        (by decide : ∀ x : ZMod (2 ^ 3), 6 * 4 + 7 * x + 7 * 0 = 0 → x = 0) a013 h3
      have h23 : a023 = 0 :=
        (by decide : ∀ x : ZMod (2 ^ 3), 6 * 4 + 7 * x + 7 * 0 = 0 → x = 0) a023 h4
      subst h13; subst h23
      rw [zmod8_four_dvd_iff] at h5 ⊢
      exact ⟨rfl, rfl, (by decide : ∀ x : ZMod (2 ^ 3),
        2 * (x + 4 + 0 + 0 + 0) = 0 → 2 * x = 0) a03 h5⟩
  rcases hsolveA (c {0, 1, 2}) (c {0, 1, 3}) (c {0, 2, 3}) (c {0, 3})
      hc012_4 hEq3 hEq4 hEq5 with ⟨hc013, hc023, hc03⟩
  rcases zmod8_toffoli_solve (heven {1, 2} (by decide)) hc123_4 hEq7 hEq8 hEq9 with
      ⟨hc13, hc23, hc3⟩
  -- Split `f = f_off + f_ccz + f_cliff`
  let f_off : (Fin 4 → Bool) → ZMod (2 ^ 3) :=
    mobiusEval (fun U => if (3 : Fin 4) ∉ U then c U else 0)
  let f_ccz : (Fin 4 → Bool) → ZMod (2 ^ 3) :=
    mobiusEval (fun U => if U = {1, 2, 3} then c U else 0)
  let f_cliff : (Fin 4 → Bool) → ZMod (2 ^ 3) :=
    mobiusEval (fun U => if (3 : Fin 4) ∈ U ∧ U ≠ {1, 2, 3} then c U else 0)
  have hf_split : f = f_off + f_ccz + f_cliff := by
    ext x
    rw [Pi.add_apply, Pi.add_apply, ← mobiusEval_mobiusCoeff f x]
    simp only [f_off, f_ccz, f_cliff, mobiusEval_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro U _
    by_cases h3 : (3 : Fin 4) ∈ U
    · by_cases hall : U = {1, 2, 3} <;> simp [h3, hall, c]
    · have hne : U ≠ {1, 2, 3} := fun h => h3 (by rw [h]; decide)
      simp [h3, hne, c]
  have hD_cliff : diagRootUnitary f_cliff ∈ cliffordGroup 4 := by
    apply diagRootUnitary_mem_cliffordGroup_of_coeffs
    · simp [f_cliff, mobiusEval_eq]
    · intro S hS1
      rw [mobiusCoeff_mobiusEval]
      split_ifs with hcond
      · have hS3 : S = {3} := by
          rcases Finset.card_eq_one.mp hS1 with ⟨a, rfl⟩
          have : (3 : Fin 4) = a := Finset.mem_singleton.mp hcond.1
          rw [this]
        rw [hS3]; exact hc3
      · exact dvd_zero _
    · intro S hS2
      rw [mobiusCoeff_mobiusEval]
      split_ifs with hcond
      · have hcases : S = {0, 3} ∨ S = {1, 3} ∨ S = {2, 3} := by
          revert S hS2 hcond; decide
        rcases hcases with rfl | rfl | rfl
        · exact hc03
        · exact hc13
        · exact hc23
      · exact dvd_zero _
    · intro S hS3
      rw [mobiusCoeff_mobiusEval]
      split_ifs with hcond
      · have hcases : S = {0, 1, 3} ∨ S = {0, 2, 3} ∨ S = {0, 1, 2, 3} := by
          revert S hS3 hcond; decide
        rcases hcases with rfl | rfl | rfl
        · exact hc013
        · exact hc023
        · exact hc0123
      · rfl
  have hD_off_comm : singleH (3 : Fin 4) * diagRootUnitary f_off =
      diagRootUnitary f_off * singleH (3 : Fin 4) := by
    apply singleH_mul_diag_comm 3 (diagRootUnitary_isDiagonal _)
    intro x b
    rw [diagEntry_diagRootUnitary, diagEntry_diagRootUnitary]
    congr 1
    simp only [f_off, mobiusEval_eq]
    rw [← Finset.sum_filter (p := fun U => (3 : Fin 4) ∉ U),
      ← Finset.sum_filter (p := fun U => (3 : Fin 4) ∉ U)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, mem_bitSupp_iff]
    constructor
    · rintro ⟨hsub, h3⟩
      refine ⟨fun i hi => ?_, h3⟩
      have hne : i ≠ 3 := fun h => h3 (h ▸ hi)
      simpa [Function.update_of_ne hne] using hsub hi
    · rintro ⟨hsub, h3⟩
      refine ⟨fun i hi => ?_, h3⟩
      have hne : i ≠ 3 := fun h => h3 (h ▸ hi)
      rw [Function.update_of_ne hne]; exact hsub hi
  have hsplitU : permUnitaryHom 4 ccx234Perm * diagRootUnitary f =
      (permUnitaryHom 4 ccx234Perm * diagRootUnitary f_ccz) * diagRootUnitary f_off *
        diagRootUnitary f_cliff := by
    rw [hf_split, diagRootUnitary_add, diagRootUnitary_add]
    have hcomm := (diagRootUnitary_isDiagonal f_off).mul_comm (diagRootUnitary_isDiagonal f_ccz)
    calc permUnitaryHom 4 ccx234Perm *
          (diagRootUnitary f_off * diagRootUnitary f_ccz * diagRootUnitary f_cliff)
        = permUnitaryHom 4 ccx234Perm *
            ((diagRootUnitary f_ccz * diagRootUnitary f_off) * diagRootUnitary f_cliff) := by
              rw [hcomm]
      _ = _ := by group
  rw [hsplitU]
  rcases zmod8_four_dvd_cases (c {1, 2, 3}) hc123_4 with hccz0 | hccz4
  · have hf_ccz1 : diagRootUnitary f_ccz = 1 := by
      apply IsDiagonal.ext (diagRootUnitary_isDiagonal _) (isDiagonal_one 4)
      intro x; rw [diagEntry_diagRootUnitary, diagEntry_one]
      have h0' : f_ccz x = 0 := by
        simp only [f_ccz, mobiusEval_eq]
        apply Finset.sum_eq_zero; intro U _; split_ifs with h <;> simp [h, hccz0]
      rw [h0', zmodRoot_zero]
    rw [hf_ccz1, mul_one]
    let g : MCNOTGate 4 := ⟨3, ![none, some true, some true, none], by decide⟩
    have hg_act : ∀ x : Fin 4 → Bool, g.active x = (x 1 && x 2) := fun x => by
      apply Bool.eq_iff_iff.mpr
      rw [MCNOTGate.active_eq_true_iff, Bool.and_eq_true]
      constructor
      · intro h; exact ⟨h 1 true rfl, h 2 true rfl⟩
      · rintro ⟨h1, h2⟩ i b hi
        fin_cases i
        · cases hi
        · cases hi; exact h1
        · cases hi; exact h2
        · cases hi
    have hgPerm : g.toPerm = ccx234Perm := by
      apply Equiv.ext; intro x
      rw [MCNOTGate.toPerm_apply, ccx234Perm_apply, hg_act x]
      change Function.update x 3 (if (x 1 && x 2) = true then !x 3 else x 3) = _
      cases (x 1 && x 2) <;> simp
    have hdiagH : IsDiagonal (singleH (3 : Fin 4) * permUnitaryHom 4 ccx234Perm *
        singleH (3 : Fin 4)) := by
      have h1 : permUnitaryHom 4 ccx234Perm = g.toUnitary := by
        rw [MCNOTGate.toUnitary_eq, hgPerm]
      rw [h1, show (3 : Fin 4) = g.target from rfl, singleH_conj_mcnot_eq_diag g]
      exact diagUnitary_isDiagonal _ _
    rw [isSemiClifford_iff]
    refine ⟨singleH 3, singleH_mem_cliffordGroup 3,
      singleH 3 * diagRootUnitary f_cliff,
      (cliffordGroup 4).mul_mem (singleH_mem_cliffordGroup 3) hD_cliff,
      (singleH 3 * permUnitaryHom 4 ccx234Perm * singleH 3) * diagRootUnitary f_off,
      (mem_diagSubgroup_iff _).mpr (hdiagH.mul (diagRootUnitary_isDiagonal _)), ?_⟩
    calc permUnitaryHom 4 ccx234Perm * diagRootUnitary f_off * diagRootUnitary f_cliff
        = (singleH 3 * singleH 3) * permUnitaryHom 4 ccx234Perm * (singleH 3 * singleH 3) *
            diagRootUnitary f_off * diagRootUnitary f_cliff := by simp
      _ = singleH 3 * (singleH 3 * permUnitaryHom 4 ccx234Perm * singleH 3) *
            (singleH 3 * diagRootUnitary f_off) * diagRootUnitary f_cliff := by group
      _ = singleH 3 * (singleH 3 * permUnitaryHom 4 ccx234Perm * singleH 3) *
            (diagRootUnitary f_off * singleH 3) * diagRootUnitary f_cliff := by rw [hD_off_comm]
      _ = _ := by group
  · have hf_ccz_entry : ∀ x, diagEntry (diagRootUnitary f_ccz) x =
        if (x 1 && x 2) && x 3 then (-1 : ℂ) else 1 := by
      intro x
      rw [diagEntry_diagRootUnitary]
      have hval : f_ccz x = if (x 1 && x 2) && x 3 then 4 else 0 := by
        simp only [f_ccz, mobiusEval_eq, Finset.sum_ite_eq', Finset.mem_powerset]
        have hiff : ({1, 2, 3} : Finset (Fin 4)) ⊆ bitSupp x ↔ ((x 1 && x 2) && x 3) = true := by
          rw [← suppOf_eq]; revert x; decide
        by_cases h : ((x 1 && x 2) && x 3) = true
        · simp [h, hiff.mpr h, hccz4]
        · have h' : ¬ ({1, 2, 3} : Finset (Fin 4)) ⊆ bitSupp x := fun hs => h (hiff.mp hs)
          simp [h, h']
      rw [hval]
      split_ifs
      · have h4 : zmodRoot 3 (4 : ZMod (2 ^ 3)) = -1 := by
          have hcast : (4 : ZMod (2 ^ 3)) = ((4 : ℕ) : ZMod (2 ^ 3)) := rfl
          rw [hcast, zmodRoot_natCast, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, zeta2Pow_succ_sq,
            zeta2Pow_succ_sq, zeta2Pow_one]
        exact h4
      · exact zmodRoot_zero 3
    have hdiagHS : IsDiagonal ((singleH (3 : Fin 4) * (singleS 3)⁻¹) *
        (permUnitaryHom 4 ccx234Perm * diagRootUnitary f_ccz) * (singleS 3 * singleH 3)) :=
      singleH_singleS_conj_toffoli_mul_ccz_isDiagonal 3 (fun x => x 1 && x 2)
        (fun x b => by simp) ccx234Perm ccx234Perm_apply (diagRootUnitary f_ccz)
        (diagRootUnitary_isDiagonal _) hf_ccz_entry
    rw [isSemiClifford_iff]
    refine ⟨singleS 3 * singleH 3,
      (cliffordGroup 4).mul_mem (singleS_mem_cliffordGroup 3) (singleH_mem_cliffordGroup 3),
      (singleH 3 * (singleS 3)⁻¹) * diagRootUnitary f_cliff,
      (cliffordGroup 4).mul_mem ((cliffordGroup 4).mul_mem (singleH_mem_cliffordGroup 3)
        ((cliffordGroup 4).inv_mem (singleS_mem_cliffordGroup 3))) hD_cliff,
      ((singleH 3 * (singleS 3)⁻¹) * (permUnitaryHom 4 ccx234Perm * diagRootUnitary f_ccz) *
        (singleS 3 * singleH 3)) * diagRootUnitary f_off,
      (mem_diagSubgroup_iff _).mpr (hdiagHS.mul (diagRootUnitary_isDiagonal _)), ?_⟩
    have hinv_SH : (singleS (3 : Fin 4) * singleH 3) * (singleH 3 * (singleS 3)⁻¹) = 1 := by
      calc singleS 3 * singleH 3 * (singleH 3 * (singleS 3)⁻¹)
          = singleS 3 * (singleH 3 * singleH 3) * (singleS 3)⁻¹ := by group
        _ = singleS 3 * (singleS 3)⁻¹ := by rw [singleH_mul_self, mul_one]
        _ = 1 := mul_inv_cancel _
    have hcomm_SH_inv : (singleH (3 : Fin 4) * (singleS 3)⁻¹) * diagRootUnitary f_off =
        diagRootUnitary f_off * (singleH (3 : Fin 4) * (singleS 3)⁻¹) := by
      have hSi_comm : (singleS (3 : Fin 4))⁻¹ * diagRootUnitary f_off =
          diagRootUnitary f_off * (singleS (3 : Fin 4))⁻¹ :=
        (singleS_isDiagonal 3).inv.mul_comm (diagRootUnitary_isDiagonal _)
      calc singleH 3 * (singleS 3)⁻¹ * diagRootUnitary f_off
          = singleH 3 * ((singleS 3)⁻¹ * diagRootUnitary f_off) := by group
        _ = singleH 3 * (diagRootUnitary f_off * (singleS 3)⁻¹) := by rw [hSi_comm]
        _ = (singleH 3 * diagRootUnitary f_off) * (singleS 3)⁻¹ := by group
        _ = (diagRootUnitary f_off * singleH 3) * (singleS 3)⁻¹ := by rw [hD_off_comm]
        _ = _ := by group
    calc permUnitaryHom 4 ccx234Perm * diagRootUnitary f_ccz * diagRootUnitary f_off *
          diagRootUnitary f_cliff
        = ((singleS 3 * singleH 3) * (singleH 3 * (singleS 3)⁻¹)) *
            (permUnitaryHom 4 ccx234Perm * diagRootUnitary f_ccz) *
            ((singleS 3 * singleH 3) * (singleH 3 * (singleS 3)⁻¹)) *
            diagRootUnitary f_off * diagRootUnitary f_cliff := by rw [hinv_SH, one_mul, mul_one]
      _ = (singleS 3 * singleH 3) *
            ((singleH 3 * (singleS 3)⁻¹) * (permUnitaryHom 4 ccx234Perm * diagRootUnitary f_ccz) *
              (singleS 3 * singleH 3)) *
            ((singleH 3 * (singleS 3)⁻¹) * diagRootUnitary f_off) *
            diagRootUnitary f_cliff := by group
      _ = (singleS 3 * singleH 3) *
            ((singleH 3 * (singleS 3)⁻¹) * (permUnitaryHom 4 ccx234Perm * diagRootUnitary f_ccz) *
              (singleS 3 * singleH 3)) *
            (diagRootUnitary f_off * (singleH 3 * (singleS 3)⁻¹)) *
            diagRootUnitary f_cliff := by rw [hcomm_SH_inv]
      _ = _ := by group

/-! ### Main Semi-Clifford Theorems for $n = 1, 2, 3, 4$ (`main.tex:172, 349`, Table 1) -/

/-- Multiplying a semi-Clifford unitary by a global phase preserves `IsSemiClifford`. -/
private theorem isSemiClifford_of_phase_mul {n : ℕ} {U : QubitUnitary n} (c : ℂ)
    (hc : star c * c = 1) (hSC : IsSemiClifford (phaseUnitary n c hc * U)) :
    IsSemiClifford U := by
  rcases (isSemiClifford_iff _).mp hSC with ⟨C₁, hC₁, C₂, hC₂, D, hD, hEq⟩
  rw [isSemiClifford_iff]
  refine ⟨C₁, hC₁, C₂, hC₂, (phaseUnitary n c hc)⁻¹ * D,
    (mem_diagSubgroup_iff _).mpr
      ((phaseUnitary_isDiagonal c hc).inv.mul ((mem_diagSubgroup_iff D).mp hD)), ?_⟩
  have hcomm : C₁ * (phaseUnitary n c hc)⁻¹ = (phaseUnitary n c hc)⁻¹ * C₁ := by
    calc C₁ * (phaseUnitary n c hc)⁻¹
        = ((phaseUnitary n c hc)⁻¹ * phaseUnitary n c hc) * C₁ * (phaseUnitary n c hc)⁻¹ := by
            rw [inv_mul_cancel, one_mul]
      _ = (phaseUnitary n c hc)⁻¹ * (phaseUnitary n c hc * C₁) * (phaseUnitary n c hc)⁻¹ := by
            group
      _ = (phaseUnitary n c hc)⁻¹ * (C₁ * phaseUnitary n c hc) * (phaseUnitary n c hc)⁻¹ := by
            rw [phaseUnitary_mul_comm]
      _ = _ := by group
  calc U = (phaseUnitary n c hc)⁻¹ * (phaseUnitary n c hc * U) := by group
    _ = (phaseUnitary n c hc)⁻¹ * (C₁ * D * C₂) := by rw [hEq]
    _ = ((phaseUnitary n c hc)⁻¹ * C₁) * D * C₂ := by group
    _ = (C₁ * (phaseUnitary n c hc)⁻¹) * D * C₂ := by rw [hcomm]
    _ = _ := by group

/-- Every 1-qubit gate in $\mathcal{CH}_3^1$ is semi-Clifford. -/
theorem ch3_one_qubit_isSemiClifford {U : QubitUnitary 1} (hU : U ∈ cliffordHierarchy 1 3) :
    IsSemiClifford U := by
  rcases (isGeneralizedSemiClifford_iff U).mp (ch3_isGeneralizedSemiClifford hU) with
    ⟨C₁, hC₁, C₂, hC₂, σ, D, hD, hEq⟩
  have hσC : permUnitaryHom 1 σ ∈ cliffordGroup 1 :=
    (mem_cliffordGroup_perm_iff_isAffineMap σ).mpr (perm_one_qubit_affine σ)
  rw [isSemiClifford_iff]
  exact ⟨C₁ * permUnitaryHom 1 σ, (cliffordGroup 1).mul_mem hC₁ hσC, C₂, hC₂, D, hD, hEq⟩

/-- Every 2-qubit gate in $\mathcal{CH}_3^2$ is semi-Clifford. -/
theorem ch3_two_qubit_isSemiClifford {U : QubitUnitary 2} (hU : U ∈ cliffordHierarchy 2 3) :
    IsSemiClifford U := by
  rcases (isGeneralizedSemiClifford_iff U).mp (ch3_isGeneralizedSemiClifford hU) with
    ⟨C₁, hC₁, C₂, hC₂, σ, D, hD, hEq⟩
  have hσC : permUnitaryHom 2 σ ∈ cliffordGroup 2 :=
    (mem_cliffordGroup_perm_iff_isAffineMap σ).mpr (perm_two_qubit_affine σ)
  rw [isSemiClifford_iff]
  exact ⟨C₁ * permUnitaryHom 2 σ, (cliffordGroup 2).mul_mem hC₁ hσC, C₂, hC₂, D, hD, hEq⟩

/-- **Zeng–Chen–Chuang (2008) Theorem (cited at `main.tex:172` and Table 1)**:
Every 3-qubit gate in $\mathcal{CH}_3^3$ is semi-Clifford. -/
theorem ch3_three_qubit_isSemiClifford {U : QubitUnitary 3} (hU : U ∈ cliffordHierarchy 3 3) :
    IsSemiClifford U := by
  rcases (isGeneralizedSemiClifford_iff U).mp (ch3_isGeneralizedSemiClifford hU) with
    ⟨C₁, hC₁, C₂, hC₂, σ, D, hD, hEq⟩
  have hσD_ch3 : permUnitaryHom 3 σ * D ∈ cliffordHierarchy 3 3 := by
    have hrew : permUnitaryHom 3 σ * D = C₁⁻¹ * U * C₂⁻¹ := by rw [hEq]; group
    rw [hrew]
    exact (mul_clifford_mem_cliffordHierarchy_iff (by omega) ((cliffordGroup 3).inv_mem hC₁)
      ((cliffordGroup 3).inv_mem hC₂) U).mpr hU
  have hσ_ch3 := (monomial_mem_cliffordHierarchy_three σ ((mem_diagSubgroup_iff D).mp hD) hσD_ch3).1
  rcases perm_ch3_three_qubit_affineEquiv σ hσ_ch3 with hAE1 | hAEccx
  · rcases (affineEquiv_iff σ 1).mp hAE1 with ⟨L, hL, R, hR, rfl⟩
    have hσC : permUnitaryHom 3 (L * 1 * R) ∈ cliffordGroup 3 :=
      (mem_cliffordGroup_perm_iff_isAffineMap _).mpr
        ((affinePermSubgroup 3).mul_mem ((affinePermSubgroup 3).mul_mem hL
          (affinePermSubgroup 3).one_mem) hR)
    rw [isSemiClifford_iff]
    exact ⟨C₁ * permUnitaryHom 3 (L * 1 * R), (cliffordGroup 3).mul_mem hC₁ hσC, C₂, hC₂, D, hD,
      hEq⟩
  · rcases (affineEquiv_iff σ ccx012Perm).mp hAEccx with ⟨L, hL, R, hR, rfl⟩
    let D' : QubitUnitary 3 := permUnitaryHom 3 R * D * (permUnitaryHom 3 R)⁻¹
    have hD' : IsDiagonal D' := ((mem_diagSubgroup_iff D).mp hD).conj_perm R
    have hLC : permUnitaryHom 3 L ∈ cliffordGroup 3 :=
      (mem_cliffordGroup_perm_iff_isAffineMap L).mpr hL
    have hRC : permUnitaryHom 3 R ∈ cliffordGroup 3 :=
      (mem_cliffordGroup_perm_iff_isAffineMap R).mpr hR
    have hCE : CliffordEquiv U (permUnitaryHom 3 ccx012Perm * D') := by
      rw [cliffordEquiv_iff]
      refine ⟨C₁ * permUnitaryHom 3 L, (cliffordGroup 3).mul_mem hC₁ hLC,
        permUnitaryHom 3 R * C₂, (cliffordGroup 3).mul_mem hRC hC₂, ?_⟩
      rw [hEq, map_mul, map_mul]; dsimp only [D']; group
    have hccxD'_ch3 : permUnitaryHom 3 ccx012Perm * D' ∈ cliffordHierarchy 3 3 :=
      (cliffordEquiv_mem_cliffordHierarchy_and_isSemiClifford (by omega) hCE).1.mp hU
    rcases (monomial_mem_cliffordHierarchy_three ccx012Perm hD' hccxD'_ch3).2 with
      ⟨c, hc, f, hf0, heven, hD'eq⟩
    have hphase_ch3 : permUnitaryHom 3 ccx012Perm * diagRootUnitary f ∈ cliffordHierarchy 3 3 := by
      have hcomm : permUnitaryHom 3 ccx012Perm * (phaseUnitary 3 c hc * D') =
          phaseUnitary 3 c hc * (permUnitaryHom 3 ccx012Perm * D') := by
        calc permUnitaryHom 3 ccx012Perm * (phaseUnitary 3 c hc * D')
            = (permUnitaryHom 3 ccx012Perm * phaseUnitary 3 c hc) * D' := by group
          _ = (phaseUnitary 3 c hc * permUnitaryHom 3 ccx012Perm) * D' := by
                rw [phaseUnitary_mul_comm]
          _ = _ := by group
      rw [← hD'eq, hcomm]
      exact (phaseUnitary_mul_mem_cliffordHierarchy_iff (by omega) c hc _).mpr hccxD'_ch3
    have hSC_f := ccx012_mul_diag_isSemiClifford hf0 heven hphase_ch3
    have hSC_D' : IsSemiClifford (permUnitaryHom 3 ccx012Perm * D') := by
      apply isSemiClifford_of_phase_mul c hc
      have hcomm : phaseUnitary 3 c hc * (permUnitaryHom 3 ccx012Perm * D') =
          permUnitaryHom 3 ccx012Perm * diagRootUnitary f := by
        rw [← hD'eq]
        calc phaseUnitary 3 c hc * (permUnitaryHom 3 ccx012Perm * D')
            = (phaseUnitary 3 c hc * permUnitaryHom 3 ccx012Perm) * D' := by group
          _ = (permUnitaryHom 3 ccx012Perm * phaseUnitary 3 c hc) * D' := by
                rw [phaseUnitary_mul_comm]
          _ = _ := by group
      rw [hcomm]; exact hSC_f
    exact hCE.isSemiClifford_iff.mpr hSC_D'

/-- **Main Theorem of `arXiv:2507.14370` (`main.tex:349`, Table 1)**:
Every 4-qubit gate in the third level of the Clifford hierarchy $\mathcal{CH}_3^{n=4}$ is
semi-Clifford: $\mathcal{CH}_3^{n=4} \subseteq \mathcal{SC}^{n=4}$. -/
theorem ch3_four_qubit_isSemiClifford {U : QubitUnitary 4} (hU : U ∈ cliffordHierarchy 4 3) :
    IsSemiClifford U := by
  rcases (isGeneralizedSemiClifford_iff U).mp (ch3_isGeneralizedSemiClifford hU) with
    ⟨C₁, hC₁, C₂, hC₂, σ, D, hD, hEq⟩
  have hσD_ch3 : permUnitaryHom 4 σ * D ∈ cliffordHierarchy 4 3 := by
    have hrew : permUnitaryHom 4 σ * D = C₁⁻¹ * U * C₂⁻¹ := by rw [hEq]; group
    rw [hrew]
    exact (mul_clifford_mem_cliffordHierarchy_iff (by omega) ((cliffordGroup 4).inv_mem hC₁)
      ((cliffordGroup 4).inv_mem hC₂) U).mpr hU
  have hσ_ch3 := (monomial_mem_cliffordHierarchy_three σ ((mem_diagSubgroup_iff D).mp hD) hσD_ch3).1
  rcases perm_ch3_four_qubit_affineEquiv σ hσ_ch3 with hAE1 | hAEccx
  · rcases (affineEquiv_iff σ 1).mp hAE1 with ⟨L, hL, R, hR, rfl⟩
    have hσC : permUnitaryHom 4 (L * 1 * R) ∈ cliffordGroup 4 :=
      (mem_cliffordGroup_perm_iff_isAffineMap _).mpr
        ((affinePermSubgroup 4).mul_mem ((affinePermSubgroup 4).mul_mem hL
          (affinePermSubgroup 4).one_mem) hR)
    rw [isSemiClifford_iff]
    exact ⟨C₁ * permUnitaryHom 4 (L * 1 * R), (cliffordGroup 4).mul_mem hC₁ hσC, C₂, hC₂, D, hD,
      hEq⟩
  · rcases (affineEquiv_iff σ ccx234Perm).mp hAEccx with ⟨L, hL, R, hR, rfl⟩
    let D' : QubitUnitary 4 := permUnitaryHom 4 R * D * (permUnitaryHom 4 R)⁻¹
    have hD' : IsDiagonal D' := ((mem_diagSubgroup_iff D).mp hD).conj_perm R
    have hLC : permUnitaryHom 4 L ∈ cliffordGroup 4 :=
      (mem_cliffordGroup_perm_iff_isAffineMap L).mpr hL
    have hRC : permUnitaryHom 4 R ∈ cliffordGroup 4 :=
      (mem_cliffordGroup_perm_iff_isAffineMap R).mpr hR
    have hCE : CliffordEquiv U (permUnitaryHom 4 ccx234Perm * D') := by
      rw [cliffordEquiv_iff]
      refine ⟨C₁ * permUnitaryHom 4 L, (cliffordGroup 4).mul_mem hC₁ hLC,
        permUnitaryHom 4 R * C₂, (cliffordGroup 4).mul_mem hRC hC₂, ?_⟩
      rw [hEq, map_mul, map_mul]; dsimp only [D']; group
    have hccxD'_ch3 : permUnitaryHom 4 ccx234Perm * D' ∈ cliffordHierarchy 4 3 :=
      (cliffordEquiv_mem_cliffordHierarchy_and_isSemiClifford (by omega) hCE).1.mp hU
    rcases (monomial_mem_cliffordHierarchy_three ccx234Perm hD' hccxD'_ch3).2 with
      ⟨c, hc, f, hf0, heven, hD'eq⟩
    have hphase_ch3 : permUnitaryHom 4 ccx234Perm * diagRootUnitary f ∈ cliffordHierarchy 4 3 := by
      have hcomm : permUnitaryHom 4 ccx234Perm * (phaseUnitary 4 c hc * D') =
          phaseUnitary 4 c hc * (permUnitaryHom 4 ccx234Perm * D') := by
        calc permUnitaryHom 4 ccx234Perm * (phaseUnitary 4 c hc * D')
            = (permUnitaryHom 4 ccx234Perm * phaseUnitary 4 c hc) * D' := by group
          _ = (phaseUnitary 4 c hc * permUnitaryHom 4 ccx234Perm) * D' := by
                rw [phaseUnitary_mul_comm]
          _ = _ := by group
      rw [← hD'eq, hcomm]
      exact (phaseUnitary_mul_mem_cliffordHierarchy_iff (by omega) c hc _).mpr hccxD'_ch3
    have hSC_f := ccx234_mul_diag_isSemiClifford hf0 heven hphase_ch3
    have hSC_D' : IsSemiClifford (permUnitaryHom 4 ccx234Perm * D') := by
      apply isSemiClifford_of_phase_mul c hc
      have hcomm : phaseUnitary 4 c hc * (permUnitaryHom 4 ccx234Perm * D') =
          permUnitaryHom 4 ccx234Perm * diagRootUnitary f := by
        rw [← hD'eq]
        calc phaseUnitary 4 c hc * (permUnitaryHom 4 ccx234Perm * D')
            = (phaseUnitary 4 c hc * permUnitaryHom 4 ccx234Perm) * D' := by group
          _ = (permUnitaryHom 4 ccx234Perm * phaseUnitary 4 c hc) * D' := by
                rw [phaseUnitary_mul_comm]
          _ = _ := by group
      rw [hcomm]; exact hSC_f
    exact hCE.isSemiClifford_iff.mpr hSC_D'

end Papers.arxiv_2507_14370
