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

public import Papers.arxiv_2507_14370.CycleEquivalence
public import Papers.arxiv_2507_14370.SemiClifford
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3 Explicit 3- and 4-Qubit Gates & Non-Vacuity Witnesses

This module formalizes the explicit 3-qubit and 4-qubit permutation classes of Section 3
(`main.tex:125–165`), proving their exact Clifford-hierarchy levels and pairwise
non-affine-equivalence, together with the explicit non-Clifford witness (`CCX * CCZ = CCiY`,
`main.tex:313`) confirming non-vacuity of the main semi-Clifford theorem
`ch3_four_qubit_isSemiClifford`.
-/

public section

namespace Papers.arxiv_2507_14370

open Matrix Cslib.BitString

private def suppOf3 {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = true)

private def indOf3 {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

private def mc83 {n : ℕ} (f : (Fin n → Bool) → ZMod (2 ^ 3)) (S : Finset (Fin n)) :
    ZMod (2 ^ 3) :=
  ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • f (indOf3 T)

private theorem suppOf3_eq {n : ℕ} (x : Fin n → Bool) : suppOf3 x = bitSupp x := by
  ext i; simp [suppOf3]

private theorem indOf3_eq {n : ℕ} (S : Finset (Fin n)) : indOf3 S = bitInd S := by
  ext i; simp [indOf3]

private theorem mc83_eq {n : ℕ} (f : (Fin n → Bool) → ZMod (2 ^ 3)) (S : Finset (Fin n)) :
    mc83 f S = mobiusCoeff f S := by
  rw [mobiusCoeff_eq, mc83]
  apply Finset.sum_congr rfl; intro T _
  rw [indOf3_eq]

private def ccx234Fn3 (x : Fin 4 → Bool) : Fin 4 → Bool :=
  Function.update x 3 (x 3 ^^ (x 1 && x 2))

private theorem zmod8_two_dvd_iff3 (c : ZMod (2 ^ 3)) :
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

private theorem zmod8_four_dvd_iff3 (c : ZMod (2 ^ 3)) :
    (4 : ZMod (2 ^ 3)) ∣ c ↔ 2 * c = 0 := by
  constructor
  · rintro ⟨q, rfl⟩; revert q; decide
  · intro h
    have hcases : c = 0 ∨ c = 4 := by revert c h; decide
    rcases hcases with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

private theorem diagRootUnitary_mem_cliffordGroup_of_coeffs3 {n : ℕ}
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
    · apply doubleLift_injective 2; rw [map_zero, hlift 0, hf0]
    · rw [mobiusCoeff_mobiusEval]
      by_cases hc1 : S.card = 1
      · rw [hc1]; simp
      · by_cases hc2 : S.card = 2
        · rw [hc2]
          have h4 := h2 S hc2; rw [← hd S] at h4
          have h4' : ((2 : ZMod (2 ^ 3)) ^ (1 + 1)) ∣ doubleLift 2 (d S) := by
            rwa [show ((2 : ZMod (2 ^ 3)) ^ (1 + 1)) = 4 by decide]
          exact (two_pow_succ_dvd_doubleLift_iff 2 1 (d S)).mp h4'
        · have hpos : 0 < S.card := Finset.card_pos.mpr hSne
          have hd0 : d S = 0 := by
            apply doubleLift_injective 2; rw [map_zero, hd S, h3 S (by omega)]
          rw [hd0]; exact dvd_zero _
  have heq : diagRootUnitary f = diagRootUnitary h := by
    apply IsDiagonal.ext (diagRootUnitary_isDiagonal _) (diagRootUnitary_isDiagonal _)
    intro x
    rw [diagEntry_diagRootUnitary, diagEntry_diagRootUnitary, ← hlift x, zmodRoot_doubleLift]
  rw [heq]
  have hmem := (mem_diagHierarchySet_iff_isDiagHierarchyCoeff (by omega : 1 ≤ 2)
    (diagRootUnitary h)).mpr ⟨h, hdhc, rfl⟩
  exact (mem_cliffordGroup_iff _).mpr ((mem_diagHierarchySet_iff _).mp hmem).2.2

/-! ### Section 3 Explicit Gates on 3 and 4 Qubits (`main.tex:125–165`) -/

/-- 4-qubit triply-controlled-`X` gate `CCCX(0,1,2;3)` (2nd circuit at `main.tex:131–138`). -/
def cccx0123Perm : Equiv.Perm (Fin 4 → Bool) where
  toFun x := Function.update x 3 (x 3 ^^ (x 0 && x 1 && x 2))
  invFun x := Function.update x 3 (x 3 ^^ (x 0 && x 1 && x 2))
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp

/-- 4-qubit Toffoli gate `CCX(0,1;2)` acting on the first three wires. -/
def ccx012_4Perm : Equiv.Perm (Fin 4 → Bool) where
  toFun x := Function.update x 2 (x 2 ^^ (x 0 && x 1))
  invFun x := Function.update x 2 (x 2 ^^ (x 0 && x 1))
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp

/-- 4th circuit of `main.tex:148–154`: `CCCX(0,1,2;3)` followed by `CCX(0,1;2)`
(matrix `CCX(0,1;2) * CCCX(0,1,2;3)`). -/
def section3Gate4Perm : Equiv.Perm (Fin 4 → Bool) :=
  ccx012_4Perm * cccx0123Perm

/-- 5th circuit of `main.tex:155–162`: `CCX(0,1;2)` followed by `CCX(1,2;3)`
(matrix `CCX(1,2;3) * CCX(0,1;2)`). -/
def section3Gate5Perm : Equiv.Perm (Fin 4 → Bool) :=
  ccx234Perm * ccx012_4Perm

theorem cccx0123Perm_apply (x : Fin 4 → Bool) :
    cccx0123Perm x = Function.update x 3 (x 3 ^^ (x 0 && x 1 && x 2)) := by rfl

theorem ccx012_4Perm_apply (x : Fin 4 → Bool) :
    ccx012_4Perm x = Function.update x 2 (x 2 ^^ (x 0 && x 1)) := by rfl

private def gate5Fn (x : Fin 4 → Bool) : Fin 4 → Bool :=
  ccx234Fn3 (Function.update x 2 (x 2 ^^ (x 0 && x 1)))

private def gate5InvFn (x : Fin 4 → Bool) : Fin 4 → Bool :=
  let y := ccx234Fn3 x
  Function.update y 2 (y 2 ^^ (y 0 && y 1))

private theorem section3Gate5Perm_apply (x : Fin 4 → Bool) :
    section3Gate5Perm x = gate5Fn x := by
  simp only [section3Gate5Perm, Equiv.Perm.mul_apply, ccx234Perm_apply, ccx012_4Perm_apply,
    gate5Fn, ccx234Fn3]

private theorem section3Gate5Perm_inv_apply (x : Fin 4 → Bool) :
    section3Gate5Perm⁻¹ x = gate5InvFn x := by
  rw [section3Gate5Perm, _root_.mul_inv_rev, Equiv.Perm.mul_apply, ccx234Perm_inv,
    ccx234Perm_apply]
  rfl

/-- Boolean algebraic degree `≤ 2` predicate on permutations (vanishing 3rd discrete derivative).
Invariant under left and right affine composition (`AffineEquiv`). -/
def HasAlgDegLeTwo {n : ℕ} (P : Equiv.Perm (Fin n → Bool)) : Prop :=
  ∀ x a b c : Fin n → Bool,
    P (x + a + b + c) + P (x + a + b) + P (x + a + c) + P (x + b + c) +
      P (x + a) + P (x + b) + P (x + c) + P x = 0

/-- `HasAlgDegLeTwo` is invariant under affine equivalence. -/
theorem AffineEquiv.hasAlgDegLeTwo_iff {n : ℕ} {P₁ P₂ : Equiv.Perm (Fin n → Bool)}
    (hAE : AffineEquiv P₁ P₂) :
    HasAlgDegLeTwo P₁ ↔ HasAlgDegLeTwo P₂ := by
  have hdir : ∀ {Q₁ Q₂ : Equiv.Perm (Fin n → Bool)},
      AffineEquiv Q₁ Q₂ → HasAlgDegLeTwo Q₂ → HasAlgDegLeTwo Q₁ := by
    intro Q₁ Q₂ h hdeg x a b c
    rcases (affineEquiv_iff Q₁ Q₂).mp h with ⟨L, hL, R, hR, rfl⟩
    have hL_aff := (isAffineMap_iff L).mp ((mem_affinePermSubgroup_iff L).mp hL)
    have hR_aff := (isAffineMap_iff R).mp ((mem_affinePermSubgroup_iff R).mp hR)
    let RL : (Fin n → Bool) → (Fin n → Bool) := fun u => R u + R 0
    have hRL_add : ∀ u v, R (u + v) = R u + RL v := fun u v => by
      dsimp only [RL]; rw [hR_aff u v]; abel
    have hL_sum8 : ∀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ : Fin n → Bool,
        L u₁ + L u₂ + L u₃ + L u₄ + L u₅ + L u₆ + L u₇ + L u₈ =
          L (u₁ + u₂ + u₃ + u₄ + u₅ + u₆ + u₇ + u₈) + L 0 := by
      intro u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈
      have h2 : ∀ p q, L p + L q = L (p + q) + L 0 := fun p q => by
        rw [hL_aff p q]
        calc L p + L q = L p + L q + (L 0 + L 0) := by rw [Cslib.BitString.add_self, add_zero]
          _ = _ := by abel
      have hself : ∀ v : Fin n → Bool, v + v = 0 := Cslib.BitString.add_self
      calc L u₁ + L u₂ + L u₃ + L u₄ + L u₅ + L u₆ + L u₇ + L u₈
          = (L u₁ + L u₂) + (L u₃ + L u₄) + (L u₅ + L u₆) + (L u₇ + L u₈) := by abel
        _ = (L (u₁ + u₂) + L 0) + (L (u₃ + u₄) + L 0) +
              (L (u₅ + u₆) + L 0) + (L (u₇ + u₈) + L 0) := by
              rw [h2 u₁ u₂, h2 u₃ u₄, h2 u₅ u₆, h2 u₇ u₈]
        _ = (L (u₁ + u₂) + L (u₃ + u₄)) + (L (u₅ + u₆) + L (u₇ + u₈)) +
              ((L 0 + L 0) + (L 0 + L 0)) := by abel
        _ = (L (u₁ + u₂ + (u₃ + u₄)) + L 0) + (L (u₅ + u₆ + (u₇ + u₈)) + L 0) := by
              rw [hself (L 0), add_zero, add_zero,
                h2 (u₁ + u₂) (u₃ + u₄), h2 (u₅ + u₆) (u₇ + u₈)]
        _ = (L (u₁ + u₂ + (u₃ + u₄)) + L (u₅ + u₆ + (u₇ + u₈))) + (L 0 + L 0) := by abel
        _ = L (u₁ + u₂ + (u₃ + u₄) + (u₅ + u₆ + (u₇ + u₈))) + L 0 := by
              rw [hself (L 0), add_zero, h2]
        _ = _ := by congr 2; abel
    change L (Q₂ (R (x + a + b + c))) + L (Q₂ (R (x + a + b))) + L (Q₂ (R (x + a + c))) +
      L (Q₂ (R (x + b + c))) + L (Q₂ (R (x + a))) + L (Q₂ (R (x + b))) +
      L (Q₂ (R (x + c))) + L (Q₂ (R x)) = 0
    rw [hL_sum8, hRL_add (x + a + b) c, hRL_add (x + a) b, hRL_add (x + a) c, hRL_add (x + b) c,
      hRL_add x a, hRL_add x b, hRL_add x c, hdeg (R x) (RL a) (RL b) (RL c),
      Cslib.BitString.add_self]
  exact ⟨hdir ((affineEquiv_equivalence n).symm hAE), hdir hAE⟩

/-- Helper: `permUnitaryHom 4 σ * D ∈ cliffordHierarchy 4 4` when `σ ∈ CH_3`, `σ⁻¹ = σ`,
`D = diagRootUnitary f` (`f : (Fin 4 → Bool) → ZMod 8`), and every `a`-difference
`g a x = f (σ x + a) - f (σ x) - f a` satisfies `IsDiagHierarchyCoeff 3 (g a)`. -/
private theorem perm_mul_diag_mem_ch4_of_diff_dhc3 {σ : Equiv.Perm (Fin 4 → Bool)}
    (hσ_inv : σ⁻¹ = σ)
    (hσ_ch3 : permUnitaryHom 4 σ ∈ cliffordHierarchy 4 3)
    {f : (Fin 4 → Bool) → ZMod (2 ^ 3)}
    (hdiff : ∀ a : Fin 4 → Bool,
      IsDiagHierarchyCoeff 3 (fun x => f (σ x + a) - f (σ x) - f a)) :
    permUnitaryHom 4 σ * diagRootUnitary f ∈ cliffordHierarchy 4 4 := by
  rw [mem_cliffordHierarchy_succ_iff_pauliString (by omega)]
  intro a b
  have hD := diagRootUnitary_isDiagonal f
  have hσX : permUnitaryHom 4 σ * pauliXUnitary a * (permUnitaryHom 4 σ)⁻¹ ∈ cliffordGroup 4 :=
    (mem_cliffordGroup_iff _).mpr ((mem_cliffordHierarchy_succ_iff (by omega) _).mp hσ_ch3
      (pauliXUnitary a) (pauliXUnitary_mem_pauliGroup a))
  have hσZ : permUnitaryHom 4 σ * pauliZUnitary b * (permUnitaryHom 4 σ)⁻¹ ∈ cliffordGroup 4 :=
    (mem_cliffordGroup_iff _).mpr ((mem_cliffordHierarchy_succ_iff (by omega) _).mp hσ_ch3
      (pauliZUnitary b) (pauliZUnitary_mem_pauliGroup b))
  let E : QubitUnitary 4 :=
    permUnitaryHom 4 σ * pauliXUnitary a * diagRootUnitary f * pauliXUnitary a *
      (diagRootUnitary f)⁻¹ * (permUnitaryHom 4 σ)⁻¹
  have hfac : (permUnitaryHom 4 σ * diagRootUnitary f) * pauliStringUnitary a b *
      (permUnitaryHom 4 σ * diagRootUnitary f)⁻¹ =
      (permUnitaryHom 4 σ * pauliXUnitary a * (permUnitaryHom 4 σ)⁻¹) * E *
      (permUnitaryHom 4 σ * pauliZUnitary b * (permUnitaryHom 4 σ)⁻¹) := by
    have hX2 : pauliXUnitary a * pauliXUnitary a = 1 := pauliXUnitary_mul_self a
    rw [pauliStringUnitary_eq_mul]
    simp only [E]
    calc (permUnitaryHom 4 σ * diagRootUnitary f) * (pauliXUnitary a * pauliZUnitary b) *
          (permUnitaryHom 4 σ * diagRootUnitary f)⁻¹
        = permUnitaryHom 4 σ * (diagRootUnitary f * pauliXUnitary a *
            (pauliZUnitary b * (diagRootUnitary f)⁻¹)) * (permUnitaryHom 4 σ)⁻¹ := by group
      _ = permUnitaryHom 4 σ * (diagRootUnitary f * pauliXUnitary a *
            ((diagRootUnitary f)⁻¹ * pauliZUnitary b)) * (permUnitaryHom 4 σ)⁻¹ := by
              rw [hD.inv.mul_comm (pauliZUnitary_isDiagonal b)]
      _ = permUnitaryHom 4 σ * ((pauliXUnitary a * pauliXUnitary a) * diagRootUnitary f *
            pauliXUnitary a * (diagRootUnitary f)⁻¹ * pauliZUnitary b) *
            (permUnitaryHom 4 σ)⁻¹ := by rw [hX2, one_mul]; group
      _ = _ := by group
  rw [hfac, mul_clifford_mem_cliffordHierarchy_iff (by omega : 2 ≤ 3) hσX hσZ]
  have hE_eq : E = permUnitaryHom 4 σ *
      (pauliXUnitary a * diagRootUnitary f * (pauliXUnitary a)⁻¹ * (diagRootUnitary f)⁻¹) *
      (permUnitaryHom 4 σ)⁻¹ := by
    simp only [E, pauliXUnitary_inv]; group
  have hE_diag : IsDiagonal E := by
    rw [hE_eq, pauliXUnitary_eq_permUnitaryHom]
    exact ((hD.conj_perm _).mul hD.inv).conj_perm σ
  let g : (Fin 4 → Bool) → ZMod (2 ^ 3) := fun x => f (σ x + a) - f (σ x) - f a
  have hph : phaseUnitary 4 (zmodRoot 3 (-f a)) (zmodRoot_unit 3 (-f a)) * E =
      diagRootUnitary g := by
    apply IsDiagonal.ext ((phaseUnitary_isDiagonal _ _).mul hE_diag) (diagRootUnitary_isDiagonal g)
    intro x
    rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul hE_diag, diagEntry_phaseUnitary,
      hE_eq, diagEntry_conj_perm, hσ_inv, pauliXUnitary_eq_permUnitaryHom,
      (hD.conj_perm _).diagEntry_mul hD.inv, diagEntry_conj_perm, hD.diagEntry_inv,
      diagEntry_diagRootUnitary, diagEntry_diagRootUnitary, diagEntry_diagRootUnitary]
    have hinv : (Equiv.addRight a)⁻¹ (σ x) = σ x + a := by
      change Equiv.addRight (-a) (σ x) = σ x + a
      have hneg : (-a : Fin 4 → Bool) = a := by
        ext i; exact (add_eq_zero_iff_eq_neg.mp (Cslib.BitString.add_self a) ▸ rfl)
      simp [Equiv.addRight, hneg]
    rw [hinv, ← zmodRoot_sub, ← zmodRoot_add]
    congr 1; dsimp only [g]; abel
  have hg_ch3 : diagRootUnitary g ∈ cliffordHierarchy 4 3 := by
    have hmem := (mem_diagHierarchySet_iff_isDiagHierarchyCoeff (by omega : 1 ≤ 3)
      (diagRootUnitary g)).mpr ⟨g, hdiff a, rfl⟩
    exact ((mem_diagHierarchySet_iff _).mp hmem).2.2
  rw [← hph] at hg_ch3
  exact (phaseUnitary_mul_mem_cliffordHierarchy_iff (by omega) _ _ _).mp hg_ch3

/-- Helper: `permUnitaryHom 4 σ ∉ cliffordHierarchy 4 3` whenever some `X^a` conjugate is not
affine. -/
private theorem perm_not_mem_ch3_of_nonAffine_conj {n : ℕ} {σ : Equiv.Perm (Fin n → Bool)}
    (a x y : Fin n → Bool)
    (hne : (σ * Equiv.addRight a * σ⁻¹) (x + y) ≠
      (σ * Equiv.addRight a * σ⁻¹) x + (σ * Equiv.addRight a * σ⁻¹) y +
        (σ * Equiv.addRight a * σ⁻¹) 0) :
    permUnitaryHom n σ ∉ cliffordHierarchy n 3 := by
  intro h3
  have hC : permUnitaryHom n σ * pauliXUnitary a * (permUnitaryHom n σ)⁻¹ ∈ cliffordGroup n :=
    (mem_cliffordGroup_iff _).mpr ((mem_cliffordHierarchy_succ_iff (by omega) _).mp h3
      (pauliXUnitary a) (pauliXUnitary_mem_pauliGroup a))
  rw [pauliXUnitary_eq_permUnitaryHom, ← map_mul, ← map_inv, ← map_mul,
    mem_cliffordGroup_perm_iff_isAffineMap] at hC
  exact hne ((isAffineMap_iff _).mp ((mem_affinePermSubgroup_iff _).mp hC) x y)

/-- **Section 3 Exact Levels of the Five Listed 4-Qubit Gates (`main.tex:129–164`)**:
1. `1 ∈ CH_1`,
2. `cccx0123Perm ∈ CH_4 \ CH_3`,
3. `ccx234Perm ∈ CH_3 \ CH_2`,
4. `section3Gate4Perm ∈ CH_4 \ CH_3`,
5. `section3Gate5Perm ∈ CH_4 \ CH_3`. -/
theorem four_qubit_five_classes_levels :
    (permUnitaryHom 4 (1 : Equiv.Perm (Fin 4 → Bool)) ∈ cliffordHierarchy 4 1) ∧
    (permUnitaryHom 4 cccx0123Perm ∈ cliffordHierarchy 4 4 ∧
      permUnitaryHom 4 cccx0123Perm ∉ cliffordHierarchy 4 3) ∧
    (permUnitaryHom 4 ccx234Perm ∈ cliffordHierarchy 4 3 ∧
      permUnitaryHom 4 ccx234Perm ∉ cliffordHierarchy 4 2) ∧
    (permUnitaryHom 4 section3Gate4Perm ∈ cliffordHierarchy 4 4 ∧
      permUnitaryHom 4 section3Gate4Perm ∉ cliffordHierarchy 4 3) ∧
    (permUnitaryHom 4 section3Gate5Perm ∈ cliffordHierarchy 4 4 ∧
      permUnitaryHom 4 section3Gate5Perm ∉ cliffordHierarchy 4 3) := by
  -- Shared facts: `ccx012_4Perm ∈ CH_3` and `H_3 * cccx0123Perm * H_3 = CCCZ`
  let g012 : MCNOTGate 4 := ⟨2, ![some true, some true, none, none], by decide⟩
  let g0123 : MCNOTGate 4 := ⟨3, ![some true, some true, some true, none], by decide⟩
  let g123 : MCNOTGate 4 := ⟨3, ![none, some true, some true, none], by decide⟩
  have hg012_act : ∀ x : Fin 4 → Bool, g012.active x = (x 0 && x 1) := fun x => by
    apply Bool.eq_iff_iff.mpr
    rw [MCNOTGate.active_eq_true_iff, Bool.and_eq_true]
    constructor
    · intro h; exact ⟨h 0 true rfl, h 1 true rfl⟩
    · rintro ⟨h0, h1⟩ i b hi
      fin_cases i
      · cases hi; exact h0
      · cases hi; exact h1
      · cases hi
      · cases hi
  have hg0123_act : ∀ x : Fin 4 → Bool, g0123.active x = (x 0 && x 1 && x 2) := fun x => by
    apply Bool.eq_iff_iff.mpr
    rw [MCNOTGate.active_eq_true_iff, Bool.and_eq_true, Bool.and_eq_true]
    constructor
    · intro h; exact ⟨⟨h 0 true rfl, h 1 true rfl⟩, h 2 true rfl⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩ i b hi
      fin_cases i
      · cases hi; exact h0
      · cases hi; exact h1
      · cases hi; exact h2
      · cases hi
  have hg123_act : ∀ x : Fin 4 → Bool, g123.active x = (x 1 && x 2) := fun x => by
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
  have hg012 : g012.toPerm = ccx012_4Perm := by
    apply Equiv.ext; intro x
    rw [MCNOTGate.toPerm_apply, ccx012_4Perm_apply, hg012_act x]
    change Function.update x 2 (if (x 0 && x 1) = true then !x 2 else x 2) = _
    cases (x 0 && x 1) <;> simp
  have hg0123 : g0123.toPerm = cccx0123Perm := by
    apply Equiv.ext; intro x
    rw [MCNOTGate.toPerm_apply, cccx0123Perm_apply, hg0123_act x]
    change Function.update x 3 (if (x 0 && x 1 && x 2) = true then !x 3 else x 3) = _
    cases (x 0 && x 1 && x 2) <;> simp
  have hg123 : g123.toPerm = ccx234Perm := by
    apply Equiv.ext; intro x
    rw [MCNOTGate.toPerm_apply, ccx234Perm_apply, hg123_act x]
    change Function.update x 3 (if (x 1 && x 2) = true then !x 3 else x 3) = _
    cases (x 1 && x 2) <;> simp
  have hccx012_ch3 : permUnitaryHom 4 ccx012_4Perm ∈ cliffordHierarchy 4 3 := by
    have hconj : singleH (2 : Fin 4) * permUnitaryHom 4 ccx012_4Perm * singleH (2 : Fin 4) =
        multiCtrlZPow ({0, 1, 2} : Finset (Fin 4)) 0 := by
      have h1 : permUnitaryHom 4 ccx012_4Perm = g012.toUnitary := by
        rw [MCNOTGate.toUnitary_eq, hg012]
      rw [h1, show (2 : Fin 4) = g012.target from rfl, singleH_conj_mcnot_eq_diag g012]
      apply IsDiagonal.ext (diagUnitary_isDiagonal _ _) (multiCtrlZPow_isDiagonal _ _)
      intro x; rw [diagEntry_diagUnitary, diagEntry_multiCtrlZPow, zeta2Pow_one, hg012_act x]
      change (if (x 0 && x 1 && x 2) = true then (-1 : ℂ) else 1) =
        if ({0, 1, 2} : Finset (Fin 4)) ⊆ bitSupp x then -1 else 1
      have hact : (x 0 && x 1 && x 2) = true ↔ ({0, 1, 2} : Finset (Fin 4)) ⊆ bitSupp x := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_bitSupp_iff,
          Bool.and_eq_true, and_assoc]
      rw [if_congr hact rfl rfl]
    have hCCZ : multiCtrlZPow ({0, 1, 2} : Finset (Fin 4)) 0 ∈ cliffordHierarchy 4 3 := by
      have hS : ({0, 1, 2} : Finset (Fin 4)).Nonempty := by decide
      have hcard : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
      have hmem := ((mem_diagHierarchySet_iff _).mp (multiCtrlZPow_mem_diagHierarchySet hS 0)).2.2
      simpa [hcard] using hmem
    have hrew : permUnitaryHom 4 ccx012_4Perm =
        singleH 2 * multiCtrlZPow ({0, 1, 2} : Finset (Fin 4)) 0 * singleH 2 := by
      rw [← hconj]
      calc permUnitaryHom 4 ccx012_4Perm
          = (singleH 2 * singleH 2) * permUnitaryHom 4 ccx012_4Perm * (singleH 2 * singleH 2) := by
              simp
        _ = _ := by group
    rw [hrew]
    exact (mul_clifford_mem_cliffordHierarchy_iff (by omega)
      (singleH_mem_cliffordGroup 2) (singleH_mem_cliffordGroup 2) _).mpr hCCZ
  have hH3_comm_012 : singleH (3 : Fin 4) * permUnitaryHom 4 ccx012_4Perm =
      permUnitaryHom 4 ccx012_4Perm * singleH (3 : Fin 4) := by
    have h1 : permUnitaryHom 4 ccx012_4Perm = g012.toUnitary := by
      rw [MCNOTGate.toUnitary_eq, hg012]
    rw [h1]
    exact singleH_mul_mcnot_comm 3 g012 (by decide) (by decide)
  have hH3_cccx : singleH (3 : Fin 4) * permUnitaryHom 4 cccx0123Perm * singleH (3 : Fin 4) =
      multiCtrlZPow ({0, 1, 2, 3} : Finset (Fin 4)) 0 := by
    have h1 : permUnitaryHom 4 cccx0123Perm = g0123.toUnitary := by
      rw [MCNOTGate.toUnitary_eq, hg0123]
    rw [h1, show (3 : Fin 4) = g0123.target from rfl, singleH_conj_mcnot_eq_diag g0123]
    apply IsDiagonal.ext (diagUnitary_isDiagonal _ _) (multiCtrlZPow_isDiagonal _ _)
    intro x; rw [diagEntry_diagUnitary, diagEntry_multiCtrlZPow, zeta2Pow_one, hg0123_act x]
    change (if (x 0 && x 1 && x 2 && x 3) = true then (-1 : ℂ) else 1) =
      if ({0, 1, 2, 3} : Finset (Fin 4)) ⊆ bitSupp x then -1 else 1
    have hact : (x 0 && x 1 && x 2 && x 3) = true ↔
        ({0, 1, 2, 3} : Finset (Fin 4)) ⊆ bitSupp x := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_bitSupp_iff,
        Bool.and_eq_true, and_assoc]
    rw [if_congr hact rfl rfl]
  have h4_val : zmodRoot 3 (4 : ZMod (2 ^ 3)) = -1 := by
    have hcast : (4 : ZMod (2 ^ 3)) = ((4 : ℕ) : ZMod (2 ^ 3)) := rfl
    rw [hcast, zmodRoot_natCast, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, zeta2Pow_succ_sq,
      zeta2Pow_succ_sq, zeta2Pow_one]
  refine ⟨?_, ⟨?_, ?_⟩, ⟨ccx234Perm_mem_cliffordHierarchy_three, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- Gate 1: `1 ∈ CH_1`
    rw [map_one, mem_cliffordHierarchy_one_iff]
    exact (pauliGroup 4).one_mem
  · -- Gate 2 (`CCCX`): `∈ CH_4`
    have hCCCZ : multiCtrlZPow ({0, 1, 2, 3} : Finset (Fin 4)) 0 ∈ cliffordHierarchy 4 4 := by
      have hS : ({0, 1, 2, 3} : Finset (Fin 4)).Nonempty := by decide
      have hcard : ({0, 1, 2, 3} : Finset (Fin 4)).card = 4 := by decide
      have hmem := ((mem_diagHierarchySet_iff _).mp (multiCtrlZPow_mem_diagHierarchySet hS 0)).2.2
      simpa [hcard] using hmem
    have hrew : permUnitaryHom 4 cccx0123Perm =
        singleH 3 * multiCtrlZPow ({0, 1, 2, 3} : Finset (Fin 4)) 0 * singleH 3 := by
      rw [← hH3_cccx]
      calc permUnitaryHom 4 cccx0123Perm
          = (singleH 3 * singleH 3) * permUnitaryHom 4 cccx0123Perm * (singleH 3 * singleH 3) := by
              simp
        _ = _ := by group
    rw [hrew]
    exact (mul_clifford_mem_cliffordHierarchy_iff (by omega)
      (singleH_mem_cliffordGroup 3) (singleH_mem_cliffordGroup 3) _).mpr hCCCZ
  · -- Gate 2 (`CCCX`): `∉ CH_3`
    exact perm_not_mem_ch3_of_nonAffine_conj ![true, false, false, false]
      ![false, true, false, false] ![false, false, true, false] (by decide)
  · -- Gate 3 (`CCX_{2,3,4}`): `∉ CH_2`
    rw [← mem_cliffordGroup_iff]
    exact ccx234Perm_not_mem_cliffordGroup
  · -- Gate 4 (`CCX_{0,1;2} * CCCX`): `∈ CH_4`
    let f4 : (Fin 4 → Bool) → ZMod (2 ^ 3) :=
      fun x => if x 0 && x 1 && x 2 && x 3 then 4 else 0
    have hD4 : multiCtrlZPow ({0, 1, 2, 3} : Finset (Fin 4)) 0 = diagRootUnitary f4 := by
      apply IsDiagonal.ext (multiCtrlZPow_isDiagonal _ _) (diagRootUnitary_isDiagonal _)
      intro x; rw [diagEntry_multiCtrlZPow, diagEntry_diagRootUnitary, zeta2Pow_one]
      have hiff : ({0, 1, 2, 3} : Finset (Fin 4)) ⊆ bitSupp x ↔
          (x 0 && x 1 && x 2 && x 3) = true := by rw [← suppOf3_eq]; revert x; decide
      by_cases h : (x 0 && x 1 && x 2 && x 3) = true
      · simp only [f4, hiff.mpr h, h, ↓reduceIte, h4_val]
      · have h' : ¬ ({0, 1, 2, 3} : Finset (Fin 4)) ⊆ bitSupp x := fun hs => h (hiff.mp hs)
        simp only [f4, h', h, Bool.false_eq_true, ↓reduceIte, zmodRoot_zero]
    have hU4_ch4 : permUnitaryHom 4 ccx012_4Perm * diagRootUnitary f4 ∈ cliffordHierarchy 4 4 := by
      apply perm_mul_diag_mem_ch4_of_diff_dhc3 (by apply Equiv.ext; decide) hccx012_ch3
      intro a
      rw [isDiagHierarchyCoeff_iff]
      have h0 : ccx012_4Perm 0 = 0 := by apply funext; decide
      refine ⟨by simp [h0, f4], fun S hS => ?_⟩
      let ccx012Fn4 : (Fin 4 → Bool) → (Fin 4 → Bool) :=
        fun x => Function.update x 2 (x 2 ^^ (x 0 && x 1))
      have heq : (fun x => f4 (ccx012_4Perm x + a) - f4 (ccx012_4Perm x) - f4 a) =
          (fun x => f4 (ccx012Fn4 x + a) - f4 (ccx012Fn4 x) - f4 a) := by
        ext x; rw [ccx012_4Perm_apply]
      rw [heq, ← mc83_eq]
      have hdec : ∀ (a : Fin 4 → Bool) (S : Finset (Fin 4)), S.Nonempty →
          ((2 : ZMod (2 ^ 3)) ^ (S.card - 1)) ∣
            mc83 (fun x => f4 (ccx012Fn4 x + a) - f4 (ccx012Fn4 x) - f4 a) S := by
        have h1 : ∀ (a : Fin 4 → Bool) (S : Finset (Fin 4)),
            S = ∅ ∨ S.card = 1 ∨
            (S.card = 2 ∧
              4 * mc83 (fun x => f4 (ccx012Fn4 x + a) - f4 (ccx012Fn4 x) - f4 a) S = 0) ∨
            (S.card = 3 ∧
              2 * mc83 (fun x => f4 (ccx012Fn4 x + a) - f4 (ccx012Fn4 x) - f4 a) S = 0) ∨
            (S.card = 4 ∧
              mc83 (fun x => f4 (ccx012Fn4 x + a) - f4 (ccx012Fn4 x) - f4 a) S = 0) := by
          decide
        intro a S hS
        rcases h1 a S with h0 | hc1 | ⟨hc2, hmc2⟩ | ⟨hc3, hmc3⟩ | ⟨hc4, hmc4⟩
        · exact absurd h0 hS.ne_empty
        · rw [hc1]; simp
        · rw [hc2, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
          exact (zmod8_two_dvd_iff3 _).mpr hmc2
        · rw [hc3, show ((2 : ZMod (2 ^ 3)) ^ (3 - 1)) = 4 by decide]
          exact (zmod8_four_dvd_iff3 _).mpr hmc3
        · rw [hc4, hmc4]; exact dvd_zero _
      exact hdec a S hS
    have hrew : permUnitaryHom 4 section3Gate4Perm =
        singleH 3 * (permUnitaryHom 4 ccx012_4Perm * diagRootUnitary f4) * singleH 3 := by
      rw [← hD4, ← hH3_cccx, section3Gate4Perm, map_mul]
      calc permUnitaryHom 4 ccx012_4Perm * permUnitaryHom 4 cccx0123Perm
          = (singleH 3 * singleH 3) * permUnitaryHom 4 ccx012_4Perm *
              permUnitaryHom 4 cccx0123Perm * (singleH 3 * singleH 3) := by simp
        _ = singleH 3 * (singleH 3 * permUnitaryHom 4 ccx012_4Perm) *
              permUnitaryHom 4 cccx0123Perm * singleH 3 * singleH 3 := by group
        _ = singleH 3 * (permUnitaryHom 4 ccx012_4Perm * singleH 3) *
              permUnitaryHom 4 cccx0123Perm * singleH 3 * singleH 3 := by rw [hH3_comm_012]
        _ = _ := by group
    rw [hrew]
    exact (mul_clifford_mem_cliffordHierarchy_iff (by omega)
      (singleH_mem_cliffordGroup 3) (singleH_mem_cliffordGroup 3) _).mpr hU4_ch4
  · -- Gate 4: `∉ CH_3`
    exact perm_not_mem_ch3_of_nonAffine_conj ![true, false, false, false]
      ![false, true, false, false] ![false, false, true, false] (by decide)
  · -- Gate 5 (`CCX_{1,2;3} * CCX_{0,1;2}`): `∈ CH_4`
    have hH3_ccx234 : singleH (3 : Fin 4) * permUnitaryHom 4 ccx234Perm * singleH (3 : Fin 4) =
        multiCtrlZPow ({1, 2, 3} : Finset (Fin 4)) 0 := by
      have h1 : permUnitaryHom 4 ccx234Perm = g123.toUnitary := by
        rw [MCNOTGate.toUnitary_eq, hg123]
      rw [h1, show (3 : Fin 4) = g123.target from rfl, singleH_conj_mcnot_eq_diag g123]
      apply IsDiagonal.ext (diagUnitary_isDiagonal _ _) (multiCtrlZPow_isDiagonal _ _)
      intro x; rw [diagEntry_diagUnitary, diagEntry_multiCtrlZPow, zeta2Pow_one, hg123_act x]
      change (if (x 1 && x 2 && x 3) = true then (-1 : ℂ) else 1) =
        if ({1, 2, 3} : Finset (Fin 4)) ⊆ bitSupp x then -1 else 1
      have hact : (x 1 && x 2 && x 3) = true ↔ ({1, 2, 3} : Finset (Fin 4)) ⊆ bitSupp x := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_bitSupp_iff,
          Bool.and_eq_true, and_assoc]
      rw [if_congr hact rfl rfl]
    let f5 : (Fin 4 → Bool) → ZMod (2 ^ 3) :=
      fun x => if x 1 && (x 2 ^^ (x 0 && x 1)) && x 3 then 4 else 0
    have hD5 : permUnitaryHom 4 ccx012_4Perm * multiCtrlZPow ({1, 2, 3} : Finset (Fin 4)) 0 *
        (permUnitaryHom 4 ccx012_4Perm)⁻¹ = diagRootUnitary f5 := by
      apply IsDiagonal.ext ((multiCtrlZPow_isDiagonal _ _).conj_perm _)
        (diagRootUnitary_isDiagonal _)
      intro x
      rw [diagEntry_conj_perm, diagEntry_multiCtrlZPow, diagEntry_diagRootUnitary, zeta2Pow_one]
      have hinv : ccx012_4Perm⁻¹ = ccx012_4Perm := by apply Equiv.ext; decide
      rw [hinv]
      have hiff : ({1, 2, 3} : Finset (Fin 4)) ⊆ bitSupp (ccx012_4Perm x) ↔
          (x 1 && (x 2 ^^ (x 0 && x 1)) && x 3) = true := by
        rw [← suppOf3_eq, ccx012_4Perm_apply]; revert x; decide
      by_cases h : (x 1 && (x 2 ^^ (x 0 && x 1)) && x 3) = true
      · simp only [f5, hiff.mpr h, h, ↓reduceIte, h4_val]
      · have h' : ¬ ({1, 2, 3} : Finset (Fin 4)) ⊆ bitSupp (ccx012_4Perm x) :=
          fun hs => h (hiff.mp hs)
        simp only [f5, h', h, Bool.false_eq_true, ↓reduceIte, zmodRoot_zero]
    have hU5_ch4 : permUnitaryHom 4 ccx012_4Perm * diagRootUnitary f5 ∈ cliffordHierarchy 4 4 := by
      apply perm_mul_diag_mem_ch4_of_diff_dhc3 (by apply Equiv.ext; decide) hccx012_ch3
      intro a
      rw [isDiagHierarchyCoeff_iff]
      have h0 : ccx012_4Perm 0 = 0 := by apply funext; decide
      refine ⟨by simp [h0, f5], fun S hS => ?_⟩
      let ccx012Fn4 : (Fin 4 → Bool) → (Fin 4 → Bool) :=
        fun x => Function.update x 2 (x 2 ^^ (x 0 && x 1))
      have heq : (fun x => f5 (ccx012_4Perm x + a) - f5 (ccx012_4Perm x) - f5 a) =
          (fun x => f5 (ccx012Fn4 x + a) - f5 (ccx012Fn4 x) - f5 a) := by
        ext x; rw [ccx012_4Perm_apply]
      rw [heq, ← mc83_eq]
      have hdec : ∀ (a : Fin 4 → Bool) (S : Finset (Fin 4)), S.Nonempty →
          ((2 : ZMod (2 ^ 3)) ^ (S.card - 1)) ∣
            mc83 (fun x => f5 (ccx012Fn4 x + a) - f5 (ccx012Fn4 x) - f5 a) S := by
        have h1 : ∀ (a : Fin 4 → Bool) (S : Finset (Fin 4)),
            S = ∅ ∨ S.card = 1 ∨
            (S.card = 2 ∧
              4 * mc83 (fun x => f5 (ccx012Fn4 x + a) - f5 (ccx012Fn4 x) - f5 a) S = 0) ∨
            (S.card = 3 ∧
              2 * mc83 (fun x => f5 (ccx012Fn4 x + a) - f5 (ccx012Fn4 x) - f5 a) S = 0) ∨
            (S.card = 4 ∧
              mc83 (fun x => f5 (ccx012Fn4 x + a) - f5 (ccx012Fn4 x) - f5 a) S = 0) := by
          decide
        intro a S hS
        rcases h1 a S with h0 | hc1 | ⟨hc2, hmc2⟩ | ⟨hc3, hmc3⟩ | ⟨hc4, hmc4⟩
        · exact absurd h0 hS.ne_empty
        · rw [hc1]; simp
        · rw [hc2, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
          exact (zmod8_two_dvd_iff3 _).mpr hmc2
        · rw [hc3, show ((2 : ZMod (2 ^ 3)) ^ (3 - 1)) = 4 by decide]
          exact (zmod8_four_dvd_iff3 _).mpr hmc3
        · rw [hc4, hmc4]; exact dvd_zero _
      exact hdec a S hS
    have hrew : permUnitaryHom 4 section3Gate5Perm =
        singleH 3 * (permUnitaryHom 4 ccx012_4Perm * diagRootUnitary f5) * singleH 3 := by
      have hinv_012 : permUnitaryHom 4 ccx012_4Perm * (permUnitaryHom 4 ccx012_4Perm) = 1 := by
        rw [← map_mul, show ccx012_4Perm * ccx012_4Perm = 1 by apply Equiv.ext; decide, map_one]
      have hconj5 : permUnitaryHom 4 ccx012_4Perm * diagRootUnitary f5 =
          multiCtrlZPow ({1, 2, 3} : Finset (Fin 4)) 0 * permUnitaryHom 4 ccx012_4Perm := by
        rw [← hD5]
        calc permUnitaryHom 4 ccx012_4Perm *
              (permUnitaryHom 4 ccx012_4Perm * multiCtrlZPow ({1, 2, 3} : Finset (Fin 4)) 0 *
                (permUnitaryHom 4 ccx012_4Perm)⁻¹)
            = (permUnitaryHom 4 ccx012_4Perm * permUnitaryHom 4 ccx012_4Perm) *
                multiCtrlZPow ({1, 2, 3} : Finset (Fin 4)) 0 *
                (permUnitaryHom 4 ccx012_4Perm)⁻¹ := by group
          _ = multiCtrlZPow ({1, 2, 3} : Finset (Fin 4)) 0 *
                (permUnitaryHom 4 ccx012_4Perm)⁻¹ := by rw [hinv_012, one_mul]
          _ = _ := by
                have hinv' : (permUnitaryHom 4 ccx012_4Perm)⁻¹ = permUnitaryHom 4 ccx012_4Perm :=
                  eq_inv_of_mul_eq_one_left hinv_012 |>.symm
                rw [hinv']
      rw [hconj5, ← hH3_ccx234, section3Gate5Perm, map_mul]
      calc permUnitaryHom 4 ccx234Perm * permUnitaryHom 4 ccx012_4Perm
          = (singleH 3 * singleH 3) * permUnitaryHom 4 ccx234Perm * (singleH 3 * singleH 3) *
              permUnitaryHom 4 ccx012_4Perm := by simp
        _ = singleH 3 * (singleH 3 * permUnitaryHom 4 ccx234Perm * singleH 3) *
              (singleH 3 * permUnitaryHom 4 ccx012_4Perm) := by group
        _ = singleH 3 * (singleH 3 * permUnitaryHom 4 ccx234Perm * singleH 3) *
              (permUnitaryHom 4 ccx012_4Perm * singleH 3) := by rw [hH3_comm_012]
        _ = _ := by group
    rw [hrew]
    exact (mul_clifford_mem_cliffordHierarchy_iff (by omega)
      (singleH_mem_cliffordGroup 3) (singleH_mem_cliffordGroup 3) _).mpr hU5_ch4
  · -- Gate 5: `∉ CH_3`
    apply perm_not_mem_ch3_of_nonAffine_conj ![false, true, false, false]
      ![true, false, false, false] ![false, true, false, false]
    simp only [Equiv.Perm.mul_apply, section3Gate5Perm_apply, section3Gate5Perm_inv_apply]
    decide

/-- **Section 3 Pairwise Non-Equivalence (`main.tex:125–164`)**: The five listed 4-qubit
permutation gates in $\mathcal{CH}$ represent five pairwise distinct affine equivalence classes. -/
theorem four_qubit_five_classes_pairwise_not_affineEquiv :
    ¬ AffineEquiv (1 : Equiv.Perm (Fin 4 → Bool)) cccx0123Perm ∧
    ¬ AffineEquiv (1 : Equiv.Perm (Fin 4 → Bool)) ccx234Perm ∧
    ¬ AffineEquiv (1 : Equiv.Perm (Fin 4 → Bool)) section3Gate4Perm ∧
    ¬ AffineEquiv (1 : Equiv.Perm (Fin 4 → Bool)) section3Gate5Perm ∧
    ¬ AffineEquiv cccx0123Perm ccx234Perm ∧
    ¬ AffineEquiv cccx0123Perm section3Gate4Perm ∧
    ¬ AffineEquiv cccx0123Perm section3Gate5Perm ∧
    ¬ AffineEquiv ccx234Perm section3Gate4Perm ∧
    ¬ AffineEquiv ccx234Perm section3Gate5Perm ∧
    ¬ AffineEquiv section3Gate4Perm section3Gate5Perm := by
  rcases four_qubit_five_classes_levels with
    ⟨h1_ch1, ⟨_, h2_not3⟩, ⟨h3_ch3, h3_not2⟩, ⟨_, h4_not3⟩, ⟨_, h5_not3⟩⟩
  have h1_ch2 : permUnitaryHom 4 (1 : Equiv.Perm (Fin 4 → Bool)) ∈ cliffordHierarchy 4 2 :=
    cliffordHierarchy_mono (by omega) h1_ch1
  have h1_ch3 : permUnitaryHom 4 (1 : Equiv.Perm (Fin 4 → Bool)) ∈ cliffordHierarchy 4 3 :=
    cliffordHierarchy_mono (by omega) h1_ch2
  have h5_deg2 : HasAlgDegLeTwo section3Gate5Perm := by
    have hd3_lin : ∀ u0 ua ub uc : Bool,
        ((u0 ^^ ua ^^ ub ^^ uc) ^^ (u0 ^^ ua ^^ ub) ^^ (u0 ^^ ua ^^ uc) ^^ (u0 ^^ ub ^^ uc) ^^
          (u0 ^^ ua) ^^ (u0 ^^ ub) ^^ (u0 ^^ uc) ^^ u0) = false := by decide
    have hd3_quad : ∀ u0 ua ub uc v0 va vb vc : Bool,
        (((u0 ^^ ua ^^ ub ^^ uc) && (v0 ^^ va ^^ vb ^^ vc)) ^^
          ((u0 ^^ ua ^^ ub) && (v0 ^^ va ^^ vb)) ^^ ((u0 ^^ ua ^^ uc) && (v0 ^^ va ^^ vc)) ^^
          ((u0 ^^ ub ^^ uc) && (v0 ^^ vb ^^ vc)) ^^ ((u0 ^^ ua) && (v0 ^^ va)) ^^
          ((u0 ^^ ub) && (v0 ^^ vb)) ^^ ((u0 ^^ uc) && (v0 ^^ vc)) ^^ (u0 && v0)) = false := by
      decide
    have hd3_xor : ∀ (f g : (Fin 4 → Bool) → Bool) (x a b c : Fin 4 → Bool),
        (f (x + a + b + c) ^^ f (x + a + b) ^^ f (x + a + c) ^^ f (x + b + c) ^^
          f (x + a) ^^ f (x + b) ^^ f (x + c) ^^ f x) = false →
        (g (x + a + b + c) ^^ g (x + a + b) ^^ g (x + a + c) ^^ g (x + b + c) ^^
          g (x + a) ^^ g (x + b) ^^ g (x + c) ^^ g x) = false →
        ((f (x + a + b + c) ^^ g (x + a + b + c)) ^^ (f (x + a + b) ^^ g (x + a + b)) ^^
          (f (x + a + c) ^^ g (x + a + c)) ^^ (f (x + b + c) ^^ g (x + b + c)) ^^
          (f (x + a) ^^ g (x + a)) ^^ (f (x + b) ^^ g (x + b)) ^^
          (f (x + c) ^^ g (x + c)) ^^ (f x ^^ g x)) = false := by
      have hswap : ∀ p q r s : Bool, ((p ^^ q) ^^ (r ^^ s)) = ((p ^^ r) ^^ (q ^^ s)) := by decide
      intro f g x a b c hf hg
      rw [hswap (f (x + a + b + c)) (g (x + a + b + c)) (f (x + a + b)) (g (x + a + b)),
        hswap _ _ (f (x + a + c)) (g (x + a + c)),
        hswap _ _ (f (x + b + c)) (g (x + b + c)),
        hswap _ _ (f (x + a)) (g (x + a)),
        hswap _ _ (f (x + b)) (g (x + b)),
        hswap _ _ (f (x + c)) (g (x + c)),
        hswap _ _ (f x) (g x), hf, hg]; rfl
    have hg5_0 : ∀ y : Fin 4 → Bool, gate5Fn y 0 = y 0 := fun y => by
      simp [gate5Fn, ccx234Fn3]
    have hg5_1 : ∀ y : Fin 4 → Bool, gate5Fn y 1 = y 1 := fun y => by
      simp [gate5Fn, ccx234Fn3]
    have hg5_2 : ∀ y : Fin 4 → Bool, gate5Fn y 2 = (y 2 ^^ (y 0 && y 1)) := fun y => by
      simp [gate5Fn, ccx234Fn3]
    have hg5_3 : ∀ y : Fin 4 → Bool,
        gate5Fn y 3 = ((y 3 ^^ (y 1 && y 2)) ^^ (y 0 && y 1)) := fun y => by
      have hupd : gate5Fn y 3 =
          (y 3 ^^ (y 1 && (y 2 ^^ (y 0 && y 1)))) := by
        simp [gate5Fn, ccx234Fn3]
      rw [hupd]
      cases y 0 <;> cases y 1 <;> cases y 2 <;> cases y 3 <;> rfl
    intro x a b c
    ext i
    simp only [section3Gate5Perm_apply, Pi.add_apply, bool_add_eq_xor, Pi.zero_apply]
    change (((((((gate5Fn (x + a + b + c) i ^^ gate5Fn (x + a + b) i) ^^
      gate5Fn (x + a + c) i) ^^ gate5Fn (x + b + c) i) ^^ gate5Fn (x + a) i) ^^
      gate5Fn (x + b) i) ^^ gate5Fn (x + c) i) ^^ gate5Fn x i) = false
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
    rcases hi with rfl | rfl | rfl | rfl
    · simp only [hg5_0, Pi.add_apply, bool_add_eq_xor]
      exact hd3_lin (x 0) (a 0) (b 0) (c 0)
    · simp only [hg5_1, Pi.add_apply, bool_add_eq_xor]
      exact hd3_lin (x 1) (a 1) (b 1) (c 1)
    · simp only [hg5_2]
      exact hd3_xor (fun y => y 2) (fun y => y 0 && y 1) x a b c
        (by simp only [Pi.add_apply, bool_add_eq_xor]; exact hd3_lin (x 2) (a 2) (b 2) (c 2))
        (by simp only [Pi.add_apply, bool_add_eq_xor]
            exact hd3_quad (x 0) (a 0) (b 0) (c 0) (x 1) (a 1) (b 1) (c 1))
    · simp only [hg5_3]
      exact hd3_xor (fun y => y 3 ^^ (y 1 && y 2)) (fun y => y 0 && y 1) x a b c
        (hd3_xor (fun y => y 3) (fun y => y 1 && y 2) x a b c
          (by simp only [Pi.add_apply, bool_add_eq_xor]; exact hd3_lin (x 3) (a 3) (b 3) (c 3))
          (by simp only [Pi.add_apply, bool_add_eq_xor]
              exact hd3_quad (x 1) (a 1) (b 1) (c 1) (x 2) (a 2) (b 2) (c 2)))
        (by simp only [Pi.add_apply, bool_add_eq_xor]
            exact hd3_quad (x 0) (a 0) (b 0) (c 0) (x 1) (a 1) (b 1) (c 1))
  have h2_not_deg2 : ¬ HasAlgDegLeTwo cccx0123Perm := fun h => by
    have h0 := h 0 ![true, false, false, false] ![false, true, false, false]
      ![false, false, true, false]
    revert h0; decide
  have h4_not_deg2 : ¬ HasAlgDegLeTwo section3Gate4Perm := fun h => by
    have h0 := h 0 ![true, false, false, false] ![false, true, false, false]
      ![false, false, true, false]
    revert h0; decide
  refine ⟨fun h => h2_not3 ((AffineEquiv.mem_cliffordHierarchy_iff (by omega) h).mp h1_ch3),
    fun h => h3_not2 ((AffineEquiv.mem_cliffordHierarchy_iff (by omega) h).mp h1_ch2),
    fun h => h4_not3 ((AffineEquiv.mem_cliffordHierarchy_iff (by omega) h).mp h1_ch3),
    fun h => h5_not3 ((AffineEquiv.mem_cliffordHierarchy_iff (by omega) h).mp h1_ch3),
    fun h => h2_not3 ((AffineEquiv.mem_cliffordHierarchy_iff (by omega) h).mpr h3_ch3),
    ?_,
    fun h => h2_not_deg2 (h.hasAlgDegLeTwo_iff.mpr h5_deg2),
    fun h => h4_not3 ((AffineEquiv.mem_cliffordHierarchy_iff (by omega) h).mp h3_ch3),
    fun h => h5_not3 ((AffineEquiv.mem_cliffordHierarchy_iff (by omega) h).mp h3_ch3),
    fun h => h4_not_deg2 (h.hasAlgDegLeTwo_iff.mpr h5_deg2)⟩
  -- Separate `cccx0123Perm` (`|supp| = 2`) from `section3Gate4Perm` (`|supp| = 4`):
  -- `L * R` fixes ≥ `16 - 2 - 4 = 10 > 8` points, so `L * R = 1` by `card_fixedPoints_affine_le`.
  intro hAE
  rcases (affineEquiv_iff cccx0123Perm section3Gate4Perm).mp hAE with ⟨L, hL, R, hR, hEq⟩
  let T : Equiv.Perm (Fin 4 → Bool) := L * R
  have hT_mem : T ∈ affinePermSubgroup 4 := (affinePermSubgroup 4).mul_mem hL hR
  let U : Finset (Fin 4 → Bool) :=
    permSupport cccx0123Perm ∪ (permSupport section3Gate4Perm).image (fun y => R⁻¹ y)
  have hsupp2 : (permSupport cccx0123Perm).card = 2 := by
    have h : permSupport cccx0123Perm =
        {![true, true, true, false], ![true, true, true, true]} := by
      ext x; rw [mem_permSupport_iff]; revert x; decide
    rw [h]; decide
  have hsupp4 : (permSupport section3Gate4Perm).card = 4 := by
    have h : permSupport section3Gate4Perm =
        {![true, true, false, false], ![true, true, false, true],
         ![true, true, true, false], ![true, true, true, true]} := by
      ext x; rw [mem_permSupport_iff]; revert x; decide
    rw [h]; decide
  have hU_le : U.card ≤ 6 := by
    have h1 := Finset.card_union_le (permSupport cccx0123Perm)
      ((permSupport section3Gate4Perm).image (fun y => R⁻¹ y))
    rw [hsupp2, Finset.card_image_of_injective _ R⁻¹.injective, hsupp4] at h1
    omega
  have hfix_sub : Uᶜ ⊆ Finset.univ.filter (fun x : Fin 4 → Bool => T x = x) := by
    intro x hx
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and,
      U] at hx
    have hP2x : cccx0123Perm x = x := by
      by_contra h; exact hx.1 (mem_permSupport_iff.mpr h)
    have hP4Rx : section3Gate4Perm (R x) = R x := by
      by_contra h
      exact hx.2 (R x) (mem_permSupport_iff.mpr h) (by simp)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    have hxEq := congr_arg (fun σ : Equiv.Perm (Fin 4 → Bool) => σ x) hEq
    change cccx0123Perm x = L (section3Gate4Perm (R x)) at hxEq
    rw [hP2x, hP4Rx] at hxEq
    exact hxEq.symm
  have hT1 : T = 1 := by
    by_contra hne
    have hle := card_fixedPoints_affine_le hT_mem hne
    have hge : 10 ≤ (Finset.univ.filter (fun x : Fin 4 → Bool => T x = x)).card := by
      have h1 := Finset.card_le_card hfix_sub
      have hcompl : Uᶜ.card + U.card = Fintype.card (Fin 4 → Bool) := Finset.card_compl_add_card U
      have h16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
      omega
    norm_num at hle
    omega
  have hL_eq : L = R⁻¹ := eq_inv_of_mul_eq_one_left hT1
  have hconj : cccx0123Perm = R⁻¹ * section3Gate4Perm * R := by rw [hEq, hL_eq]
  have hcard_eq : (permSupport cccx0123Perm).card = (permSupport section3Gate4Perm).card := by
    have hsupp_eq : permSupport cccx0123Perm =
        (permSupport section3Gate4Perm).image (fun y => R⁻¹ y) := by
      ext x
      simp only [mem_permSupport_iff, Finset.mem_image]
      constructor
      · intro hx
        refine ⟨R x, fun hfix => hx ?_, by simp⟩
        rw [hconj]; change R⁻¹ (section3Gate4Perm (R x)) = x; rw [hfix]; simp
      · rintro ⟨y, hy, rfl⟩ hfix
        apply hy
        rw [hconj] at hfix
        change R⁻¹ (section3Gate4Perm (R (R⁻¹ y))) = R⁻¹ y at hfix
        simpa using R⁻¹.injective hfix
    rw [hsupp_eq, Finset.card_image_of_injective _ R⁻¹.injective]
  omega

/-- Explicit 3-qubit 3-cycle permutation outside the entire Clifford hierarchy (contrasting with the
two 3-qubit $\mathcal{CH}$ classes `1` and `ccx012Perm` at `main.tex:125`). -/
def threeCycle3Perm : Equiv.Perm (Fin 3 → Bool) :=
  Equiv.swap ![false, false, false] ![false, false, true] *
    Equiv.swap ![false, false, true] ![false, true, false]

theorem threeCycle3Perm_not_inCliffordHierarchy :
    ¬ inCliffordHierarchy 3 (permUnitaryHom 3 threeCycle3Perm) := by
  intro hCH
  have hpsupp : permSupport threeCycle3Perm =
      {![false, false, false], ![false, false, true], ![false, true, false]} := by
    ext x; rw [mem_permSupport_iff]; revert x; decide
  have hcard : (permSupport threeCycle3Perm).card = 3 := by rw [hpsupp]; decide
  have hpow := cycleType_two_pow_of_inCliffordHierarchy threeCycle3Perm hcard (by omega) hCH
  have hcyc : threeCycle3Perm.IsCycle := by
    refine ⟨![false, false, false], by decide, fun x hx => ?_⟩
    have hmem : x = ![false, false, false] ∨ x = ![false, false, true] ∨
        x = ![false, true, false] := by
      have h : ∀ z : Fin 3 → Bool,
          z = ![false, false, false] ∨ z = ![false, false, true] ∨
          z = ![false, true, false] ∨ threeCycle3Perm z = z := by decide
      rcases h x with h1 | h2 | h3 | hfix
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
      · exact absurd hfix hx
    rcases hmem with rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by
        rw [show (2 : ℤ) = 1 + 1 by rfl, _root_.zpow_add, zpow_one, Equiv.Perm.mul_apply]; decide⟩
  have hsupp : threeCycle3Perm.support =
      {![false, false, false], ![false, false, true], ![false, true, false]} := by
    ext x; simp only [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
    revert x; decide
  have hct : threeCycle3Perm.cycleType = {3} := by
    rw [hcyc.cycleType, hsupp]; decide
  have h3mem : 3 ∈ threeCycle3Perm.cycleType := by rw [hct]; simp
  rcases hpow 3 h3mem with ⟨m, _, hm⟩
  have hm_le : m ≤ 2 := by
    by_contra hgt
    have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  interval_cases m <;> omega

/-! ### Joint Non-Degenerate Witness for Main Semi-Clifford Theorem (`main.tex:313`) -/

/-- **Non-degenerate witness (`main.tex:313`)**: The 4-qubit gate
`CCX_{2,3,4} * CCZ_{2,3,4}` (`CCiY` on wires `{1, 2, 3}`) is a genuine non-Clifford gate in
$\mathcal{CH}_3^{n=4}$ satisfying `IsSemiClifford` (confirming non-vacuity of
`ch3_four_qubit_isSemiClifford`). -/
theorem witness_nonClifford_ch3_four_qubit_isSemiClifford :
    let U : QubitUnitary 4 :=
      permUnitaryHom 4 ccx234Perm * multiCtrlZPow ({1, 2, 3} : Finset (Fin 4)) 0
    U ∈ cliffordHierarchy 4 3 ∧ U ∉ cliffordGroup 4 ∧ IsSemiClifford U := by
  intro U
  have hCCZ_diag : IsDiagonal (multiCtrlZPow ({1, 2, 3} : Finset (Fin 4)) 0) :=
    multiCtrlZPow_isDiagonal _ _
  have hU_ch3 : U ∈ cliffordHierarchy 4 3 := by
    rw [perm_mul_diag_mem_cliffordHierarchy_three_iff ccx234Perm_mem_cliffordHierarchy_three
      hCCZ_diag]
    intro a
    -- For every `a`, `ccx234Perm * X^a * CCZ * X^a * CCZ⁻¹ * ccx234Perm⁻¹` is diagonal Clifford!
    let f : (Fin 4 → Bool) → ZMod (2 ^ 3) := fun x => if x 1 && x 2 && x 3 then 4 else 0
    have h4 : zmodRoot 3 (4 : ZMod (2 ^ 3)) = -1 := by
      have hcast : (4 : ZMod (2 ^ 3)) = ((4 : ℕ) : ZMod (2 ^ 3)) := rfl
      rw [hcast, zmodRoot_natCast, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, zeta2Pow_succ_sq,
        zeta2Pow_succ_sq, zeta2Pow_one]
    have hCCZ_eq : multiCtrlZPow ({1, 2, 3} : Finset (Fin 4)) 0 = diagRootUnitary f := by
      apply IsDiagonal.ext hCCZ_diag (diagRootUnitary_isDiagonal f)
      intro x; rw [diagEntry_multiCtrlZPow, diagEntry_diagRootUnitary, zeta2Pow_one]
      have hiff : ({1, 2, 3} : Finset (Fin 4)) ⊆ bitSupp x ↔ (x 1 && x 2 && x 3) = true := by
        rw [← suppOf3_eq]; revert x; decide
      by_cases h : (x 1 && x 2 && x 3) = true
      · simp only [f, hiff.mpr h, h, ↓reduceIte, h4]
      · have h' : ¬ ({1, 2, 3} : Finset (Fin 4)) ⊆ bitSupp x := fun hs => h (hiff.mp hs)
        simp only [f, h', h, Bool.false_eq_true, ↓reduceIte, zmodRoot_zero]
    let E : QubitUnitary 4 :=
      permUnitaryHom 4 ccx234Perm * pauliXUnitary a * diagRootUnitary f * pauliXUnitary a *
        (diagRootUnitary f)⁻¹ * (permUnitaryHom 4 ccx234Perm)⁻¹
    rw [hCCZ_eq]
    have hE_eq : E = permUnitaryHom 4 ccx234Perm *
        (pauliXUnitary a * diagRootUnitary f * (pauliXUnitary a)⁻¹ * (diagRootUnitary f)⁻¹) *
        (permUnitaryHom 4 ccx234Perm)⁻¹ := by
      simp only [E, pauliXUnitary_inv]; group
    have hE_diag : IsDiagonal E := by
      rw [hE_eq, pauliXUnitary_eq_permUnitaryHom]
      exact (((diagRootUnitary_isDiagonal f).conj_perm _).mul
        (diagRootUnitary_isDiagonal f).inv).conj_perm ccx234Perm
    let g : (Fin 4 → Bool) → ZMod (2 ^ 3) := fun x => f (ccx234Fn3 x + a) - f (ccx234Fn3 x) - f a
    have hph : phaseUnitary 4 (zmodRoot 3 (-f a)) (zmodRoot_unit 3 (-f a)) * E =
        diagRootUnitary g := by
      apply IsDiagonal.ext ((phaseUnitary_isDiagonal _ _).mul hE_diag)
        (diagRootUnitary_isDiagonal g)
      intro x
      rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul hE_diag, diagEntry_phaseUnitary,
        hE_eq, diagEntry_conj_perm, ccx234Perm_inv, pauliXUnitary_eq_permUnitaryHom,
        ((diagRootUnitary_isDiagonal f).conj_perm _).diagEntry_mul
          (diagRootUnitary_isDiagonal f).inv,
        diagEntry_conj_perm, (diagRootUnitary_isDiagonal f).diagEntry_inv,
        diagEntry_diagRootUnitary, diagEntry_diagRootUnitary, diagEntry_diagRootUnitary]
      have hinv : (Equiv.addRight a)⁻¹ (ccx234Perm x) = ccx234Perm x + a := by
        change Equiv.addRight (-a) (ccx234Perm x) = ccx234Perm x + a
        have hneg : (-a : Fin 4 → Bool) = a := by
          ext i; exact (add_eq_zero_iff_eq_neg.mp (Cslib.BitString.add_self a) ▸ rfl)
        simp [Equiv.addRight, hneg]
      rw [hinv, ccx234Perm_apply, ← zmodRoot_sub, ← zmodRoot_add]
      congr 1; dsimp only [g, ccx234Fn3]; abel
    have hgC : diagRootUnitary g ∈ cliffordGroup 4 := by
      apply diagRootUnitary_mem_cliffordGroup_of_coeffs3
      · have : ccx234Fn3 0 = 0 := by apply funext; decide
        simp [g, this, f]
      · intro S hS1
        rw [← mc83_eq, zmod8_two_dvd_iff3]
        have h : ∀ (a : Fin 4 → Bool) (S : Finset (Fin 4)),
            S.card = 1 →
            4 * mc83 (fun x => f (ccx234Fn3 x + a) - f (ccx234Fn3 x) - f a) S = 0 := by decide
        exact h a S hS1
      · intro S hS2
        rw [← mc83_eq, zmod8_four_dvd_iff3]
        have h : ∀ (a : Fin 4 → Bool) (S : Finset (Fin 4)),
            S.card = 2 →
            2 * mc83 (fun x => f (ccx234Fn3 x + a) - f (ccx234Fn3 x) - f a) S = 0 := by decide
        exact h a S hS2
      · intro S hS3
        rw [← mc83_eq]
        have h : ∀ (a : Fin 4 → Bool) (S : Finset (Fin 4)),
            3 ≤ S.card →
            mc83 (fun x => f (ccx234Fn3 x + a) - f (ccx234Fn3 x) - f a) S = 0 := by decide
        exact h a S hS3
    rw [← hph] at hgC
    exact (mem_cliffordGroup_iff E).mpr
      ((phaseUnitary_mul_mem_cliffordHierarchy_iff (by omega) _ _ _).mp
        ((mem_cliffordGroup_iff _).mp hgC))
  have hU_notC : U ∉ cliffordGroup 4 := fun hC => by
    have hpermC := ((monomial_mem_cliffordGroup_iff ccx234Perm hCCZ_diag).mp hC).1
    exact ccx234Perm_not_mem_cliffordGroup hpermC
  exact ⟨hU_ch3, hU_notC, ch3_four_qubit_isSemiClifford hU_ch3⟩

end Papers.arxiv_2507_14370
