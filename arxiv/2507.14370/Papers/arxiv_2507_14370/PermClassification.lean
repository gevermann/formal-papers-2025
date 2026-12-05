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

public import Papers.arxiv_2507_14370.CycleStructures
public import Papers.arxiv_2507_14370.DiagonalProperties
import Papers.arxiv_2507_14370.WireMismatch
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Classification of $\mathcal{CH}_3$ Permutations on $n \le 4$ Qubits

This module proves unconditionally (without relying on external S-box tables) that every
permutation gate in $\mathcal{CH}_3^n$ for $n \le 4$ is affine-equivalent to either the identity
or Toffoli:
- For $n \in \{1, 2\}$: every permutation on $n$ qubits is affine (`perm_one_qubit_affine`,
  `perm_two_qubit_affine`).
- For $n = 3$: every permutation in $\mathcal{CH}_3^3$ is affine-equivalent to `1` or
  `ccx012Perm` (`perm_ch3_three_qubit_affineEquiv`).
- For $n = 4$: every permutation in $\mathcal{CH}_3^4$ is affine-equivalent to `1` or
  `ccx234Perm` (`perm_ch3_four_qubit_affineEquiv`, matching `main.tex:176` and Section 3).

The proof uses the $\mathbb{F}_2$-linear difference operators
$N_a(v) = f(f^{-1}(v) + a) + v + f(a)$, proving $N_a \circ N_b = 0$ for all $n \le 4$ by a
3-vector linear-independence bound inside $\mathrm{range}(N_c)$, followed by canonical
classification of alternating bilinear forms $B : W \times W \to H$ for $\dim W \le 3$.
-/

public section

namespace Papers.arxiv_2507_14370

open Matrix Cslib.BitString

private theorem zmod2_cases_pc (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide
private theorem zmod2_add_self_pc (c : ZMod 2) : c + c = 0 := by revert c; decide

/-! ### Canonical Toffoli Permutations on 3 and 4 Qubits -/

/-- 3-qubit Toffoli permutation `CCX(0, 1; 2)` on `Fin 3 → Bool`. -/
def ccx012Perm : Equiv.Perm (Fin 3 → Bool) where
  toFun x := Function.update x 2 (x 2 ^^ (x 0 && x 1))
  invFun x := Function.update x 2 (x 2 ^^ (x 0 && x 1))
  left_inv x := by
    ext i; fin_cases i <;> simp
  right_inv x := by
    ext i; fin_cases i <;> simp

/-- 4-qubit Toffoli permutation `CCX(1, 2; 3)` (denoted $CCX_{2,3,4}$ in `main.tex:176`,
acting trivially on wire `0`). -/
def ccx234Perm : Equiv.Perm (Fin 4 → Bool) where
  toFun x := Function.update x 3 (x 3 ^^ (x 1 && x 2))
  invFun x := Function.update x 3 (x 3 ^^ (x 1 && x 2))
  left_inv x := by
    ext i; fin_cases i <;> simp
  right_inv x := by
    ext i; fin_cases i <;> simp

theorem ccx012Perm_apply (x : Fin 3 → Bool) :
    ccx012Perm x = Function.update x 2 (x 2 ^^ (x 0 && x 1)) := by
  rfl

theorem ccx234Perm_apply (x : Fin 4 → Bool) :
    ccx234Perm x = Function.update x 3 (x 3 ^^ (x 1 && x 2)) := by
  rfl

theorem ccx012Perm_inv : ccx012Perm⁻¹ = ccx012Perm := by rfl
theorem ccx234Perm_inv : ccx234Perm⁻¹ = ccx234Perm := by rfl

/-- `ccx012Perm` is not affine, hence `permUnitaryHom 3 ccx012Perm ∉ cliffordGroup 3`. -/
theorem ccx012Perm_not_mem_cliffordGroup :
    permUnitaryHom 3 ccx012Perm ∉ cliffordGroup 3 := by
  intro h
  have haff := (isAffineMap_iff _).mp ((mem_affinePermSubgroup_iff _).mp
    ((mem_cliffordGroup_perm_iff_isAffineMap ccx012Perm).mp h))
  have h0 := congr_fun (haff ![true, false, false] ![false, true, false]) 2
  revert h0; decide

/-- `ccx234Perm` is not affine, hence `permUnitaryHom 4 ccx234Perm ∉ cliffordGroup 4`. -/
theorem ccx234Perm_not_mem_cliffordGroup :
    permUnitaryHom 4 ccx234Perm ∉ cliffordGroup 4 := by
  intro h
  have haff := (isAffineMap_iff _).mp ((mem_affinePermSubgroup_iff _).mp
    ((mem_cliffordGroup_perm_iff_isAffineMap ccx234Perm).mp h))
  have h0 := congr_fun (haff ![false, true, false, false] ![false, false, true, false]) 3
  revert h0; decide

private theorem toffoli_mem_ch3_of_mcnot {n : ℕ} (g : MCNOTGate n)
    (σ : Equiv.Perm (Fin n → Bool)) (S : Finset (Fin n)) (hSne : S.Nonempty) (hScard : S.card = 3)
    (hgPerm : g.toPerm = σ)
    (hact : ∀ x : Fin n → Bool, (g.active x && x g.target) = true ↔ S ⊆ bitSupp x) :
    permUnitaryHom n σ ∈ cliffordHierarchy n 3 := by
  have hconj : singleH g.target * permUnitaryHom n σ * singleH g.target = multiCtrlZPow S 0 := by
    have h1 : permUnitaryHom n σ = g.toUnitary := by rw [MCNOTGate.toUnitary_eq, hgPerm]
    rw [h1, singleH_conj_mcnot_eq_diag g]
    apply IsDiagonal.ext (diagUnitary_isDiagonal _ _) (multiCtrlZPow_isDiagonal _ _)
    intro x
    rw [diagEntry_diagUnitary, diagEntry_multiCtrlZPow, zeta2Pow_one]
    exact if_congr (hact x) rfl rfl
  have hCCZ : multiCtrlZPow S 0 ∈ cliffordHierarchy n 3 := by
    have hmem := ((mem_diagHierarchySet_iff _).mp (multiCtrlZPow_mem_diagHierarchySet hSne 0)).2.2
    simpa [hScard] using hmem
  have hrew : permUnitaryHom n σ =
      singleH g.target * multiCtrlZPow S 0 * singleH g.target := by
    rw [← hconj]
    calc permUnitaryHom n σ
        = (singleH g.target * singleH g.target) * permUnitaryHom n σ *
            (singleH g.target * singleH g.target) := by simp
      _ = _ := by group
  rw [hrew]
  exact (mul_clifford_mem_cliffordHierarchy_iff (by omega)
    (singleH_mem_cliffordGroup g.target) (singleH_mem_cliffordGroup g.target) _).mpr hCCZ

/-- Conjugating `ccx012Perm` by `singleH 2` gives `multiCtrlZPow {0, 1, 2} 0` (`CCZ`),
proving `permUnitaryHom 3 ccx012Perm ∈ cliffordHierarchy 3 3`. -/
theorem ccx012Perm_mem_cliffordHierarchy_three :
    permUnitaryHom 3 ccx012Perm ∈ cliffordHierarchy 3 3 := by
  let g : MCNOTGate 3 := ⟨2, ![some true, some true, none], by decide⟩
  have hg_act : ∀ x : Fin 3 → Bool, g.active x = (x 0 && x 1) := fun x => by
    apply Bool.eq_iff_iff.mpr; rw [MCNOTGate.active_eq_true_iff, Bool.and_eq_true]
    refine ⟨fun h => ⟨h 0 true rfl, h 1 true rfl⟩, fun ⟨h0, h1⟩ i b hi => ?_⟩
    fin_cases i
    · cases hi; exact h0
    · cases hi; exact h1
    · cases hi
  refine toffoli_mem_ch3_of_mcnot g ccx012Perm {0, 1, 2} (by decide) (by decide) ?_ ?_
  · apply Equiv.ext; intro x
    rw [MCNOTGate.toPerm_apply, ccx012Perm_apply, hg_act x]
    change Function.update x 2 (if (x 0 && x 1) = true then !x 2 else x 2) = _
    cases (x 0 && x 1) <;> simp
  · intro x; rw [hg_act x]
    simp only [g, Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_bitSupp_iff,
      Bool.and_eq_true, and_assoc]

/-- Conjugating `ccx234Perm` by `singleH 3` gives `multiCtrlZPow {1, 2, 3} 0` (`CCZ_{1,2,3}`),
proving `permUnitaryHom 4 ccx234Perm ∈ cliffordHierarchy 4 3`. -/
theorem ccx234Perm_mem_cliffordHierarchy_three :
    permUnitaryHom 4 ccx234Perm ∈ cliffordHierarchy 4 3 := by
  let g : MCNOTGate 4 := ⟨3, ![none, some true, some true, none], by decide⟩
  have hg_act : ∀ x : Fin 4 → Bool, g.active x = (x 1 && x 2) := fun x => by
    apply Bool.eq_iff_iff.mpr; rw [MCNOTGate.active_eq_true_iff, Bool.and_eq_true]
    refine ⟨fun h => ⟨h 1 true rfl, h 2 true rfl⟩, fun ⟨h1, h2⟩ i b hi => ?_⟩
    fin_cases i
    · cases hi
    · cases hi; exact h1
    · cases hi; exact h2
    · cases hi
  refine toffoli_mem_ch3_of_mcnot g ccx234Perm {1, 2, 3} (by decide) (by decide) ?_ ?_
  · apply Equiv.ext; intro x
    rw [MCNOTGate.toPerm_apply, ccx234Perm_apply, hg_act x]
    change Function.update x 3 (if (x 1 && x 2) = true then !x 3 else x 3) = _
    cases (x 1 && x 2) <;> simp
  · intro x; rw [hg_act x]
    simp only [g, Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_bitSupp_iff,
      Bool.and_eq_true, and_assoc]

/-! ### 1-Qubit and 2-Qubit Permutations Are All Affine -/

/-- Every 1-qubit permutation is affine. -/
theorem perm_one_qubit_affine (σ : Equiv.Perm (Fin 1 → Bool)) :
    σ ∈ affinePermSubgroup 1 := by
  rw [mem_affinePermSubgroup_iff, isAffineMap_iff]
  intro x y; ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have h01 : σ ![true] 0 = !σ ![false] 0 := by
    have hne : σ ![true] ≠ σ ![false] := fun h => by
      have := congr_fun (σ.injective h) 0; simp at this
    have h0 : σ ![true] 0 ≠ σ ![false] 0 := fun h => hne (funext fun j => by
      rw [Subsingleton.elim j 0]; exact h)
    cases h1 : σ ![true] 0 <;> cases h2 : σ ![false] 0 <;> simp [h1, h2] at h0 ⊢
  have heq_f : ∀ z : Fin 1 → Bool, z = ![z 0] := fun z => funext fun j => by
    rw [Subsingleton.elim j 0]; rfl
  have hx : x = ![x 0] := heq_f x
  have hy : y = ![y 0] := heq_f y
  have hxy : x + y = ![x 0 ^^ y 0] := funext fun j => by
    rw [Subsingleton.elim j 0]; rfl
  have h0 : (0 : Fin 1 → Bool) = ![false] := funext fun j => by
    rw [Subsingleton.elim j 0]; rfl
  simp only [Pi.add_apply, bool_add_eq_xor]
  rw [hxy, hx, hy, h0]
  cases x 0 <;> cases y 0 <;> simp [h01]

/-- Every 2-qubit permutation is affine (since `|AGL(2, F₂)| = 24 = 4!`). -/
theorem perm_two_qubit_affine (σ : Equiv.Perm (Fin 2 → Bool)) :
    σ ∈ affinePermSubgroup 2 := by
  -- Shift so `τ 0 = 0`; then the 3 nonzero values sum to 0 in `Fin 2 → Bool`!
  let τ : Equiv.Perm (Fin 2 → Bool) := Equiv.addRight (σ 0) * σ
  have hτ0 : τ 0 = 0 := by change σ 0 + σ 0 = 0; exact Cslib.BitString.add_self _
  have hτ_lin : ∀ x y : Fin 2 → Bool, τ (x + y) = τ x + τ y := by
    intro x y
    by_cases hx : x = 0
    · subst hx; simp [hτ0]
    · by_cases hy : y = 0
      · subst hy; simp [hτ0]
      · by_cases hxy : x = y
        · subst hxy; simp [Cslib.BitString.add_self, hτ0]
        · -- `x, y, x + y` are the 3 distinct nonzero vectors; `τ x, τ y, τ (x + y)` are distinct
          -- nonzero vectors in `Fin 2 → Bool`, hence `τ (x + y) = τ x + τ y`!
          have h1 : τ x ≠ 0 := fun h => hx (τ.injective (h.trans hτ0.symm))
          have h2 : τ y ≠ 0 := fun h => hy (τ.injective (h.trans hτ0.symm))
          have h3 : τ (x + y) ≠ 0 := fun h => hxy (by
            have h0 := τ.injective (h.trans hτ0.symm)
            have := congr_arg (· + y) h0; simpa [Cslib.BitString.add_cancel_right] using this)
          have h12 : τ x ≠ τ y := fun h => hxy (τ.injective h)
          have h13 : τ x ≠ τ (x + y) := fun h => hy (by
            have h0 := τ.injective h
            have := congr_arg (x + ·) h0; simpa [Cslib.BitString.add_cancel_left] using this.symm)
          have h23 : τ y ≠ τ (x + y) := fun h => hx (by
            have h0 := τ.injective h
            have := congr_arg (· + y) h0; simpa [Cslib.BitString.add_cancel_right] using this.symm)
          have hsum3 : ∀ a b c : Fin 2 → Bool,
              a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c → c = a + b := by
            decide
          exact hsum3 (τ x) (τ y) (τ (x + y)) h1 h2 h3 h12 h13 h23
  rw [mem_affinePermSubgroup_iff, isAffineMap_iff]
  intro x y
  have hstep := congr_arg (· + σ 0) (hτ_lin x y)
  change (σ (x + y) + σ 0) + σ 0 = (σ x + σ 0) + (σ y + σ 0) + σ 0 at hstep
  rw [Cslib.BitString.add_cancel_right] at hstep
  rw [hstep]
  calc σ x + σ 0 + (σ y + σ 0) + σ 0
      = σ x + σ y + σ 0 + (σ 0 + σ 0) := by abel
    _ = σ x + σ y + σ 0 := by rw [Cslib.BitString.add_self, add_zero]

/-! ### Linear-Equivalence Helper for Affine Equivalence -/

private noncomputable def linEquivToAffinePerm {n : ℕ}
    (E : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) : Equiv.Perm (Fin n → Bool) :=
  glToAffinePerm
    ⟨LinearMap.toMatrix' E.toLinearMap, LinearMap.toMatrix' E.symm.toLinearMap, by
      rw [← LinearMap.toMatrix'_comp]
      have hc : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id := by ext v; simp
      rw [hc, LinearMap.toMatrix'_id], by
      rw [← LinearMap.toMatrix'_comp]
      have hc : E.symm.toLinearMap.comp E.toLinearMap = LinearMap.id := by ext v; simp
      rw [hc, LinearMap.toMatrix'_id]⟩ 0

private theorem linEquivToAffinePerm_mem {n : ℕ}
    (E : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    linEquivToAffinePerm E ∈ affinePermSubgroup n :=
  glToAffinePerm_mem _ 0

private theorem linEquivToAffinePerm_apply {n : ℕ}
    (E : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (x : Fin n → Bool) :
    boolToZMod2Vec (linEquivToAffinePerm E x) = E (boolToZMod2Vec x) := by
  simp only [linEquivToAffinePerm, glToAffinePerm_apply, AddEquiv.apply_symm_apply, add_zero,
    LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]

/-! ### Structure of $\mathcal{CH}_3$ Permutations for $n \le 4$: Quadratic Normal Form -/

/-- For any $n \le 4$ and any $\mathcal{CH}_3$ permutation $\sigma$, there exist a decomposition
$(\mathrm{Fin}\, n \to \mathbb{F}_2) = W \oplus H$ (with $\dim H \ge 1$ when $n \ge 1$), a
permutation $\tau$ affine-equivalent to $\sigma$, a map $Q : W \to H$ with $Q(0) = 0$, and an
alternating bilinear map $B : W \times W \to H$ such that
$\tau(w + h) = w + h + Q(w)$ and $Q(w_1 + w_2) = Q(w_1) + Q(w_2) + B(w_1, w_2)$. -/
private theorem ch3_perm_quadratic_normal_form {n : ℕ} (hn : n ≤ 4) (hn_pos : 1 ≤ n)
    (σ : Equiv.Perm (Fin n → Bool)) (hσ : permUnitaryHom n σ ∈ cliffordHierarchy n 3) :
    ∃ (W H : Submodule (ZMod 2) (Fin n → ZMod 2)) (_hWH : IsCompl W H)
      (g : Equiv.Perm (Fin n → ZMod 2)) (Q : W → H)
      (B : W →ₗ[ZMod 2] W →ₗ[ZMod 2] H),
      1 ≤ Module.finrank (ZMod 2) H ∧
      AffineEquiv σ ((boolToZMod2Vec.toEquiv.trans g).trans boolToZMod2Vec.symm.toEquiv) ∧
      (∀ (w : W) (h : H), g (w.1 + h.1) = w.1 + h.1 + (Q w).1) ∧
      Q 0 = 0 ∧
      (∀ w₁ w₂ : W, Q (w₁ + w₂) = Q w₁ + Q w₂ + B w₁ w₂) ∧
      (∀ w : W, B w w = 0) := by
  -- Step 1: Translate so `σ₀ 0 = 0` and conjugate to `f` on `Fin n → ZMod 2`
  let σ₀ : Equiv.Perm (Fin n → Bool) := Equiv.addRight (σ 0) * σ
  have hAE0 : AffineEquiv σ σ₀ := by
    refine (affineEquiv_iff _ _).mpr
      ⟨Equiv.addRight (σ 0), addRight_mem_affinePermSubgroup (σ 0),
        1, (affinePermSubgroup n).one_mem, ?_⟩
    apply Equiv.ext; intro x
    change σ x = (σ x + σ 0) + σ 0
    rw [Cslib.BitString.add_cancel_right]
  have hσ₀_CH3 : permUnitaryHom n σ₀ ∈ cliffordHierarchy n 3 :=
    (AffineEquiv.mem_cliffordHierarchy_iff (by omega) hAE0).mp hσ
  have hσ₀0 : σ₀ 0 = 0 := by change σ 0 + σ 0 = 0; exact Cslib.BitString.add_self _
  let f : Equiv.Perm (Fin n → ZMod 2) :=
    (boolToZMod2Vec.symm.toEquiv.trans σ₀).trans boolToZMod2Vec.toEquiv
  have hf0 : f 0 = 0 := by
    change boolToZMod2Vec (σ₀ (boolToZMod2Vec.symm 0)) = 0
    rw [map_zero, hσ₀0, map_zero]
  have hself : ∀ v : Fin n → ZMod 2, v + v = 0 := fun v => by
    ext i; exact zmod2_add_self_pc (v i)
  -- Step 2: For every `a`, `T_a = σ₀ * addRight a * σ₀⁻¹` is affine ⇒ `N a` is linear
  have hT_aff : ∀ a : Fin n → Bool,
      σ₀ * Equiv.addRight a * σ₀⁻¹ ∈ affinePermSubgroup n := by
    intro a
    rw [← mem_cliffordGroup_perm_iff_isAffineMap, map_mul, map_mul, map_inv,
      ← pauliXUnitary_eq_permUnitaryHom]
    exact (mem_cliffordGroup_iff _).mpr
      ((mem_cliffordHierarchy_succ_iff (by omega) _).mp hσ₀_CH3 _
        (pauliXUnitary_mem_pauliGroup a))
  have hM_lin : ∀ a u v : Fin n → ZMod 2,
      f (f.symm (u + v) + a) + f a = (f (f.symm u + a) + f a) + (f (f.symm v + a) + f a) := by
    intro a u v
    have haff := (isAffineMap_iff _).mp ((mem_affinePermSubgroup_iff _).mp
      (hT_aff (boolToZMod2Vec.symm a))) (boolToZMod2Vec.symm u) (boolToZMod2Vec.symm v)
    have hZ := congr_arg boolToZMod2Vec haff
    have hEval : ∀ w : Fin n → ZMod 2,
        boolToZMod2Vec ((σ₀ * Equiv.addRight (boolToZMod2Vec.symm a) * σ₀⁻¹)
          (boolToZMod2Vec.symm w)) = f (f.symm w + a) := by
      intro w
      change boolToZMod2Vec (σ₀ (σ₀⁻¹ (boolToZMod2Vec.symm w) + boolToZMod2Vec.symm a)) =
        boolToZMod2Vec (σ₀ (boolToZMod2Vec.symm
          (boolToZMod2Vec (σ₀⁻¹ (boolToZMod2Vec.symm w)) + a)))
      rw [map_add boolToZMod2Vec.symm, AddEquiv.symm_apply_apply]
    have hEval0 : boolToZMod2Vec ((σ₀ * Equiv.addRight (boolToZMod2Vec.symm a) * σ₀⁻¹) 0) =
        f a := by
      have h0 := hEval 0
      rw [map_zero] at h0
      rw [h0]
      have hfs0 : f.symm 0 = 0 := by
        apply f.injective; rw [Equiv.apply_symm_apply, hf0]
      rw [hfs0, zero_add]
    rw [← map_add boolToZMod2Vec.symm, hEval (u + v), map_add boolToZMod2Vec,
      map_add boolToZMod2Vec, hEval u, hEval v, hEval0] at hZ
    rw [hZ, add_assoc _ (f a) (f a), hself, add_zero]
    calc f (f.symm u + a) + f (f.symm v + a)
        = f (f.symm u + a) + f (f.symm v + a) + (f a + f a) := by rw [hself, add_zero]
      _ = _ := by abel
  let N : (Fin n → ZMod 2) → ((Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) := fun a =>
    { toFun := fun v => f (f.symm v + a) + v + f a
      map_add' := fun u v => by
        have h := hM_lin a u v
        calc f (f.symm (u + v) + a) + (u + v) + f a
            = (f (f.symm (u + v) + a) + f a) + (u + v) := by abel
          _ = ((f (f.symm u + a) + f a) + (f (f.symm v + a) + f a)) + (u + v) := by rw [h]
          _ = _ := by abel
      map_smul' := fun r v => by
        rcases zmod2_cases_pc r with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply]
          have hfs0 : f.symm 0 = 0 := by apply f.injective; rw [Equiv.apply_symm_apply, hf0]
          rw [hfs0, zero_add, add_zero, hself]
        · simp }
  -- Step 3: Algebraic identities of `N`: symmetry, nilpotency, commutativity, and `N_a ∘ N_b = 0`
  have hN_apply : ∀ a v, N a v = f (f.symm v + a) + v + f a := fun _ _ => rfl
  have hN_symm : ∀ a b, N a (f b) = N b (f a) := fun a b => by
    simp only [hN_apply, Equiv.symm_apply_apply, add_comm b a]
    abel
  have hN_self : ∀ a, N a (f a) = 0 := fun a => by
    simp only [hN_apply, Equiv.symm_apply_apply, hself, hf0, zero_add]
  have hN_nilp : ∀ a v, N a (N a v) = 0 := fun a v => by
    have hM2 : f (f.symm (f (f.symm v + a)) + a) = v := by
      rw [Equiv.symm_apply_apply, add_assoc, hself, add_zero, Equiv.apply_symm_apply]
    have hexp : f (f.symm v + a) = v + N a v + f a := by
      rw [hN_apply]
      calc f (f.symm v + a) = f (f.symm v + a) + (v + v) + (f a + f a) := by
            rw [hself, hself, add_zero, add_zero]
        _ = _ := by abel
    have hstep := hN_apply a (f (f.symm v + a))
    rw [hM2, hexp, map_add, map_add, hN_self] at hstep
    calc N a (N a v)
        = (N a v + N a (N a v) + 0) + N a v := by
            rw [add_zero, add_comm (N a v), add_assoc, hself, add_zero]
      _ = (v + (v + N a v + f a) + f a) + N a v := by rw [hstep]
      _ = (v + v) + (N a v + N a v) + (f a + f a) := by abel
      _ = 0 := by simp [hself]
  have hN_comm : ∀ a b v, N a (N b v) = N b (N a v) := fun a b v => by
    have hMab : f (f.symm (f (f.symm v + b)) + a) = f (f.symm (f (f.symm v + a)) + b) := by
      simp only [Equiv.symm_apply_apply, add_assoc, add_comm b a]
    have h1 : f (f.symm (f (f.symm v + b)) + a) =
        v + N b v + f b + N a v + N a (N b v) + N a (f b) + f a := by
      have hexp : f (f.symm v + b) = v + N b v + f b := by
        rw [hN_apply]
        calc f (f.symm v + b) = f (f.symm v + b) + (v + v) + (f b + f b) := by
              rw [hself, hself, add_zero, add_zero]
          _ = _ := by abel
      have hstep := hN_apply a (f (f.symm v + b))
      calc f (f.symm (f (f.symm v + b)) + a)
          = N a (f (f.symm v + b)) + f (f.symm v + b) + f a := by
              rw [hstep]
              calc f (f.symm (f (f.symm v + b)) + a)
                  = f (f.symm (f (f.symm v + b)) + a) +
                      (f (f.symm v + b) + f (f.symm v + b)) + (f a + f a) := by
                        rw [hself, hself, add_zero, add_zero]
                _ = _ := by abel
        _ = N a (v + N b v + f b) + (v + N b v + f b) + f a := by rw [hexp]
        _ = _ := by rw [map_add, map_add]; abel
    have h2 : f (f.symm (f (f.symm v + a)) + b) =
        v + N a v + f a + N b v + N b (N a v) + N b (f a) + f b := by
      have hexp : f (f.symm v + a) = v + N a v + f a := by
        rw [hN_apply]
        calc f (f.symm v + a) = f (f.symm v + a) + (v + v) + (f a + f a) := by
              rw [hself, hself, add_zero, add_zero]
          _ = _ := by abel
      have hstep := hN_apply b (f (f.symm v + a))
      calc f (f.symm (f (f.symm v + a)) + b)
          = N b (f (f.symm v + a)) + f (f.symm v + a) + f b := by
              rw [hstep]
              calc f (f.symm (f (f.symm v + a)) + b)
                  = f (f.symm (f (f.symm v + a)) + b) +
                      (f (f.symm v + a) + f (f.symm v + a)) + (f b + f b) := by
                        rw [hself, hself, add_zero, add_zero]
                _ = _ := by abel
        _ = N b (v + N a v + f a) + (v + N a v + f a) + f b := by rw [hexp]
        _ = _ := by rw [map_add, map_add]; abel
    rw [h1, h2, hN_symm a b] at hMab
    have hsum := congr_arg (· + (v + N a v + N b v + f a + f b + N b (f a))) hMab
    have hL : v + N b v + f b + N a v + N a (N b v) + N b (f a) + f a +
        (v + N a v + N b v + f a + f b + N b (f a)) = N a (N b v) := by
      calc _ = N a (N b v) + (v + v) + (N a v + N a v) + (N b v + N b v) +
            (f a + f a) + (f b + f b) + (N b (f a) + N b (f a)) := by abel
        _ = N a (N b v) := by simp [hself]
    have hR : v + N a v + f a + N b v + N b (N a v) + N b (f a) + f b +
        (v + N a v + N b v + f a + f b + N b (f a)) = N b (N a v) := by
      calc _ = N b (N a v) + (v + v) + (N a v + N a v) + (N b v + N b v) +
            (f a + f a) + (f b + f b) + (N b (f a) + N b (f a)) := by abel
        _ = N b (N a v) := by simp [hself]
    rw [hL, hR] at hsum
    exact hsum
  have hN_comp_zero : ∀ a b v, N a (N b v) = 0 := by
    intro a b v
    by_contra hne
    let c := f.symm v
    have hv : v = f c := (Equiv.apply_symm_apply f v).symm
    let x := N a v
    let y := N b v
    let z := N a (N b v)
    have hx_mem : x ∈ LinearMap.range (N c) := by
      refine LinearMap.mem_range.mpr ⟨f a, ?_⟩
      change N c (f a) = N a v
      rw [hv, hN_symm]
    have hy_mem : y ∈ LinearMap.range (N c) := by
      refine LinearMap.mem_range.mpr ⟨f b, ?_⟩
      change N c (f b) = N b v
      rw [hv, hN_symm]
    have hz_mem : z ∈ LinearMap.range (N c) := by
      refine LinearMap.mem_range.mpr ⟨N a (f b), ?_⟩
      change N c (N a (f b)) = N a (N b v)
      rw [hN_comm c a (f b), hv, hN_symm c b]
    -- Show `x, y, z` are linearly independent in `range (N c)`!
    let φ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] LinearMap.range (N c) :=
      { toFun := fun t => ⟨t 0 • x + t 1 • y + t 2 • z,
          (LinearMap.range (N c)).add_mem
            ((LinearMap.range (N c)).add_mem ((LinearMap.range (N c)).smul_mem _ hx_mem)
              ((LinearMap.range (N c)).smul_mem _ hy_mem))
            ((LinearMap.range (N c)).smul_mem _ hz_mem)⟩
        map_add' := fun s t => Subtype.ext (by simp [add_smul]; abel)
        map_smul' := fun r t => Subtype.ext (by simp [smul_add, mul_smul]) }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro t ht
      have hval : t 0 • x + t 1 • y + t 2 • z = 0 := congr_arg Subtype.val ht
      have ht1 : t 1 = 0 := by
        have hNa := congr_arg (N a) hval
        simp only [map_add, map_smul, map_zero, x, y, z, hN_nilp a v, hN_nilp a (N b v),
          smul_zero, zero_add, add_zero] at hNa
        rcases zmod2_cases_pc (t 1) with h0 | h1
        · exact h0
        · rw [h1, one_smul] at hNa; exact absurd hNa hne
      have ht0 : t 0 = 0 := by
        have hNb := congr_arg (N b) hval
        simp only [map_add, map_smul, map_zero, x, y, z, hN_nilp b v, hN_comm b a v,
          hN_comm b a (N b v), smul_zero, add_zero] at hNb
        rcases zmod2_cases_pc (t 0) with h0 | h1
        · exact h0
        · rw [h1, one_smul] at hNb; exact absurd hNb hne
      have ht2 : t 2 = 0 := by
        rw [ht0, ht1, zero_smul, zero_smul, zero_add, zero_add] at hval
        rcases zmod2_cases_pc (t 2) with h0 | h1
        · exact h0
        · rw [h1, one_smul] at hval; exact absurd hval hne
      ext i; fin_cases i <;> assumption
    have hge3 : 3 ≤ Module.finrank (ZMod 2) (LinearMap.range (N c)) := by
      simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hφ_inj
    have hrk_le_ker : LinearMap.range (N c) ≤ LinearMap.ker (N c) := by
      rintro _ ⟨w, rfl⟩; exact hN_nilp c w
    have hnull := LinearMap.finrank_range_add_finrank_ker (N c)
    have hmono := Submodule.finrank_mono hrk_le_ker
    have hdim : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
    omega
  -- Step 4: Kernel `K = ⨅ a, ker (N a)` and preimage `H = f⁻¹(K)`
  let K : Submodule (ZMod 2) (Fin n → ZMod 2) := ⨅ a, LinearMap.ker (N a)
  have hmemK : ∀ v, v ∈ K ↔ ∀ a, N a v = 0 := fun v => by
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
  have hrange_le_K : ∀ a v, N a v ∈ K := fun a v =>
    (hmemK _).mpr fun b => hN_comp_zero b a v
  have hf_add : ∀ x y, f (x + y) = f x + f y + N y (f x) := fun x y => by
    have h := hN_apply y (f x)
    rw [Equiv.symm_apply_apply] at h
    calc f (x + y) = f (x + y) + (f x + f x) + (f y + f y) := by
          rw [hself, hself, add_zero, add_zero]
      _ = f x + f y + (f (x + y) + f x + f y) := by abel
      _ = _ := by rw [← h]
  let H : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    { carrier := { x | f x ∈ K }
      zero_mem' := by change f 0 ∈ K; rw [hf0]; exact K.zero_mem
      add_mem' := fun {x y} hx hy => by
        change f (x + y) ∈ K
        rw [hf_add x y, (hmemK (f x)).mp hx y, add_zero]
        exact K.add_mem hx hy
      smul_mem' := fun r x hx => by
        rcases zmod2_cases_pc r with rfl | rfl
        · change f (0 • x) ∈ K; rw [zero_smul, hf0]; exact K.zero_mem
        · simpa using hx }
  have hf_add_H : ∀ x : Fin n → ZMod 2, ∀ h ∈ H, f (x + h) = f x + f h := by
    intro x h hh
    rw [add_comm x h, hf_add h x, (hmemK (f h)).mp hh x, add_zero, add_comm]
  let fH : H ≃ₗ[ZMod 2] K :=
    { toFun := fun x => ⟨f x.1, x.2⟩
      invFun := fun y =>
        ⟨f.symm y.1, by change f (f.symm y.1) ∈ K; rw [Equiv.apply_symm_apply]; exact y.2⟩
      left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply f x.1)
      right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply f y.1)
      map_add' := fun x y => Subtype.ext (hf_add_H x.1 y.1 y.2)
      map_smul' := fun r x => by
        rcases zmod2_cases_pc r with rfl | rfl
        · apply Subtype.ext; change f (0 • x.1) = 0 • f x.1; simp [hf0]
        · apply Subtype.ext; simp }
  have hH_pos : 1 ≤ Module.finrank (ZMod 2) H := by
    have hK_ne_bot : K ≠ ⊥ := by
      intro hKb
      have hN0 : ∀ a, N a = 0 := fun a => by
        apply LinearMap.ext; intro v
        have hmem : N a v ∈ (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) := hKb ▸ hrange_le_K a v
        exact hmem
      have hK_top : K = ⊤ := by
        rw [eq_top_iff]; intro v _; exact (hmemK v).mpr fun a => by rw [hN0 a]; rfl
      have hdim_n : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) = n := by
        rw [finrank_top]; simp
      rw [hK_top] at hKb
      rw [hKb, finrank_bot] at hdim_n
      omega
    have hK_pos : 1 ≤ Module.finrank (ZMod 2) K := by
      by_contra hlt
      have h0 : Module.finrank (ZMod 2) K = 0 := by omega
      exact hK_ne_bot ((Submodule.finrank_eq_zero).mp h0)
    rw [fH.finrank_eq]; exact hK_pos
  -- Step 5: Pick complements `W` of `H` and `W'` of `K`, build `L`, and set `g = L⁻¹ ∘ f`
  rcases Submodule.exists_isCompl H with ⟨W, hHW⟩
  have hWH : IsCompl W H := hHW.symm
  rcases Submodule.exists_isCompl K with ⟨W', hKW'⟩
  have hW'K : IsCompl W' K := hKW'.symm
  let pWH := Submodule.prodEquivOfIsCompl W H hWH
  let pW'K := Submodule.prodEquivOfIsCompl W' K hW'K
  let projW' : (Fin n → ZMod 2) →ₗ[ZMod 2] W' :=
    (LinearMap.fst (ZMod 2) W' K).comp pW'K.symm.toLinearMap
  have hprojW'_K : ∀ k ∈ K, projW' k = 0 := fun k hk => by
    change (pW'K.symm k).1 = 0
    have hs := Submodule.prodEquivOfIsCompl_symm_apply_right W' K hW'K ⟨k, hk⟩
    rw [hs]
  have hprojW'_sub : ∀ v : Fin n → ZMod 2, v + (projW' v).1 ∈ K := fun v => by
    have hrec : (pW'K.symm v).1.1 + (pW'K.symm v).2.1 = v := by
      have h1 := pW'K.apply_symm_apply v
      simpa [pW'K] using h1
    have hEq : v + (projW' v).1 = (pW'K.symm v).2.1 := by
      change v + (pW'K.symm v).1.1 = (pW'K.symm v).2.1
      conv_lhs => arg 1; rw [← hrec]
      calc (pW'K.symm v).1.1 + (pW'K.symm v).2.1 + (pW'K.symm v).1.1
          = (pW'K.symm v).2.1 + ((pW'K.symm v).1.1 + (pW'K.symm v).1.1) := by abel
        _ = _ := by rw [hself, add_zero]
    rw [hEq]; exact (pW'K.symm v).2.2
  let φW : W →ₗ[ZMod 2] W' :=
    { toFun := fun w => projW' (f w.1)
      map_add' := fun w₁ w₂ => by
        change projW' (f (w₁.1 + w₂.1)) = projW' (f w₁.1) + projW' (f w₂.1)
        rw [hf_add w₁.1 w₂.1, map_add, map_add, hprojW'_K _ (hrange_le_K _ _), add_zero]
      map_smul' := fun r w => by
        rcases zmod2_cases_pc r with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply]; change projW' (f 0) = 0; rw [hf0, map_zero]
        · simp }
  have hφW_inj : Function.Injective φW := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hK : f w.1 ∈ K := by
      have hmem := hprojW'_sub (f w.1)
      change f w.1 + (φW w).1 ∈ K at hmem
      rw [hw] at hmem; simpa using hmem
    have hH : w.1 ∈ H := hK
    have hbot : w.1 ∈ W ⊓ H := ⟨w.2, hH⟩
    rw [hWH.inf_eq_bot] at hbot
    exact Subtype.ext hbot
  have hdim_WW' : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) W' := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hWH
    have h2 := Submodule.finrank_add_eq_of_isCompl hW'K
    have h3 := fH.finrank_eq
    omega
  have hφW_surj : Function.Surjective φW := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [(LinearEquiv.ofInjective φW hφW_inj).finrank_eq.symm, hdim_WW']
  let eW : W ≃ₗ[ZMod 2] W' := LinearEquiv.ofBijective φW ⟨hφW_inj, hφW_surj⟩
  let L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    pWH.symm.trans ((eW.prodCongr fH).trans pW'K)
  have hL_W : ∀ w : W, L w.1 = (projW' (f w.1)).1 := fun w => by
    have hs := Submodule.prodEquivOfIsCompl_symm_apply_left W H hWH w
    change pW'K ((eW.prodCongr fH) (pWH.symm w.1)) = (projW' (f w.1)).1
    rw [hs]
    change (φW w).1 + (fH 0).1 = (projW' (f w.1)).1
    rw [map_zero, Submodule.coe_zero, add_zero]; rfl
  have hL_H : ∀ h : H, L h.1 = f h.1 := fun h => by
    have hs := Submodule.prodEquivOfIsCompl_symm_apply_right W H hWH h
    change pW'K ((eW.prodCongr fH) (pWH.symm h.1)) = f h.1
    rw [hs]
    change (φW 0).1 + (fH h).1 = f h.1
    rw [map_zero, Submodule.coe_zero, zero_add]; rfl
  let g : Equiv.Perm (Fin n → ZMod 2) := f.trans L.symm.toEquiv
  have hAE_g :
      AffineEquiv σ ((boolToZMod2Vec.toEquiv.trans g).trans boolToZMod2Vec.symm.toEquiv) := by
    apply (affineEquiv_equivalence n).trans hAE0
    refine (affineEquiv_iff _ _).mpr
      ⟨linEquivToAffinePerm L, linEquivToAffinePerm_mem L,
        1, (affinePermSubgroup n).one_mem, Equiv.ext fun x => ?_⟩
    apply boolToZMod2Vec.injective
    rw [mul_one]
    change boolToZMod2Vec (σ₀ x) = boolToZMod2Vec (linEquivToAffinePerm L
      (((boolToZMod2Vec.toEquiv.trans g).trans boolToZMod2Vec.symm.toEquiv) x))
    rw [linEquivToAffinePerm_apply]
    simp only [Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      AddEquiv.apply_symm_apply, g, LinearEquiv.coe_toEquiv, LinearEquiv.apply_symm_apply]
    change boolToZMod2Vec (σ₀ x) = boolToZMod2Vec (σ₀ (boolToZMod2Vec.symm (boolToZMod2Vec x)))
    rw [AddEquiv.symm_apply_apply]
  -- Step 6: Extract `Q : W → H` and alternating bilinear `B : W →ₗ W →ₗ H`
  let Q : W → H := fun w => fH.symm ⟨f w.1 + L w.1, by rw [hL_W w]; exact hprojW'_sub (f w.1)⟩
  have hQ_val : ∀ w : W, L (Q w).1 = f w.1 + L w.1 := fun w => by
    rw [hL_H (Q w)]
    exact congr_arg Subtype.val (fH.apply_symm_apply
      ⟨f w.1 + L w.1, by rw [hL_W w]; exact hprojW'_sub (f w.1)⟩)
  have hg_form : ∀ (w : W) (h : H), g (w.1 + h.1) = w.1 + h.1 + (Q w).1 := by
    intro w h
    apply L.injective
    change L (L.symm (f (w.1 + h.1))) = L (w.1 + h.1 + (Q w).1)
    rw [LinearEquiv.apply_symm_apply, hf_add_H w.1 h.1 h.2, map_add, map_add, hL_H h, hQ_val w]
    calc f w.1 + f h.1 = f w.1 + f h.1 + (L w.1 + L w.1) := by rw [hself, add_zero]
      _ = _ := by abel
  have hQ0 : Q 0 = 0 := by
    apply Subtype.ext; apply L.injective
    rw [hQ_val 0, Submodule.coe_zero, hf0, map_zero, add_zero, Submodule.coe_zero, map_zero]
  have hLQ_add : ∀ w₁ w₂ : W, L (Q (w₁ + w₂) + Q w₁ + Q w₂).1 = N w₂.1 (f w₁.1) := fun w₁ w₂ => by
    simp only [Submodule.coe_add, map_add, hQ_val]
    rw [hf_add w₁.1 w₂.1]
    calc f w₁.1 + f w₂.1 + N w₂.1 (f w₁.1) + (L w₁.1 + L w₂.1) +
          (f w₁.1 + L w₁.1) + (f w₂.1 + L w₂.1)
        = N w₂.1 (f w₁.1) + (f w₁.1 + f w₁.1) + (f w₂.1 + f w₂.1) +
            (L w₁.1 + L w₁.1) + (L w₂.1 + L w₂.1) := by abel
      _ = N w₂.1 (f w₁.1) := by simp [hself]
  let Bfun : W → W → H := fun w₁ w₂ => fH.symm ⟨N w₂.1 (f w₁.1), hrange_le_K w₂.1 (f w₁.1)⟩
  have hLBfun : ∀ w₁ w₂ : W, L (Bfun w₁ w₂).1 = N w₂.1 (f w₁.1) := fun w₁ w₂ => by
    rw [hL_H]
    exact congr_arg Subtype.val (fH.apply_symm_apply ⟨N w₂.1 (f w₁.1), hrange_le_K w₂.1 (f w₁.1)⟩)
  let B : W →ₗ[ZMod 2] W →ₗ[ZMod 2] H :=
    { toFun := fun w₁ =>
        { toFun := fun w₂ => Bfun w₁ w₂
          map_add' := fun u v => by
            apply Subtype.ext; apply L.injective
            rw [Submodule.coe_add, map_add L, hLBfun, hLBfun, hLBfun]
            change N (u.1 + v.1) (f w₁.1) = N u.1 (f w₁.1) + N v.1 (f w₁.1)
            rw [hN_symm (u.1 + v.1) w₁.1, hN_symm u.1 w₁.1, hN_symm v.1 w₁.1, hf_add u.1 v.1,
              map_add, map_add, hN_comp_zero w₁.1 v.1 (f u.1), add_zero]
          map_smul' := fun r u => by
            rcases zmod2_cases_pc r with rfl | rfl
            · apply Subtype.ext; apply L.injective
              simp only [zero_smul, Submodule.coe_zero, map_zero, hLBfun]
              rw [hN_symm 0 w₁.1, hf0, map_zero]
            · simp }
      map_add' := fun w₁ w₁' => LinearMap.ext fun w₂ => by
        apply Subtype.ext; apply L.injective
        change L (Bfun (w₁ + w₁') w₂).1 = L (Bfun w₁ w₂ + Bfun w₁' w₂).1
        rw [Submodule.coe_add, map_add L, hLBfun, hLBfun, hLBfun]
        change N w₂.1 (f (w₁.1 + w₁'.1)) = N w₂.1 (f w₁.1) + N w₂.1 (f w₁'.1)
        rw [hf_add w₁.1 w₁'.1, map_add, map_add, hN_comp_zero w₂.1 w₁'.1 (f w₁.1), add_zero]
      map_smul' := fun r w₁ => LinearMap.ext fun w₂ => by
        rcases zmod2_cases_pc r with rfl | rfl
        · apply Subtype.ext; apply L.injective
          change L (Bfun (0 • w₁) w₂).1 = L ((0 : ZMod 2) • Bfun w₁ w₂).1
          simp only [zero_smul, Submodule.coe_zero, map_zero, hLBfun, hf0]
        · simp }
  have hQ_add : ∀ w₁ w₂ : W, Q (w₁ + w₂) = Q w₁ + Q w₂ + B w₁ w₂ := by
    intro w₁ w₂
    apply Subtype.ext; apply L.injective
    have hB : L (B w₁ w₂).1 = N w₂.1 (f w₁.1) := hLBfun w₁ w₂
    have hLsum := hLQ_add w₁ w₂
    simp only [Submodule.coe_add, map_add] at hLsum ⊢
    rw [hB, ← hLsum]
    calc L (Q (w₁ + w₂)).1
        = L (Q (w₁ + w₂)).1 + (L (Q w₁).1 + L (Q w₁).1) + (L (Q w₂).1 + L (Q w₂).1) := by
            rw [hself, hself, add_zero, add_zero]
      _ = _ := by abel
  have hB_alt : ∀ w : W, B w w = 0 := fun w => by
    apply Subtype.ext; apply L.injective
    change L (Bfun w w).1 = L (0 : H).1
    rw [hLBfun, hN_self, Submodule.coe_zero, map_zero]
  exact ⟨W, H, hWH, g, Q, B, hH_pos, hAE_g, hg_form, hQ0, hQ_add, hB_alt⟩

/-- Adding a linear shear `Λ : W →ₗ H` preserves affine equivalence and shifts `Q` to `Q + Λ`. -/
private theorem shear_quadratic_normal_form {n : ℕ}
    {W H : Submodule (ZMod 2) (Fin n → ZMod 2)} (hWH : IsCompl W H)
    {g : Equiv.Perm (Fin n → ZMod 2)} {Q : W → H}
    (hg : ∀ (w : W) (h : H), g (w.1 + h.1) = w.1 + h.1 + (Q w).1)
    (Λ : W →ₗ[ZMod 2] H) :
    ∃ g' : Equiv.Perm (Fin n → ZMod 2),
      AffineEquiv
        ((boolToZMod2Vec.toEquiv.trans g).trans boolToZMod2Vec.symm.toEquiv)
        ((boolToZMod2Vec.toEquiv.trans g').trans boolToZMod2Vec.symm.toEquiv) ∧
      (∀ (w : W) (h : H), g' (w.1 + h.1) = w.1 + h.1 + (Q w + Λ w).1) := by
  let pWH := Submodule.prodEquivOfIsCompl W H hWH
  let projW : (Fin n → ZMod 2) →ₗ[ZMod 2] W :=
    (LinearMap.fst (ZMod 2) W H).comp pWH.symm.toLinearMap
  have hself : ∀ v : Fin n → ZMod 2, v + v = 0 := fun v => by
    ext i; exact zmod2_add_self_pc (v i)
  have hprojW_wh : ∀ (w : W) (h : H), projW (w.1 + h.1) = w := fun w h => by
    have hs : pWH.symm (w.1 + h.1) = (w, h) := by
      apply pWH.injective; rw [pWH.apply_symm_apply]; rfl
    change (pWH.symm (w.1 + h.1)).1 = w
    rw [hs]
  let Slin : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    LinearMap.id + (H.subtype.comp (Λ.comp projW))
  have hS_inv : Slin.comp Slin = LinearMap.id := by
    apply LinearMap.ext; intro v
    have hrec : (pWH.symm v).1.1 + (pWH.symm v).2.1 = v := by
      have h1 := pWH.apply_symm_apply v; simpa [pWH] using h1
    change Slin (Slin v) = v
    rw [← hrec]
    let w := (pWH.symm v).1
    let h := (pWH.symm v).2
    have h1 : Slin (w.1 + h.1) = w.1 + (h + Λ w).1 := by
      change w.1 + h.1 + (Λ (projW (w.1 + h.1))).1 = w.1 + (h.1 + (Λ w).1)
      rw [hprojW_wh w h]; abel
    change Slin (Slin (w.1 + h.1)) = w.1 + h.1
    rw [h1]
    have h2 : Slin (w.1 + (h + Λ w).1) = w.1 + (h + Λ w + Λ w).1 := by
      change w.1 + (h + Λ w).1 + (Λ (projW (w.1 + (h + Λ w).1))).1 = _
      rw [hprojW_wh w (h + Λ w)]; simp [add_assoc]
    rw [h2]
    change w.1 + (h.1 + (Λ w).1 + (Λ w).1) = w.1 + h.1
    rw [add_assoc h.1, hself, add_zero]
  let S : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    LinearEquiv.ofLinearMap Slin Slin hS_inv hS_inv
  let g' : Equiv.Perm (Fin n → ZMod 2) := g.trans S.toEquiv
  refine ⟨g', ?_, ?_⟩
  · refine (affineEquiv_iff _ _).mpr
      ⟨linEquivToAffinePerm S, linEquivToAffinePerm_mem S,
        1, (affinePermSubgroup n).one_mem, Equiv.ext fun x => ?_⟩
    apply boolToZMod2Vec.injective
    rw [mul_one, Equiv.Perm.mul_apply, linEquivToAffinePerm_apply]
    simp only [Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      AddEquiv.apply_symm_apply, g']
    exact (LinearMap.congr_fun hS_inv (g (boolToZMod2Vec x))).symm
  · intro w h
    change S (g (w.1 + h.1)) = w.1 + h.1 + (Q w + Λ w).1
    rw [hg w h]
    have heq : w.1 + h.1 + (Q w).1 = w.1 + (h + Q w).1 := by simp [add_assoc]
    rw [heq]
    change w.1 + (h + Q w).1 + (Λ (projW (w.1 + (h + Q w).1))).1 = _
    rw [hprojW_wh w (h + Q w)]
    simp only [Submodule.coe_add]; abel

/-- If `g (w + h) = w + h` for all `w ∈ W, h ∈ H`, then `g = 1` (hence affine-equivalent to `1`).
-/
private theorem affineEquiv_one_of_Q_zero {n : ℕ}
    {W H : Submodule (ZMod 2) (Fin n → ZMod 2)} (hWH : IsCompl W H)
    {g : Equiv.Perm (Fin n → ZMod 2)}
    (hg : ∀ (w : W) (h : H), g (w.1 + h.1) = w.1 + h.1) :
    ((boolToZMod2Vec.toEquiv.trans g).trans boolToZMod2Vec.symm.toEquiv) = 1 := by
  let pWH := Submodule.prodEquivOfIsCompl W H hWH
  apply Equiv.ext; intro x
  apply boolToZMod2Vec.injective
  simp only [Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    AddEquiv.apply_symm_apply, Equiv.Perm.one_apply]
  have hrec : (pWH.symm (boolToZMod2Vec x)).1.1 + (pWH.symm (boolToZMod2Vec x)).2.1 =
      boolToZMod2Vec x := by
    have h1 := pWH.apply_symm_apply (boolToZMod2Vec x); simpa [pWH] using h1
  rw [← hrec]
  exact hg _ _

/-- Any alternating bilinear map on a `ZMod 2`-space of dimension `≤ 1` vanishes identically. -/
private theorem alt_bilin_zero_of_finrank_le_one {W H : Type*}
    [AddCommGroup W] [Module (ZMod 2) W] [Module.Finite (ZMod 2) W]
    [AddCommGroup H] [Module (ZMod 2) H]
    (hdim : Module.finrank (ZMod 2) W ≤ 1)
    (B : W →ₗ[ZMod 2] W →ₗ[ZMod 2] H) (hB_alt : ∀ w, B w w = 0) :
    ∀ x y : W, B x y = 0 := by
  intro x y
  by_cases hd0 : Module.finrank (ZMod 2) W = 0
  · have hsub : Subsingleton W := Module.finrank_zero_iff.mp hd0
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · have hd1 : Module.finrank (ZMod 2) W = 1 := by omega
    let eW : ZMod 2 ≃ₗ[ZMod 2] W :=
      LinearEquiv.ofFinrankEq (ZMod 2) W (by rw [Module.finrank_self, hd1])
    have hx : x = eW.symm x • eW 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, eW.apply_symm_apply]
    have hy : y = eW.symm y • eW 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, eW.apply_symm_apply]
    rw [hx, hy, map_smul, map_smul, LinearMap.smul_apply, hB_alt, smul_zero, smul_zero]

private theorem bool_xor_and_to_zmod2 (a b c : Bool) :
    bitEquiv.symm (c ^^ (a && b)) = bitEquiv.symm c + bitEquiv.symm a * bitEquiv.symm b := by
  cases a <;> cases b <;> cases c <;> decide

/-! ### Main Algebraic Classification Theorems for $n = 3$ and $n = 4$ -/

/-- Every 3-qubit permutation in $\mathcal{CH}_3^3$ is affine-equivalent to `1` or `ccx012Perm`. -/
theorem perm_ch3_three_qubit_affineEquiv (σ : Equiv.Perm (Fin 3 → Bool))
    (hσ : permUnitaryHom 3 σ ∈ cliffordHierarchy 3 3) :
    AffineEquiv σ 1 ∨ AffineEquiv σ ccx012Perm := by
  rcases ch3_perm_quadratic_normal_form (by omega) (by omega) σ hσ with
    ⟨W, H, hWH, g, Q, B, hH_pos, hAE_g, hg_form, hQ0, hQ_add, hB_alt⟩
  have hdim_sum : Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) H = 3 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hWH
    simpa using h1
  have hd_le : Module.finrank (ZMod 2) W ≤ 2 := by omega
  by_cases hd2 : Module.finrank (ZMod 2) W = 2
  · have hH1 : Module.finrank (ZMod 2) H = 1 := by omega
    let eW : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] W :=
      LinearEquiv.ofFinrankEq (Fin 2 → ZMod 2) W (by simp [hd2])
    let w₀ : W := eW ![1, 0]
    let w₁ : W := eW ![0, 1]
    let Λ : W →ₗ[ZMod 2] H :=
      { toFun := fun w => (eW.symm w) 0 • Q w₀ + (eW.symm w) 1 • Q w₁
        map_add' := fun x y => by simp [add_smul]; abel
        map_smul' := fun r x => by simp [smul_add, mul_smul] }
    rcases shear_quadratic_normal_form hWH hg_form Λ with ⟨g', hAE', hg'⟩
    let Q' : W → H := fun w => Q w + Λ w
    have hQ'0 : Q' 0 = 0 := by simp [Q', hQ0]
    have hQ'w0 : Q' w₀ = 0 := by
      have h0 : eW.symm w₀ = ![1, 0] := eW.symm_apply_apply _
      have hselfH : ∀ u : H, u + u = 0 := fun u => Subtype.ext (by ext i; exact zmod2_add_self_pc _)
      simp only [Q', Λ, LinearMap.coe_mk, AddHom.coe_mk, h0, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_smul, zero_smul, add_zero]
      exact hselfH _
    have hQ'w1 : Q' w₁ = 0 := by
      have h1 : eW.symm w₁ = ![0, 1] := eW.symm_apply_apply _
      have hselfH : ∀ u : H, u + u = 0 := fun u => Subtype.ext (by ext i; exact zmod2_add_self_pc _)
      simp only [Q', Λ, LinearMap.coe_mk, AddHom.coe_mk, h1, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_smul, zero_smul, zero_add]
      exact hselfH _
    have hQ'_formula : ∀ c₀ c₁ : ZMod 2,
        Q' (c₀ • w₀ + c₁ • w₁) = (c₀ * c₁) • B w₀ w₁ := by
      intro c₀ c₁
      rcases zmod2_cases_pc c₀ with rfl | rfl <;> rcases zmod2_cases_pc c₁ with rfl | rfl
      · simp [hQ'0]
      · simp [hQ'w1]
      · simp [hQ'w0]
      · simp only [one_smul, one_mul, Q', hQ_add w₀ w₁, map_add]
        have h1 : Q w₀ + Λ w₀ = 0 := hQ'w0
        have h2 : Q w₁ + Λ w₁ = 0 := hQ'w1
        calc Q w₀ + Q w₁ + B w₀ w₁ + (Λ w₀ + Λ w₁)
            = (Q w₀ + Λ w₀) + (Q w₁ + Λ w₁) + B w₀ w₁ := by abel
          _ = B w₀ w₁ := by rw [h1, h2, zero_add, zero_add]
    by_cases hu0 : B w₀ w₁ = 0
    · left
      have hg'id : ((boolToZMod2Vec.toEquiv.trans g').trans boolToZMod2Vec.symm.toEquiv) = 1 := by
        apply affineEquiv_one_of_Q_zero hWH
        intro w h
        have hw : w = (eW.symm w) 0 • w₀ + (eW.symm w) 1 • w₁ := by
          have hc : eW.symm w = (eW.symm w) 0 • ![1, 0] + (eW.symm w) 1 • ![0, 1] := by
            ext i; fin_cases i <;> simp
          conv_lhs => rw [← eW.apply_symm_apply w, hc, map_add, map_smul, map_smul]
        have hQw : Q' w = 0 := by rw [hw, hQ'_formula, hu0, smul_zero]
        have := hg' w h
        change g' (w.1 + h.1) = w.1 + h.1 + (Q' w).1 at this
        rw [this, hQw, Submodule.coe_zero, add_zero]
      rw [hg'id] at hAE'
      exact (affineEquiv_equivalence 3).trans hAE_g hAE'
    · right
      -- Basis `(w₀, w₁, B w₀ w₁)` conjugates `g'` to `ccx012Perm`!
      let u : H := B w₀ w₁
      let eH : ZMod 2 ≃ₗ[ZMod 2] H :=
        LinearEquiv.ofBijective
          { toFun := fun c => c • u
            map_add' := fun a b => add_smul a b u
            map_smul' := fun r a => mul_smul r a u }
          ⟨fun a b hab => by
              have h0 : (a - b) • u = 0 := by rw [sub_smul, sub_eq_zero]; exact hab
              rcases zmod2_cases_pc (a - b) with h | h
              · exact sub_eq_zero.mp h
              · rw [h, one_smul] at h0; exact absurd h0 hu0,
           fun h => by
              have hsp : Submodule.span (ZMod 2) ({u} : Set H) = ⊤ :=
                Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu0, hH1])
              have hmem : h ∈ Submodule.span (ZMod 2) ({u} : Set H) := by rw [hsp]; trivial
              rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
              exact ⟨c, hc⟩⟩
      let pWH := Submodule.prodEquivOfIsCompl W H hWH
      let E : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
        { toFun := fun c => c 0 • w₀.1 + c 1 • w₁.1 + c 2 • u.1
          invFun := fun v =>
            ![(eW.symm (pWH.symm v).1) 0, (eW.symm (pWH.symm v).1) 1, eH.symm (pWH.symm v).2]
          left_inv := fun c => by
            let w : W := c 0 • w₀ + c 1 • w₁
            let h : H := c 2 • u
            have hrec : pWH.symm (w.1 + h.1) = (w, h) := by
              apply pWH.injective; rw [pWH.apply_symm_apply]; rfl
            have hEq : c 0 • w₀.1 + c 1 • w₁.1 + c 2 • u.1 = w.1 + h.1 := rfl
            dsimp only
            rw [hEq, hrec]
            have hw : eW.symm w = ![c 0, c 1] := by
              apply eW.injective
              rw [eW.apply_symm_apply]
              have hc : (![c 0, c 1] : Fin 2 → ZMod 2) = c 0 • ![1, 0] + c 1 • ![0, 1] := by
                ext i; fin_cases i <;> simp
              rw [hc, map_add, map_smul, map_smul]
            have hh : eH.symm h = c 2 := by
              apply eH.injective; rw [eH.apply_symm_apply]; rfl
            ext i; fin_cases i <;> simp [hw, hh]
          right_inv := fun v => by
            have hrec : (pWH.symm v).1.1 + (pWH.symm v).2.1 = v := by
              have h1 := pWH.apply_symm_apply v; simpa [pWH] using h1
            have hw : (eW.symm (pWH.symm v).1) 0 • w₀ + (eW.symm (pWH.symm v).1) 1 • w₁ =
                (pWH.symm v).1 := by
              have hc : eW.symm (pWH.symm v).1 =
                  (eW.symm (pWH.symm v).1) 0 • ![1, 0] + (eW.symm (pWH.symm v).1) 1 • ![0, 1] := by
                ext i; fin_cases i <;> simp
              conv_rhs => rw [← eW.apply_symm_apply (pWH.symm v).1, hc, map_add, map_smul, map_smul]
            have hh : eH.symm (pWH.symm v).2 • u = (pWH.symm v).2 :=
              eH.apply_symm_apply (pWH.symm v).2
            calc (eW.symm (pWH.symm v).1) 0 • w₀.1 + (eW.symm (pWH.symm v).1) 1 • w₁.1 +
                  eH.symm (pWH.symm v).2 • u.1
                = ((eW.symm (pWH.symm v).1) 0 • w₀ + (eW.symm (pWH.symm v).1) 1 • w₁).1 +
                    (eH.symm (pWH.symm v).2 • u).1 := rfl
              _ = (pWH.symm v).1.1 + (pWH.symm v).2.1 := by rw [hw, hh]
              _ = v := hrec
          map_add' := fun c d => by simp [add_smul]; abel
          map_smul' := fun r c => by simp [smul_add, mul_smul] }
      have hAE_ccx : AffineEquiv
          ((boolToZMod2Vec.toEquiv.trans g').trans boolToZMod2Vec.symm.toEquiv) ccx012Perm := by
        refine (affineEquiv_iff _ _).mpr
          ⟨linEquivToAffinePerm E, linEquivToAffinePerm_mem E,
            linEquivToAffinePerm E.symm, linEquivToAffinePerm_mem E.symm, Equiv.ext fun x => ?_⟩
        apply boolToZMod2Vec.injective
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, linEquivToAffinePerm_apply]
        simp only [Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
          AddEquiv.apply_symm_apply]
        let y := linEquivToAffinePerm E.symm x
        let c := boolToZMod2Vec y
        have hx : boolToZMod2Vec x = E c := by
          have hy : boolToZMod2Vec y = E.symm (boolToZMod2Vec x) :=
            linEquivToAffinePerm_apply E.symm x
          rw [show c = boolToZMod2Vec y from rfl, hy, LinearEquiv.apply_symm_apply]
        rw [hx]
        have hccx : boolToZMod2Vec (ccx012Perm y) = Function.update c 2 (c 2 + c 0 * c 1) := by
          ext i; fin_cases i
          · change boolToZMod2Vec (ccx012Perm y) 0 = Function.update c 2 (c 2 + c 0 * c 1) 0
            rw [boolToZMod2Vec_apply, ccx012Perm_apply, Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]
            simp only [c, boolToZMod2Vec_apply]
          · change boolToZMod2Vec (ccx012Perm y) 1 = Function.update c 2 (c 2 + c 0 * c 1) 1
            rw [boolToZMod2Vec_apply, ccx012Perm_apply, Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]
            simp only [c, boolToZMod2Vec_apply]
          · change boolToZMod2Vec (ccx012Perm y) 2 = Function.update c 2 (c 2 + c 0 * c 1) 2
            rw [boolToZMod2Vec_apply, ccx012Perm_apply, Function.update_self, Function.update_self,
              bool_xor_and_to_zmod2]
            simp only [c, boolToZMod2Vec_apply]
        rw [hccx]
        let w : W := c 0 • w₀ + c 1 • w₁
        let h : H := c 2 • u
        have hEc : E c = w.1 + h.1 := rfl
        rw [hEc, hg' w h]
        have hQw : Q' w = (c 0 * c 1) • u := hQ'_formula (c 0) (c 1)
        change w.1 + h.1 + (Q' w).1 =
          (Function.update c 2 (c 2 + c 0 * c 1)) 0 • w₀.1 +
          (Function.update c 2 (c 2 + c 0 * c 1)) 1 • w₁.1 +
          (Function.update c 2 (c 2 + c 0 * c 1)) 2 • u.1
        rw [hQw]
        simp only [w, h, Submodule.coe_add, Submodule.coe_smul_of_tower, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), add_smul]
        abel
      exact (affineEquiv_equivalence 3).trans hAE_g ((affineEquiv_equivalence 3).trans hAE' hAE_ccx)
  · -- `dim W ≤ 1`: `B = 0`, so `Q'` vanishes after a linear shear!
    left
    have hB0 : ∀ x y : W, B x y = 0 :=
      alt_bilin_zero_of_finrank_le_one (by omega) B hB_alt
    let Λ : W →ₗ[ZMod 2] H :=
      { toFun := Q
        map_add' := fun x y => by rw [hQ_add, hB0, add_zero]
        map_smul' := fun r x => by
          rcases zmod2_cases_pc r with rfl | rfl
          · simp [hQ0]
          · simp }
    rcases shear_quadratic_normal_form hWH hg_form Λ with ⟨g', hAE', hg'⟩
    have hg'id : ((boolToZMod2Vec.toEquiv.trans g').trans boolToZMod2Vec.symm.toEquiv) = 1 := by
      apply affineEquiv_one_of_Q_zero hWH
      intro w h
      have hselfH : ∀ u : H, u + u = 0 := fun u => Subtype.ext (by ext i; exact zmod2_add_self_pc _)
      have h0 : Q w + Λ w = 0 := hselfH (Q w)
      rw [hg' w h, h0, Submodule.coe_zero, add_zero]
    rw [hg'id] at hAE'
    exact (affineEquiv_equivalence 3).trans hAE_g hAE'

/-- **Classification of 4-Qubit $\mathcal{CH}_3$ Permutations (Section 3 / Section 4,
`main.tex:176`)**: Every 4-qubit permutation gate in $\mathcal{CH}_3^4$ is affine-equivalent to
either the identity `1` or `ccx234Perm` ($CCX_{2,3,4}$). Proved unconditionally by
$\mathbb{F}_2$-linear algebra. -/
theorem perm_ch3_four_qubit_affineEquiv (σ : Equiv.Perm (Fin 4 → Bool))
    (hσ : permUnitaryHom 4 σ ∈ cliffordHierarchy 4 3) :
    AffineEquiv σ 1 ∨ AffineEquiv σ ccx234Perm := by
  rcases ch3_perm_quadratic_normal_form (by omega) (by omega) σ hσ with
    ⟨W, H, hWH, g, Q, B, hH_pos, hAE_g, hg_form, hQ0, hQ_add, hB_alt⟩
  have hdim_sum : Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) H = 4 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hWH
    simpa using h1
  have hselfH : ∀ u : H, u + u = 0 := fun u => Subtype.ext (by ext i; exact zmod2_add_self_pc _)
  -- Shared linear helper: if `B = 0`, `σ` is affine-equivalent to `1`
  have hB0_imp : (∀ x y : W, B x y = 0) → AffineEquiv σ 1 := by
    intro hB0
    let Λ : W →ₗ[ZMod 2] H :=
      { toFun := Q
        map_add' := fun x y => by rw [hQ_add, hB0, add_zero]
        map_smul' := fun r x => by
          rcases zmod2_cases_pc r with rfl | rfl
          · simp [hQ0]
          · simp }
    rcases shear_quadratic_normal_form hWH hg_form Λ with ⟨g', hAE', hg'⟩
    have hg'id : ((boolToZMod2Vec.toEquiv.trans g').trans boolToZMod2Vec.symm.toEquiv) = 1 := by
      apply affineEquiv_one_of_Q_zero hWH
      intro w h
      have h0 : Q w + Λ w = 0 := hselfH (Q w)
      rw [hg' w h, h0, Submodule.coe_zero, add_zero]
    rw [hg'id] at hAE'
    exact (affineEquiv_equivalence 4).trans hAE_g hAE'
  -- Shared basis helper: given a basis `(b0, b1, b2, b3)` of `Fin 4 → ZMod 2` where
  -- `g' (c0 b0 + c1 b1 + c2 b2 + c3 b3) = c0 b0 + c1 b1 + c2 b2 + (c3 + c1*c2) b3`,
  -- `g'` is affine-equivalent to `ccx234Perm`!
  have hbasis_ccx : ∀ (g' : Equiv.Perm (Fin 4 → ZMod 2))
      (E : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)),
      (∀ c : Fin 4 → ZMod 2, g' (E c) = E (Function.update c 3 (c 3 + c 1 * c 2))) →
      AffineEquiv ((boolToZMod2Vec.toEquiv.trans g').trans boolToZMod2Vec.symm.toEquiv)
        ccx234Perm := by
    intro g' E hg'E
    refine (affineEquiv_iff _ _).mpr
      ⟨linEquivToAffinePerm E, linEquivToAffinePerm_mem E,
        linEquivToAffinePerm E.symm, linEquivToAffinePerm_mem E.symm, Equiv.ext fun x => ?_⟩
    apply boolToZMod2Vec.injective
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, linEquivToAffinePerm_apply]
    simp only [Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      AddEquiv.apply_symm_apply]
    let y := linEquivToAffinePerm E.symm x
    let c := boolToZMod2Vec y
    have hx : boolToZMod2Vec x = E c := by
      have hy : boolToZMod2Vec y = E.symm (boolToZMod2Vec x) := linEquivToAffinePerm_apply E.symm x
      rw [show c = boolToZMod2Vec y from rfl, hy, LinearEquiv.apply_symm_apply]
    rw [hx, hg'E c]
    congr 1
    ext i; fin_cases i
    · change Function.update c 3 (c 3 + c 1 * c 2) 0 = boolToZMod2Vec (ccx234Perm y) 0
      rw [boolToZMod2Vec_apply, ccx234Perm_apply, Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]
      simp only [c, boolToZMod2Vec_apply]
    · change Function.update c 3 (c 3 + c 1 * c 2) 1 = boolToZMod2Vec (ccx234Perm y) 1
      rw [boolToZMod2Vec_apply, ccx234Perm_apply, Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]
      simp only [c, boolToZMod2Vec_apply]
    · change Function.update c 3 (c 3 + c 1 * c 2) 2 = boolToZMod2Vec (ccx234Perm y) 2
      rw [boolToZMod2Vec_apply, ccx234Perm_apply, Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]
      simp only [c, boolToZMod2Vec_apply]
    · change Function.update c 3 (c 3 + c 1 * c 2) 3 = boolToZMod2Vec (ccx234Perm y) 3
      rw [boolToZMod2Vec_apply, ccx234Perm_apply, Function.update_self, Function.update_self,
        bool_xor_and_to_zmod2]
      simp only [c, boolToZMod2Vec_apply]
  -- Case split on `dim W ∈ {0, 1, 2, 3}`
  by_cases hd1 : Module.finrank (ZMod 2) W ≤ 1
  · left
    exact hB0_imp (alt_bilin_zero_of_finrank_le_one hd1 B hB_alt)
  · by_cases hd2 : Module.finrank (ZMod 2) W = 2
    · -- `dim W = 2`, `dim H = 2`
      have hH2 : Module.finrank (ZMod 2) H = 2 := by omega
      let eW : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] W :=
        LinearEquiv.ofFinrankEq (Fin 2 → ZMod 2) W (by simp [hd2])
      let w₁ : W := eW ![1, 0]
      let w₂ : W := eW ![0, 1]
      let Λ : W →ₗ[ZMod 2] H :=
        { toFun := fun w => (eW.symm w) 0 • Q w₁ + (eW.symm w) 1 • Q w₂
          map_add' := fun x y => by simp [add_smul]; abel
          map_smul' := fun r x => by simp [smul_add, mul_smul] }
      rcases shear_quadratic_normal_form hWH hg_form Λ with ⟨g', hAE', hg'⟩
      let Q' : W → H := fun w => Q w + Λ w
      have hQ'0 : Q' 0 = 0 := by simp [Q', hQ0]
      have hQ'w1 : Q' w₁ = 0 := by
        have h1 : eW.symm w₁ = ![1, 0] := eW.symm_apply_apply _
        simp only [Q', Λ, LinearMap.coe_mk, AddHom.coe_mk, h1, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_smul, zero_smul, add_zero]
        exact hselfH _
      have hQ'w2 : Q' w₂ = 0 := by
        have h2 : eW.symm w₂ = ![0, 1] := eW.symm_apply_apply _
        simp only [Q', Λ, LinearMap.coe_mk, AddHom.coe_mk, h2, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_smul, zero_smul, zero_add]
        exact hselfH _
      have hQ'_formula : ∀ c₁ c₂ : ZMod 2,
          Q' (c₁ • w₁ + c₂ • w₂) = (c₁ * c₂) • B w₁ w₂ := by
        intro c₁ c₂
        rcases zmod2_cases_pc c₁ with rfl | rfl <;> rcases zmod2_cases_pc c₂ with rfl | rfl
        · simp [hQ'0]
        · simp [hQ'w2]
        · simp [hQ'w1]
        · simp only [one_smul, one_mul, Q', hQ_add w₁ w₂, map_add]
          have h1 : Q w₁ + Λ w₁ = 0 := hQ'w1
          have h2 : Q w₂ + Λ w₂ = 0 := hQ'w2
          calc Q w₁ + Q w₂ + B w₁ w₂ + (Λ w₁ + Λ w₂)
              = (Q w₁ + Λ w₁) + (Q w₂ + Λ w₂) + B w₁ w₂ := by abel
            _ = B w₁ w₂ := by rw [h1, h2, zero_add, zero_add]
      by_cases hu0 : B w₁ w₂ = 0
      · left
        have hg'id : ((boolToZMod2Vec.toEquiv.trans g').trans boolToZMod2Vec.symm.toEquiv) = 1 := by
          apply affineEquiv_one_of_Q_zero hWH
          intro w h
          have hw : w = (eW.symm w) 0 • w₁ + (eW.symm w) 1 • w₂ := by
            have hc : eW.symm w = (eW.symm w) 0 • ![1, 0] + (eW.symm w) 1 • ![0, 1] := by
              ext i; fin_cases i <;> simp
            conv_lhs => rw [← eW.apply_symm_apply w, hc, map_add, map_smul, map_smul]
          have hQw : Q' w = 0 := by rw [hw, hQ'_formula, hu0, smul_zero]
          have := hg' w h
          change g' (w.1 + h.1) = w.1 + h.1 + (Q' w).1 at this
          rw [this, hQw, Submodule.coe_zero, add_zero]
        rw [hg'id] at hAE'
        exact (affineEquiv_equivalence 4).trans hAE_g hAE'
      · right
        let u : H := B w₁ w₂
        let spU : Submodule (ZMod 2) H := Submodule.span (ZMod 2) {u}
        rcases Submodule.exists_isCompl spU with ⟨H₀, hUH₀⟩
        have hH₀_dim : Module.finrank (ZMod 2) H₀ = 1 := by
          have h1 := Submodule.finrank_add_eq_of_isCompl hUH₀
          rw [finrank_span_singleton hu0, hH2] at h1; omega
        have hH₀_ne_bot : H₀ ≠ ⊥ := by
          intro hb; rw [hb, finrank_bot] at hH₀_dim; omega
        rcases (Submodule.ne_bot_iff _).mp hH₀_ne_bot with ⟨h₀, hh₀_mem, hh₀_ne⟩
        -- Basis of `H`: `(h₀, u)`, so basis of `V` is `(h₀, w₁, w₂, u)`!
        let φH : (Fin 2 → ZMod 2) →ₗ[ZMod 2] H :=
          { toFun := fun d => d 0 • h₀ + d 1 • u
            map_add' := fun a b => by simp [add_smul]; abel
            map_smul' := fun r a => by simp [smul_add, mul_smul] }
        have hφH_inj : Function.Injective φH := by
          rw [injective_iff_map_eq_zero]
          intro d hd
          have hEq : d 0 • h₀ = d 1 • u := by
            have h0 : d 0 • h₀ + d 1 • u = 0 := hd
            calc d 0 • h₀ = d 0 • h₀ + (d 1 • u + d 1 • u) := by rw [hselfH, add_zero]
              _ = (d 0 • h₀ + d 1 • u) + d 1 • u := by abel
              _ = d 1 • u := by rw [h0, zero_add]
          have hmem_inf : d 0 • h₀ ∈ spU ⊓ H₀ :=
            ⟨hEq ▸ Submodule.mem_span_singleton.mpr ⟨d 1, rfl⟩, H₀.smul_mem _ hh₀_mem⟩
          rw [hUH₀.inf_eq_bot] at hmem_inf
          have hd0_zero : d 0 • h₀ = 0 := hmem_inf
          have hd0 : d 0 = 0 := by
            rcases zmod2_cases_pc (d 0) with h | h
            · exact h
            · rw [h, one_smul] at hd0_zero; exact absurd hd0_zero hh₀_ne
          have hd1' : d 1 = 0 := by
            rw [hd0_zero] at hEq
            rcases zmod2_cases_pc (d 1) with h | h
            · exact h
            · rw [h, one_smul] at hEq; exact absurd hEq.symm hu0
          ext i; fin_cases i <;> assumption
        have hφH_surj : Function.Surjective φH := by
          rw [← LinearMap.range_eq_top]
          apply Submodule.eq_top_of_finrank_eq
          rw [(LinearEquiv.ofInjective φH hφH_inj).finrank_eq.symm]
          simp [hH2]
        let eH : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] H := LinearEquiv.ofBijective φH ⟨hφH_inj, hφH_surj⟩
        let pWH := Submodule.prodEquivOfIsCompl W H hWH
        let φE : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
          { toFun := fun c => (c 1 • w₁ + c 2 • w₂).1 + (c 0 • h₀ + c 3 • u).1
            map_add' := fun a b => by simp [add_smul]; abel
            map_smul' := fun r a => by simp [smul_add, mul_smul] }
        have hφE_inj : Function.Injective φE := by
          rw [injective_iff_map_eq_zero]
          intro c hc
          have hpair : pWH ((c 1 • w₁ + c 2 • w₂), (c 0 • h₀ + c 3 • u)) = 0 := hc
          have h00 : ((c 1 • w₁ + c 2 • w₂), (c 0 • h₀ + c 3 • u)) = (0, 0) :=
            pWH.injective (hpair.trans (map_zero pWH).symm)
          have hw0 : c 1 • w₁ + c 2 • w₂ = 0 := congr_arg Prod.fst h00
          have hh0' : c 0 • h₀ + c 3 • u = 0 := congr_arg Prod.snd h00
          have hcW : (![c 1, c 2] : Fin 2 → ZMod 2) = 0 := by
            apply eW.injective
            rw [map_zero]
            have hdecomp : (![c 1, c 2] : Fin 2 → ZMod 2) = c 1 • ![1, 0] + c 2 • ![0, 1] := by
              ext i; fin_cases i <;> simp
            rw [hdecomp, map_add, map_smul, map_smul]; exact hw0
          have hcH : (![c 0, c 3] : Fin 2 → ZMod 2) = 0 := hφH_inj (by
            change c 0 • h₀ + c 3 • u = φH 0
            rw [map_zero]; exact hh0')
          ext i; fin_cases i
          · exact congr_fun hcH 0
          · exact congr_fun hcW 0
          · exact congr_fun hcW 1
          · exact congr_fun hcH 1
        have hφE_surj : Function.Surjective φE := by
          rw [← LinearMap.range_eq_top]
          apply Submodule.eq_top_of_finrank_eq
          rw [(LinearEquiv.ofInjective φE hφE_inj).finrank_eq.symm]
        let E : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
          LinearEquiv.ofBijective φE ⟨hφE_inj, hφE_surj⟩
        have hAE_ccx := hbasis_ccx g' E (fun c => by
          let w : W := c 1 • w₁ + c 2 • w₂
          let h : H := c 0 • h₀ + c 3 • u
          change g' (w.1 + h.1) = _
          rw [hg' w h]
          have hQw : Q' w = (c 1 * c 2) • u := hQ'_formula (c 1) (c 2)
          change w.1 + h.1 + (Q' w).1 =
            ((Function.update c 3 (c 3 + c 1 * c 2)) 1 • w₁ +
              (Function.update c 3 (c 3 + c 1 * c 2)) 2 • w₂).1 +
            ((Function.update c 3 (c 3 + c 1 * c 2)) 0 • h₀ +
              (Function.update c 3 (c 3 + c 1 * c 2)) 3 • u).1
          rw [hQw]
          simp only [w, h, Submodule.coe_add, Submodule.coe_smul_of_tower, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
            Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
            Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3), add_smul]
          abel)
        exact (affineEquiv_equivalence 4).trans hAE_g
          ((affineEquiv_equivalence 4).trans hAE' hAE_ccx)
    · -- `dim W = 3`, `dim H = 1`!
      have hd3 : Module.finrank (ZMod 2) W = 3 := by omega
      have hH1 : Module.finrank (ZMod 2) H = 1 := by omega
      have hH_ne_bot : H ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hH1; omega
      rcases (Submodule.ne_bot_iff _).mp hH_ne_bot with ⟨uVal, huVal_mem, huVal_ne⟩
      let u : H := ⟨uVal, huVal_mem⟩
      have hu_ne : u ≠ 0 := fun h => huVal_ne (congr_arg Subtype.val h)
      let eH : ZMod 2 ≃ₗ[ZMod 2] H :=
        LinearEquiv.ofBijective
          { toFun := fun c => c • u
            map_add' := fun a b => add_smul a b u
            map_smul' := fun r a => mul_smul r a u }
          ⟨fun a b hab => by
              have h0 : (a - b) • u = 0 := by rw [sub_smul, sub_eq_zero]; exact hab
              rcases zmod2_cases_pc (a - b) with h | h
              · exact sub_eq_zero.mp h
              · rw [h, one_smul] at h0; exact absurd h0 hu_ne,
           fun h => by
              have hsp : Submodule.span (ZMod 2) ({u} : Set H) = ⊤ :=
                Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu_ne, hH1])
              have hmem : h ∈ Submodule.span (ZMod 2) ({u} : Set H) := by rw [hsp]; trivial
              rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
              exact ⟨c, hc⟩⟩
      let β : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun x => eH.symm.toLinearMap.comp (B x)
          map_add' := fun x y => LinearMap.ext fun z => by simp
          map_smul' := fun r x => LinearMap.ext fun z => by simp }
      have hB_eq_β : ∀ x y : W, B x y = β x y • u := fun x y =>
        (eH.apply_symm_apply (B x y)).symm
      have hβ_alt : ∀ x : W, β x x = 0 := fun x => by
        change eH.symm (B x x) = 0; rw [hB_alt, map_zero]
      have hβ_symm : ∀ x y : W, β x y = β y x := fun x y => by
        have h := hβ_alt (x + y)
        simp only [map_add, LinearMap.add_apply, hβ_alt x, hβ_alt y, zero_add, add_zero] at h
        calc β x y = β x y + (β y x + β y x) := by rw [zmod2_add_self_pc, add_zero]
          _ = (β y x + β x y) + β y x := by abel
          _ = β y x := by rw [h, zero_add]
      let eW : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] W :=
        LinearEquiv.ofFinrankEq (Fin 3 → ZMod 2) W (by simp [hd3])
      let w0 : W := eW ![1, 0, 0]
      let w1 : W := eW ![0, 1, 0]
      let w2 : W := eW ![0, 0, 1]
      let α01 : ZMod 2 := β w0 w1
      let α02 : ZMod 2 := β w0 w2
      let α12 : ZMod 2 := β w1 w2
      by_cases hall0 : α01 = 0 ∧ α02 = 0 ∧ α12 = 0
      · left
        apply hB0_imp; intro x y
        rw [hB_eq_β]
        have hdecomp : ∀ v : W,
            v = (eW.symm v) 0 • w0 + (eW.symm v) 1 • w1 + (eW.symm v) 2 • w2 := by
          intro v
          have hc : eW.symm v = (eW.symm v) 0 • ![1, 0, 0] + (eW.symm v) 1 • ![0, 1, 0] +
              (eW.symm v) 2 • ![0, 0, 1] := by ext i; fin_cases i <;> simp
          conv_lhs =>
            rw [← eW.apply_symm_apply v, hc, map_add, map_add, map_smul, map_smul, map_smul]
        rw [hdecomp x, hdecomp y]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hβ_alt w0, hβ_alt w1, hβ_alt w2, hβ_symm w1 w0, hβ_symm w2 w0, hβ_symm w2 w1,
          show β w0 w1 = 0 from hall0.1, show β w0 w2 = 0 from hall0.2.1,
          show β w1 w2 = 0 from hall0.2.2, mul_zero, add_zero, zero_smul]
      · right
        -- Radical vector `r = α12 • w0 + α02 • w1 + α01 • w2` is nonzero and `β r _ = 0`!
        let r : W := α12 • w0 + α02 • w1 + α01 • w2
        have hr_ne : r ≠ 0 := by
          intro hr0
          have hc : (![α12, α02, α01] : Fin 3 → ZMod 2) = 0 := by
            apply eW.injective; rw [map_zero]
            have hdec : (![α12, α02, α01] : Fin 3 → ZMod 2) =
                α12 • ![1, 0, 0] + α02 • ![0, 1, 0] + α01 • ![0, 0, 1] := by
              ext i; fin_cases i <;> simp
            rw [hdec, map_add, map_add, map_smul, map_smul, map_smul]; exact hr0
          apply hall0
          exact ⟨congr_fun hc 2, congr_fun hc 1, congr_fun hc 0⟩
        have hr_rad : ∀ y : W, β r y = 0 := by
          have hr0 : β r w0 = 0 := by
            simp only [r, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, hβ_alt w0, hβ_symm w1 w0, hβ_symm w2 w0, mul_zero, zero_add]
            change α02 * α01 + α01 * α02 = 0
            rw [mul_comm α01 α02]; exact zmod2_add_self_pc _
          have hr1 : β r w1 = 0 := by
            simp only [r, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, hβ_alt w1, hβ_symm w2 w1, mul_zero, add_zero]
            change α12 * α01 + α01 * α12 = 0
            rw [mul_comm α01 α12]; exact zmod2_add_self_pc _
          have hr2 : β r w2 = 0 := by
            simp only [r, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, hβ_alt w2, mul_zero, add_zero]
            change α12 * α02 + α02 * α12 = 0
            rw [mul_comm α02 α12]; exact zmod2_add_self_pc _
          intro y
          have hy : y = (eW.symm y) 0 • w0 + (eW.symm y) 1 • w1 + (eW.symm y) 2 • w2 := by
            have hc : eW.symm y = (eW.symm y) 0 • ![1, 0, 0] + (eW.symm y) 1 • ![0, 1, 0] +
                (eW.symm y) 2 • ![0, 0, 1] := by ext i; fin_cases i <;> simp
            conv_lhs =>
              rw [← eW.apply_symm_apply y, hc, map_add, map_add, map_smul, map_smul, map_smul]
          rw [hy, map_add, map_add, map_smul, map_smul, map_smul, hr0, hr1, hr2]
          simp
        -- Complement `W₂` of `span {r}` inside `W` has dim 2, basis `(v₁, v₂)` with `β v₁ v₂ = 1`
        let spR : Submodule (ZMod 2) W := Submodule.span (ZMod 2) {r}
        rcases Submodule.exists_isCompl spR with ⟨W₂, hRW₂⟩
        have hW₂_dim : Module.finrank (ZMod 2) W₂ = 2 := by
          have h1 := Submodule.finrank_add_eq_of_isCompl hRW₂
          rw [finrank_span_singleton hr_ne, hd3] at h1; omega
        let eW₂ : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] W₂ :=
          LinearEquiv.ofFinrankEq (Fin 2 → ZMod 2) W₂ (by simp [hW₂_dim])
        let v₁ : W := (eW₂ ![1, 0]).1
        let v₂ : W := (eW₂ ![0, 1]).1
        let φW' : (Fin 3 → ZMod 2) →ₗ[ZMod 2] W :=
          { toFun := fun d => d 0 • r + d 1 • v₁ + d 2 • v₂
            map_add' := fun a b => by simp [add_smul]; abel
            map_smul' := fun s a => by simp [smul_add, mul_smul] }
        have hφW'_inj : Function.Injective φW' := by
          rw [injective_iff_map_eq_zero]
          intro d hd
          have hselfW : ∀ x : W, x + x = 0 := fun x =>
            Subtype.ext (by ext i; exact zmod2_add_self_pc _)
          have hEq : d 0 • r = d 1 • v₁ + d 2 • v₂ := by
            have h0 : d 0 • r + d 1 • v₁ + d 2 • v₂ = 0 := hd
            calc d 0 • r = d 0 • r + ((d 1 • v₁ + d 2 • v₂) + (d 1 • v₁ + d 2 • v₂)) := by
                  rw [hselfW, add_zero]
              _ = (d 0 • r + d 1 • v₁ + d 2 • v₂) + (d 1 • v₁ + d 2 • v₂) := by abel
              _ = d 1 • v₁ + d 2 • v₂ := by rw [h0, zero_add]
          have hmem_inf : d 0 • r ∈ spR ⊓ W₂ :=
            ⟨Submodule.mem_span_singleton.mpr ⟨d 0, rfl⟩,
              hEq ▸ W₂.add_mem (W₂.smul_mem _ (eW₂ ![1, 0]).2) (W₂.smul_mem _ (eW₂ ![0, 1]).2)⟩
          rw [hRW₂.inf_eq_bot] at hmem_inf
          have hd0_zero : d 0 • r = 0 := hmem_inf
          have hd0 : d 0 = 0 := by
            rcases zmod2_cases_pc (d 0) with h | h
            · exact h
            · rw [h, one_smul] at hd0_zero; exact absurd hd0_zero hr_ne
          have h12_zero : d 1 • (eW₂ ![1, 0]) + d 2 • (eW₂ ![0, 1]) = 0 := Subtype.ext (by
            change d 1 • v₁ + d 2 • v₂ = 0; rw [← hEq, hd0_zero])
          have hc12 : (![d 1, d 2] : Fin 2 → ZMod 2) = 0 := by
            apply eW₂.injective; rw [map_zero]
            have hdec : (![d 1, d 2] : Fin 2 → ZMod 2) = d 1 • ![1, 0] + d 2 • ![0, 1] := by
              ext i; fin_cases i <;> simp
            rw [hdec, map_add, map_smul, map_smul]; exact h12_zero
          ext i; fin_cases i
          · exact hd0
          · exact congr_fun hc12 0
          · exact congr_fun hc12 1
        have hφW'_surj : Function.Surjective φW' := by
          rw [← LinearMap.range_eq_top]
          apply Submodule.eq_top_of_finrank_eq
          rw [(LinearEquiv.ofInjective φW' hφW'_inj).finrank_eq.symm]
          simp [hd3]
        let eW' : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] W :=
          LinearEquiv.ofBijective φW' ⟨hφW'_inj, hφW'_surj⟩
        have hβ12 : β v₁ v₂ = 1 := by
          rcases zmod2_cases_pc (β v₁ v₂) with h0 | h1
          · exfalso; apply hall0
            have hβ_all0 : ∀ x y : W, β x y = 0 := by
              intro x y
              have hx := (eW'.apply_symm_apply x).symm
              have hy := (eW'.apply_symm_apply y).symm
              change x = (eW'.symm x) 0 • r + (eW'.symm x) 1 • v₁ + (eW'.symm x) 2 • v₂ at hx
              change y = (eW'.symm y) 0 • r + (eW'.symm y) 1 • v₁ + (eW'.symm y) 2 • v₂ at hy
              rw [hx, hy]
              simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
                smul_eq_mul, hr_rad, hβ_alt v₁, hβ_alt v₂, hβ_symm v₁ r, hβ_symm v₂ r,
                hβ_symm v₂ v₁, h0, mul_zero, add_zero]
            exact ⟨hβ_all0 w0 w1, hβ_all0 w0 w2, hβ_all0 w1 w2⟩
          · exact h1
        -- Shear `Q` to vanish on `r, v₁, v₂`
        let Λ : W →ₗ[ZMod 2] H :=
          { toFun := fun w =>
              (eW'.symm w) 0 • Q r + (eW'.symm w) 1 • Q v₁ + (eW'.symm w) 2 • Q v₂
            map_add' := fun x y => by simp [add_smul]; abel
            map_smul' := fun s x => by simp [smul_add, mul_smul] }
        rcases shear_quadratic_normal_form hWH hg_form Λ with ⟨g', hAE', hg'⟩
        let Q' : W → H := fun w => Q w + Λ w
        have hQ'0 : Q' 0 = 0 := by simp [Q', hQ0]
        have hQ'r : Q' r = 0 := by
          have hr_c : eW'.symm r = ![1, 0, 0] := by
            apply eW'.injective; rw [eW'.apply_symm_apply]; change r = φW' ![1, 0, 0]; simp [φW']
          simp only [Q', Λ, LinearMap.coe_mk, AddHom.coe_mk, hr_c, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, one_smul, zero_smul, add_zero]
          exact hselfH _
        have hQ'v1 : Q' v₁ = 0 := by
          have hv1_c : eW'.symm v₁ = ![0, 1, 0] := by
            apply eW'.injective; rw [eW'.apply_symm_apply]; change v₁ = φW' ![0, 1, 0]; simp [φW']
          simp only [Q', Λ, LinearMap.coe_mk, AddHom.coe_mk, hv1_c, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, one_smul, zero_smul, zero_add, add_zero]
          exact hselfH _
        have hQ'v2 : Q' v₂ = 0 := by
          have hv2_c : eW'.symm v₂ = ![0, 0, 1] := by
            apply eW'.injective; rw [eW'.apply_symm_apply]; change v₂ = φW' ![0, 0, 1]; simp [φW']
          simp only [Q', Λ, LinearMap.coe_mk, AddHom.coe_mk, hv2_c, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, one_smul, zero_smul, zero_add]
          exact hselfH _
        have hQ'_add : ∀ x y : W, Q' (x + y) = Q' x + Q' y + B x y := fun x y => by
          simp only [Q', hQ_add x y, map_add]; abel
        have hQ'_formula : ∀ c₀ c₁ c₂ : ZMod 2,
            Q' (c₀ • r + c₁ • v₁ + c₂ • v₂) = (c₁ * c₂) • u := by
          intro c₀ c₁ c₂
          have hBr : ∀ y : W, B r y = 0 := fun y => by rw [hB_eq_β, hr_rad, zero_smul]
          have hBv12 : B v₁ v₂ = u := by rw [hB_eq_β, hβ12, one_smul]
          have hstep1 : Q' (c₀ • r + (c₁ • v₁ + c₂ • v₂)) = Q' (c₁ • v₁ + c₂ • v₂) := by
            rcases zmod2_cases_pc c₀ with rfl | rfl
            · simp
            · rw [one_smul, hQ'_add, hQ'r, hBr, zero_add, add_zero]
          rw [add_assoc, hstep1]
          rcases zmod2_cases_pc c₁ with rfl | rfl <;> rcases zmod2_cases_pc c₂ with rfl | rfl
          · simp [hQ'0]
          · simp [hQ'v2]
          · simp [hQ'v1]
          · rw [one_smul, one_smul, one_mul, one_smul, hQ'_add, hQ'v1, hQ'v2, hBv12, zero_add,
              zero_add]
        -- Build basis `E : (Fin 4 → ZMod 2) ≃ₗ (Fin 4 → ZMod 2)` via `(r, v₁, v₂, u)`
        let pWH := Submodule.prodEquivOfIsCompl W H hWH
        let φE : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
          { toFun := fun c => (c 0 • r + c 1 • v₁ + c 2 • v₂).1 + (c 3 • u).1
            map_add' := fun a b => by simp [add_smul]; abel
            map_smul' := fun s a => by simp [smul_add, mul_smul] }
        have hφE_inj : Function.Injective φE := by
          rw [injective_iff_map_eq_zero]
          intro c hc
          have hpair : pWH ((c 0 • r + c 1 • v₁ + c 2 • v₂), (c 3 • u)) = 0 := hc
          have h00 : ((c 0 • r + c 1 • v₁ + c 2 • v₂), (c 3 • u)) = (0, 0) :=
            pWH.injective (hpair.trans (map_zero pWH).symm)
          have hw0 : c 0 • r + c 1 • v₁ + c 2 • v₂ = 0 := congr_arg Prod.fst h00
          have hu0' : c 3 • u = 0 := congr_arg Prod.snd h00
          have hcW : (![c 0, c 1, c 2] : Fin 3 → ZMod 2) = 0 := hφW'_inj (by
            change c 0 • r + c 1 • v₁ + c 2 • v₂ = φW' 0
            rw [map_zero]; exact hw0)
          have hc3 : c 3 = 0 := by
            rcases zmod2_cases_pc (c 3) with h | h
            · exact h
            · rw [h, one_smul] at hu0'; exact absurd hu0' hu_ne
          ext i; fin_cases i
          · exact congr_fun hcW 0
          · exact congr_fun hcW 1
          · exact congr_fun hcW 2
          · exact hc3
        have hφE_surj : Function.Surjective φE := by
          rw [← LinearMap.range_eq_top]
          apply Submodule.eq_top_of_finrank_eq
          rw [(LinearEquiv.ofInjective φE hφE_inj).finrank_eq.symm]
        let E : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
          LinearEquiv.ofBijective φE ⟨hφE_inj, hφE_surj⟩
        have hAE_ccx := hbasis_ccx g' E (fun c => by
          let w : W := c 0 • r + c 1 • v₁ + c 2 • v₂
          let h : H := c 3 • u
          change g' (w.1 + h.1) = _
          rw [hg' w h]
          have hQw : Q' w = (c 1 * c 2) • u := hQ'_formula (c 0) (c 1) (c 2)
          change w.1 + h.1 + (Q' w).1 =
            ((Function.update c 3 (c 3 + c 1 * c 2)) 0 • r +
              (Function.update c 3 (c 3 + c 1 * c 2)) 1 • v₁ +
              (Function.update c 3 (c 3 + c 1 * c 2)) 2 • v₂).1 +
            ((Function.update c 3 (c 3 + c 1 * c 2)) 3 • u).1
          rw [hQw]
          simp only [w, h, Submodule.coe_add, Submodule.coe_smul_of_tower, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
            Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
            Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3), add_smul]
          abel)
        exact (affineEquiv_equivalence 4).trans hAE_g
          ((affineEquiv_equivalence 4).trans hAE' hAE_ccx)

end Papers.arxiv_2507_14370
