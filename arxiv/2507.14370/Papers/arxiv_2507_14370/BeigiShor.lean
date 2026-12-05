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

public import Papers.arxiv_2507_14370.SymplecticClifford
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Beigi–Shor Theorem, Section 4 Reductions, and Appendix B

This module proves:
- The **Beigi & Shor (2010)** theorem (`ch3_isGeneralizedSemiClifford`, cited at `main.tex:172`
  and Table 1): every $n$-qubit gate in $\mathcal{CH}_3$ is generalized semi-Clifford.
- Section 4 reductions (`Lem:easy1`, `Lem:easy2`, `Theorem` L188, `Corollary` L196,
  `Lemma \ref{piXd}`, and `Lemma \ref{noC3}` for $k \ge 3$ + `noC3_counterexample_k2`).
- Appendix B (`monomialCliffordGroup`, `MonomialCliffordEquiv`, and
  $P_1 \equiv_1 P_2 \iff P_1 \equiv_{1.5} P_2 \implies P_1 \equiv_2 P_2$).
-/

public section

namespace Papers.arxiv_2507_14370

open Matrix Cslib.BitString

private theorem zmod2_cases_bs (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide
private theorem zmod2_add_self_bs (c : ZMod 2) : c + c = 0 := by revert c; decide

private theorem finrank_submodule_map_of_injective_bs {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    (f : V →ₗ[ZMod 2] W) (hf : Function.Injective f) (L : Submodule (ZMod 2) V) :
    Module.finrank (ZMod 2) (L.map f) = Module.finrank (ZMod 2) L := by
  have hrange : LinearMap.range (f.domRestrict L) = L.map f := by
    ext y; simp [Submodule.mem_map]
  rw [← hrange]
  exact (LinearEquiv.ofInjective (f.domRestrict L)
    (fun x y h => Subtype.ext (hf h))).finrank_eq.symm

/-! ### Unconditional Proof of Beigi & Shor (2010): $\mathcal{CH}_3^n \subseteq \mathcal{GSC}^n$ -/

/-- **Beigi & Shor (2010) Theorem (cited at `main.tex:172` and Table 1)**:
Every $n$-qubit unitary gate in the third level of the Clifford hierarchy $\mathcal{CH}_3^n$
is generalized semi-Clifford. -/
theorem ch3_isGeneralizedSemiClifford {n : ℕ} {U : QubitUnitary n}
    (hU : U ∈ cliffordHierarchy n 3) :
    IsGeneralizedSemiClifford U := by
  -- Step 1: Conjugating Pauli basis generators by `U` gives `2n` commuting symplectic involutions
  let gens : Fin (n + n) → PauliVec n := fun idx =>
    Fin.addCases (fun i => (Pi.single i 1, 0)) (fun i => (0, Pi.single i 1)) idx
  have hconj_C : ∀ v : PauliVec n, U * pauliVecUnitary v * U⁻¹ ∈ cliffordGroup n := fun v =>
    (mem_cliffordGroup_iff _).mpr
      ((mem_cliffordHierarchy_succ_iff (by omega) U).mp hU _ (pauliVecUnitary_mem_pauliGroup v))
  let T : Fin (n + n) → (PauliVec n →ₗ[ZMod 2] PauliVec n) := fun idx =>
    cliffordSymp (hconj_C (gens idx))
  have hT_inv : ∀ idx, (T idx).comp (T idx) = LinearMap.id := by
    intro idx
    apply LinearMap.ext; intro v
    change cliffordSymp (hconj_C (gens idx)) (cliffordSymp (hconj_C (gens idx)) v) = v
    rw [← cliffordSymp_mul]
    let φ : ZMod 4 := if bitEquiv ((gens idx).1 ⬝ᵥ (gens idx).2) then 2 else 0
    have hsq : (U * pauliVecUnitary (gens idx) * U⁻¹) * (U * pauliVecUnitary (gens idx) * U⁻¹) =
        pauliPhaseUnitary n φ := by
      have h1 : (U * pauliVecUnitary (gens idx) * U⁻¹) * (U * pauliVecUnitary (gens idx) * U⁻¹) =
          U * (pauliVecUnitary (gens idx) * pauliVecUnitary (gens idx)) * U⁻¹ := by group
      rw [h1, pauliVecUnitary_mul]
      have h0 : gens idx + gens idx = 0 := by ext j <;> exact zmod2_add_self_bs _
      have hp0 : pauliVecUnitary (0 : PauliVec n) = 1 := by
        simp [pauliVecUnitary_eq, pauliStringUnitary_eq_mul, pauliXUnitary_zero, pauliZUnitary_zero]
      rw [h0, hp0, mul_one]
      calc U * pauliPhaseUnitary n φ * U⁻¹
          = (pauliPhaseUnitary n φ * U) * U⁻¹ := by rw [pauliPhaseUnitary_mul_comm]
        _ = pauliPhaseUnitary n φ := by rw [mul_assoc, mul_inv_cancel, mul_one]
    have hP : (U * pauliVecUnitary (gens idx) * U⁻¹) * (U * pauliVecUnitary (gens idx) * U⁻¹) ∈
        pauliGroup n := by rw [hsq]; exact pauliPhaseUnitary_mem_pauliGroup n φ
    exact cliffordSymp_pauli hP v
  have hT_comm : ∀ i j, (T i).comp (T j) = (T j).comp (T i) := by
    intro i j
    apply LinearMap.ext; intro v
    change cliffordSymp (hconj_C (gens i)) (cliffordSymp (hconj_C (gens j)) v) =
      cliffordSymp (hconj_C (gens j)) (cliffordSymp (hconj_C (gens i)) v)
    rw [← cliffordSymp_mul, ← cliffordSymp_mul]
    let φ : ZMod 4 := if bitEquiv (sympForm (gens i) (gens j)) then 2 else 0
    have hrel : (U * pauliVecUnitary (gens i) * U⁻¹) * (U * pauliVecUnitary (gens j) * U⁻¹) =
        pauliPhaseUnitary n φ *
          ((U * pauliVecUnitary (gens j) * U⁻¹) * (U * pauliVecUnitary (gens i) * U⁻¹)) := by
      calc (U * pauliVecUnitary (gens i) * U⁻¹) * (U * pauliVecUnitary (gens j) * U⁻¹)
          = U * (pauliVecUnitary (gens i) * pauliVecUnitary (gens j)) * U⁻¹ := by group
        _ = U * (pauliPhaseUnitary n φ * (pauliVecUnitary (gens j) * pauliVecUnitary (gens i))) *
              U⁻¹ := by rw [pauliVecUnitary_comm]
        _ = (U * pauliPhaseUnitary n φ) * (pauliVecUnitary (gens j) * pauliVecUnitary (gens i)) *
              U⁻¹ := by group
        _ = (pauliPhaseUnitary n φ * U) * (pauliVecUnitary (gens j) * pauliVecUnitary (gens i)) *
              U⁻¹ := by rw [pauliPhaseUnitary_mul_comm]
        _ = _ := by group
    have hphP := pauliPhaseUnitary_mem_pauliGroup n φ
    have hstep := cliffordSymp_mul (pauliGroup_le_cliffordGroup n hphP)
      ((cliffordGroup n).mul_mem (hconj_C (gens j)) (hconj_C (gens i))) v
    rw [cliffordSymp_pauli hphP] at hstep
    exact (cliffordSymp_congr _ _ hrel v).trans hstep
  -- Step 2: Find a `T`-invariant Lagrangian `L ≤ PauliVec n`
  have hdim : Module.finrank (ZMod 2) (PauliVec n) = 2 * n := by
    rw [Module.finrank_prod]; simp; omega
  rcases exists_invariant_lagrangian n (sympBilin n) hdim
      (fun v => by rw [sympBilin_apply]; exact sympForm_self v)
      (fun v hv => by
        rcases sympForm_nondegenerate hv with ⟨u, hu⟩
        exact ⟨u, by rw [sympBilin_apply]; exact hu⟩) T hT_inv hT_comm
      (fun idx v w => by
        rw [sympBilin_apply, sympBilin_apply]
        exact cliffordSymp_sympForm (hconj_C (gens idx)) v w) with
    ⟨L, hLdim, hLiso, hLinv_gens⟩
  -- Every `v : PauliVec n` is a sum of `gens`, so `cliffordSymp (hconj_C v)` preserves `L`
  have hLinv : ∀ v : PauliVec n, ∀ x ∈ L, cliffordSymp (hconj_C v) x ∈ L := by
    have hhom : ∀ v₁ v₂ : PauliVec n, ∀ x : PauliVec n,
        cliffordSymp (hconj_C (v₁ + v₂)) x =
          cliffordSymp (hconj_C v₁) (cliffordSymp (hconj_C v₂) x) := by
      intro v₁ v₂ x
      rw [← cliffordSymp_mul]
      let φ : ZMod 4 := if bitEquiv (v₂.1 ⬝ᵥ v₁.2) then 2 else 0
      have hrel : U * pauliVecUnitary (v₁ + v₂) * U⁻¹ =
          pauliPhaseUnitary n φ *
            ((U * pauliVecUnitary v₁ * U⁻¹) * (U * pauliVecUnitary v₂ * U⁻¹)) := by
        have hv12 : pauliVecUnitary (v₁ + v₂) =
            pauliPhaseUnitary n φ * (pauliVecUnitary v₁ * pauliVecUnitary v₂) := by
          rw [pauliVecUnitary_mul, ← mul_assoc, pauliPhaseUnitary_mul]
          have hz : φ + φ = 0 := by dsimp only [φ]; cases bitEquiv (v₂.1 ⬝ᵥ v₁.2) <;> decide
          rw [hz, pauliPhaseUnitary_zero, one_mul]
        rw [hv12]
        calc U * (pauliPhaseUnitary n φ * (pauliVecUnitary v₁ * pauliVecUnitary v₂)) * U⁻¹
            = (U * pauliPhaseUnitary n φ) * (pauliVecUnitary v₁ * pauliVecUnitary v₂) * U⁻¹ := by
                group
          _ = (pauliPhaseUnitary n φ * U) * (pauliVecUnitary v₁ * pauliVecUnitary v₂) * U⁻¹ := by
                rw [pauliPhaseUnitary_mul_comm]
          _ = _ := by group
      have hphP := pauliPhaseUnitary_mem_pauliGroup n φ
      have hstep := cliffordSymp_mul (pauliGroup_le_cliffordGroup n hphP)
        ((cliffordGroup n).mul_mem (hconj_C v₁) (hconj_C v₂)) x
      rw [cliffordSymp_pauli hphP] at hstep
      exact (cliffordSymp_congr _ _ hrel x).trans hstep
    intro v
    let fx : Fin n → PauliVec n := fun i =>
      if v.1 i = 0 then (0 : PauliVec n) else (Pi.single i 1, 0)
    let fz : Fin n → PauliVec n := fun i =>
      if v.2 i = 0 then (0 : PauliVec n) else (0, Pi.single i 1)
    have hdecomp : v = ∑ i : Fin n, fx i + ∑ i : Fin n, fz i := by
      ext j
      · simp only [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, fx, fz]
        have h1 : ∀ i : Fin n, (if v.1 i = 0 then (0 : PauliVec n) else (Pi.single i 1, 0)).1 j =
            if i = j then v.1 j else 0 := fun i => by
          by_cases hij : i = j
          · subst hij
            rcases zmod2_cases_bs (v.1 i) with hv0 | hv1
            · simp [hv0]
            · simp [hv1]
          · split_ifs <;> simp [Ne.symm hij]
        have h2 : ∀ i : Fin n,
            (if v.2 i = 0 then (0 : PauliVec n) else (0, Pi.single i 1)).1 j = 0 :=
          fun i => by split_ifs <;> rfl
        simp_rw [h1, h2]
        simp
      · simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, fx, fz]
        have h1 : ∀ i : Fin n,
            (if v.1 i = 0 then (0 : PauliVec n) else (Pi.single i 1, 0)).2 j = 0 :=
          fun i => by split_ifs <;> rfl
        have h2 : ∀ i : Fin n, (if v.2 i = 0 then (0 : PauliVec n) else (0, Pi.single i 1)).2 j =
            if i = j then v.2 j else 0 := fun i => by
          by_cases hij : i = j
          · subst hij
            rcases zmod2_cases_bs (v.2 i) with hv0 | hv1
            · simp [hv0]
            · simp [hv1]
          · split_ifs <;> simp [Ne.symm hij]
        simp_rw [h1, h2]
        simp
    have hpres_add : ∀ v₁ v₂ : PauliVec n,
        (∀ x ∈ L, cliffordSymp (hconj_C v₁) x ∈ L) →
        (∀ x ∈ L, cliffordSymp (hconj_C v₂) x ∈ L) →
        ∀ x ∈ L, cliffordSymp (hconj_C (v₁ + v₂)) x ∈ L := by
      intro v₁ v₂ h1 h2 x hx
      rw [hhom]; exact h1 _ (h2 x hx)
    have hpres_zero : ∀ x ∈ L, cliffordSymp (hconj_C 0) x ∈ L := by
      intro x hx
      have h0 : U * pauliVecUnitary (0 : PauliVec n) * U⁻¹ = 1 := by
        have hp0 : pauliVecUnitary (0 : PauliVec n) = 1 := by
          simp [pauliVecUnitary_eq, pauliStringUnitary_eq_mul, pauliXUnitary_zero,
            pauliZUnitary_zero]
        rw [hp0, mul_one, mul_inv_cancel]
      rw [cliffordSymp_congr _ (cliffordGroup n).one_mem h0 x, cliffordSymp_one]
      exact hx
    have hpres_sum : ∀ (s : Finset (Fin n)) (f : Fin n → PauliVec n),
        (∀ i ∈ s, ∀ x ∈ L, cliffordSymp (hconj_C (f i)) x ∈ L) →
        ∀ x ∈ L, cliffordSymp (hconj_C (∑ i ∈ s, f i)) x ∈ L := by
      intro s f hf
      induction s using Finset.induction with
      | empty => simpa using hpres_zero
      | insert a s ha ihs =>
        intro x hx
        rw [cliffordSymp_congr (hconj_C (∑ i ∈ insert a s, f i))
          (hconj_C (f a + ∑ i ∈ s, f i)) (by rw [Finset.sum_insert ha]) x]
        exact hpres_add _ _ (hf a (Finset.mem_insert_self a s))
          (ihs fun i hi => hf i (Finset.mem_insert_of_mem hi)) x hx
    have hpres_x : ∀ x ∈ L, cliffordSymp (hconj_C (∑ i : Fin n, fx i)) x ∈ L :=
      hpres_sum Finset.univ fx fun i _ x hx => by
        by_cases h0 : v.1 i = 0
        · have hfx : fx i = 0 := by simp [fx, h0]
          rw [cliffordSymp_congr (hconj_C (fx i)) (hconj_C 0) (by rw [hfx]) x]
          exact hpres_zero x hx
        · have hfx : fx i = gens (Fin.castAdd n i) := by
            simp only [fx, h0, ↓reduceIte, gens, Fin.addCases_left]
          rw [cliffordSymp_congr (hconj_C (fx i)) (hconj_C (gens (Fin.castAdd n i)))
            (by rw [hfx]) x]
          exact hLinv_gens (Fin.castAdd n i) x hx
    have hpres_z : ∀ x ∈ L, cliffordSymp (hconj_C (∑ i : Fin n, fz i)) x ∈ L :=
      hpres_sum Finset.univ fz fun i _ x hx => by
        by_cases h0 : v.2 i = 0
        · have hfz : fz i = 0 := by simp [fz, h0]
          rw [cliffordSymp_congr (hconj_C (fz i)) (hconj_C 0) (by rw [hfz]) x]
          exact hpres_zero x hx
        · have hfz : fz i = gens (Fin.natAdd n i) := by
            simp only [fz, h0, ↓reduceIte, gens, Fin.addCases_right]
          rw [cliffordSymp_congr (hconj_C (fz i)) (hconj_C (gens (Fin.natAdd n i)))
            (by rw [hfz]) x]
          exact hLinv_gens (Fin.natAdd n i) x hx
    intro x hx
    rw [cliffordSymp_congr (hconj_C v)
      (hconj_C (∑ i : Fin n, fx i + ∑ i : Fin n, fz i))
      (by rw [← hdecomp]) x]
    exact hpres_add _ _ hpres_x hpres_z x hx
  -- Step 3: Map `L` to the standard `Z`-Lagrangian via a left Clifford `C_L`
  rcases exists_clifford_lagrangian_to_pauliZ L hLdim
      (fun x hx y hy => by rw [← sympBilin_apply]; exact hLiso x hx y hy) with
    ⟨C_L, hC_L, hC_L_Z⟩
  let W : QubitUnitary n := C_L * U
  have hW_conj_C : ∀ v : PauliVec n, W * pauliVecUnitary v * W⁻¹ ∈ cliffordGroup n := by
    intro v
    have heq : W * pauliVecUnitary v * W⁻¹ = C_L * (U * pauliVecUnitary v * U⁻¹) * C_L⁻¹ := by
      simp only [W]; group
    rw [heq]
    exact (cliffordGroup n).mul_mem ((cliffordGroup n).mul_mem hC_L (hconj_C v))
      ((cliffordGroup n).inv_mem hC_L)
  have hZ_eq_map : ∀ b : Fin n → ZMod 2, ∃ x ∈ L, cliffordSymp hC_L x = (0, b) := by
    let Zsub : Submodule (ZMod 2) (PauliVec n) :=
      { carrier := { v | v.1 = 0 }
        add_mem' := fun {a b} hx hy => by
          change a.1 + b.1 = 0
          rw [show a.1 = 0 from hx, show b.1 = 0 from hy, add_zero]
        zero_mem' := rfl
        smul_mem' := fun r x hx => by
          change r • x.1 = 0
          rw [show x.1 = 0 from hx, smul_zero] }
    have hmap_le : L.map (cliffordSymp hC_L) ≤ Zsub := by
      rintro _ ⟨x, hx, rfl⟩; exact hC_L_Z x hx
    have hZ_dim : Module.finrank (ZMod 2) Zsub = n := by
      let eZ : (Fin n → ZMod 2) ≃ₗ[ZMod 2] Zsub :=
        { toFun := fun b => ⟨(0, b), rfl⟩
          invFun := fun v => v.1.2
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨a, b⟩, ha⟩ => Subtype.ext (Prod.ext ha.symm rfl)
          map_add' := fun _ _ => Subtype.ext (by simp)
          map_smul' := fun _ _ => Subtype.ext (by simp) }
      rw [← eZ.finrank_eq]; simp
    have hmap_eq : L.map (cliffordSymp hC_L) = Zsub :=
      Submodule.eq_of_le_of_finrank_eq hmap_le
        (by
          rw [finrank_submodule_map_of_injective_bs _ (cliffordSymp_injective hC_L),
            hLdim, hZ_dim])
    intro b
    have hmem : ((0, b) : PauliVec n) ∈ L.map (cliffordSymp hC_L) := by rw [hmap_eq]; rfl
    exact Submodule.mem_map.mp hmem
  -- Step 4: Every `W * P_v * W⁻¹` normalizes `Z`-Paulis, hence is monomial `P_{τ v} * D_v`
  have hW_monom : ∀ v : PauliVec n,
      ∃ (τv : Equiv.Perm (Fin n → Bool)) (Dv : QubitUnitary n),
        IsDiagonal Dv ∧ W * pauliVecUnitary v * W⁻¹ = permUnitaryHom n τv * Dv := by
    intro v
    apply exists_perm_mul_diag_of_conj_pauliZ_isDiagonal
    intro b
    rcases hZ_eq_map (boolToZMod2Vec b) with ⟨x, hxL, hxC⟩
    have hsym : cliffordSymp (hW_conj_C v) (0, boolToZMod2Vec b) =
        cliffordSymp hC_L (cliffordSymp (hconj_C v) x) := by
      have heq : W * pauliVecUnitary v * W⁻¹ = C_L * (U * pauliVecUnitary v * U⁻¹) * C_L⁻¹ := by
        simp only [W]; group
      rw [cliffordSymp_congr _ ((cliffordGroup n).mul_mem
          ((cliffordGroup n).mul_mem hC_L (hconj_C v)) ((cliffordGroup n).inv_mem hC_L)) heq,
        cliffordSymp_mul ((cliffordGroup n).mul_mem hC_L (hconj_C v))
          ((cliffordGroup n).inv_mem hC_L),
        cliffordSymp_mul hC_L (hconj_C v)]
      have hinvx : cliffordSymp ((cliffordGroup n).inv_mem hC_L) (0, boolToZMod2Vec b) = x := by
        rw [← hxC, ← cliffordSymp_mul,
          cliffordSymp_congr _ (cliffordGroup n).one_mem (inv_mul_cancel C_L) x, cliffordSymp_one]
      rw [hinvx]
    have ha0 : (cliffordSymp (hW_conj_C v) (0, boolToZMod2Vec b)).1 = 0 := by
      rw [hsym]; exact hC_L_Z _ (hLinv v x hxL)
    rcases cliffordSympFun_spec (hW_conj_C v) (0, boolToZMod2Vec b) with ⟨r, hr⟩
    have hpZ : pauliVecUnitary (0, boolToZMod2Vec b) = pauliZUnitary b := by
      simp [pauliVecUnitary_eq, pauliStringUnitary_eq_mul, pauliXUnitary_zero]
    rw [hpZ] at hr
    rw [hr, pauliVecUnitary_eq,
      show (cliffordSympFun (hW_conj_C v) (0, boolToZMod2Vec b)).1 = 0 from by
        rw [← cliffordSymp_apply]; exact ha0,
      map_zero, pauliStringUnitary_eq_mul, pauliXUnitary_zero, one_mul]
    exact (pauliPhaseUnitary_isDiagonal n r).mul (pauliZUnitary_isDiagonal _)
  let τ : PauliVec n → Equiv.Perm (Fin n → Bool) := fun v => (hW_monom v).choose
  let Dv : PauliVec n → QubitUnitary n := fun v => (hW_monom v).choose_spec.choose
  have hDv_diag : ∀ v, IsDiagonal (Dv v) := fun v => (hW_monom v).choose_spec.choose_spec.1
  have hW_eq : ∀ v, W * pauliVecUnitary v * W⁻¹ = permUnitaryHom n (τ v) * Dv v :=
    fun v => (hW_monom v).choose_spec.choose_spec.2
  have hτ_add : ∀ v w : PauliVec n, τ (v + w) = τ v * τ w := by
    intro v w
    let φ : ZMod 4 := if bitEquiv (w.1 ⬝ᵥ v.2) then 2 else 0
    have hmul : W * pauliVecUnitary (v + w) * W⁻¹ =
        permUnitaryHom n (τ v * τ w) *
          (pauliPhaseUnitary n φ *
            ((permUnitaryHom n (τ w))⁻¹ * Dv v * permUnitaryHom n (τ w) * Dv w)) := by
      have hv12 : pauliVecUnitary (v + w) =
          pauliPhaseUnitary n φ * (pauliVecUnitary v * pauliVecUnitary w) := by
        rw [pauliVecUnitary_mul, ← mul_assoc, pauliPhaseUnitary_mul]
        have hz : φ + φ = 0 := by dsimp only [φ]; cases bitEquiv (w.1 ⬝ᵥ v.2) <;> decide
        rw [hz, pauliPhaseUnitary_zero, one_mul]
      rw [hv12]
      calc W * (pauliPhaseUnitary n φ * (pauliVecUnitary v * pauliVecUnitary w)) * W⁻¹
          = (W * pauliPhaseUnitary n φ) * (pauliVecUnitary v * pauliVecUnitary w) * W⁻¹ := by group
        _ = (pauliPhaseUnitary n φ * W) * (pauliVecUnitary v * pauliVecUnitary w) * W⁻¹ := by
              rw [pauliPhaseUnitary_mul_comm]
        _ = pauliPhaseUnitary n φ *
              ((W * pauliVecUnitary v * W⁻¹) * (W * pauliVecUnitary w * W⁻¹)) := by group
        _ = pauliPhaseUnitary n φ *
              ((permUnitaryHom n (τ v) * Dv v) * (permUnitaryHom n (τ w) * Dv w)) := by
              rw [hW_eq v, hW_eq w]
        _ = (pauliPhaseUnitary n φ * permUnitaryHom n (τ v * τ w)) *
              ((permUnitaryHom n (τ w))⁻¹ * Dv v * permUnitaryHom n (τ w) * Dv w) := by
              rw [map_mul]; group
        _ = (permUnitaryHom n (τ v * τ w) * pauliPhaseUnitary n φ) *
              ((permUnitaryHom n (τ w))⁻¹ * Dv v * permUnitaryHom n (τ w) * Dv w) := by
              rw [← pauliPhaseUnitary_mul_comm]
        _ = _ := by group
    have hdiag_rhs : IsDiagonal (pauliPhaseUnitary n φ *
        ((permUnitaryHom n (τ w))⁻¹ * Dv v * permUnitaryHom n (τ w) * Dv w)) := by
      have hc : (permUnitaryHom n (τ w))⁻¹ * Dv v * permUnitaryHom n (τ w) =
          permUnitaryHom n (τ w)⁻¹ * Dv v * (permUnitaryHom n (τ w)⁻¹)⁻¹ := by
        rw [map_inv, inv_inv]
      rw [hc]
      exact (pauliPhaseUnitary_isDiagonal n _).mul (((hDv_diag v).conj_perm _).mul (hDv_diag w))
    rw [hW_eq (v + w)] at hmul
    exact ((perm_mul_diag_eq_iff (hDv_diag (v + w)) hdiag_rhs).mp hmul).1
  have hτ_zero : τ 0 = 1 := by
    have h0 : W * pauliVecUnitary (0 : PauliVec n) * W⁻¹ = permUnitaryHom n 1 * 1 := by
      have hp0 : pauliVecUnitary (0 : PauliVec n) = 1 := by
        simp [pauliVecUnitary_eq, pauliStringUnitary_eq_mul, pauliXUnitary_zero, pauliZUnitary_zero]
      rw [hp0, mul_one, mul_inv_cancel, map_one, mul_one]
    rw [hW_eq 0] at h0
    exact ((perm_mul_diag_eq_iff (hDv_diag 0) (isDiagonal_one n)).mp h0).1
  -- Step 5: Stabilizer `S₀ = {v | τ v 0 = 0}` is a Lagrangian and equals `ker τ`!
  let S₀ : Submodule (ZMod 2) (PauliVec n) :=
    { carrier := { v | τ v 0 = 0 }
      zero_mem' := by simp [hτ_zero]
      add_mem' := fun {v w} hv hw => by
        change τ (v + w) 0 = 0
        rw [hτ_add, Equiv.Perm.mul_apply, hw, hv]
      smul_mem' := fun r v hv => by
        rcases zmod2_cases_bs r with rfl | rfl
        · simp [hτ_zero]
        · simpa using hv }
  have hS₀_iso : ∀ v ∈ S₀, ∀ w ∈ S₀, sympForm v w = 0 := by
    intro v hv w hw
    have hinv0 : ∀ u : PauliVec n, u ∈ S₀ → (τ u)⁻¹ 0 = 0 := fun u hu => by
      have h := congr_arg (fun z => (τ u)⁻¹ z) (show τ u 0 = 0 from hu)
      simpa [Equiv.Perm.inv_def] using h.symm
    have hentry : ∀ u : PauliVec n, u ∈ S₀ →
        ∀ y : Fin n → Bool, (W * pauliVecUnitary u * W⁻¹).1 y 0 =
          if y = 0 then diagEntry (Dv u) 0 else 0 := by
      intro u hu y
      rw [hW_eq u, unitary_mul_val, permUnitaryHom_mul_apply, (hDv_diag u).val_eq_diagonal,
        Matrix.diagonal_apply]
      by_cases hy : y = 0
      · subst hy; simp [hinv0 u hu]
      · have hne : (τ u)⁻¹ y ≠ 0 := fun h => hy (by
          have := congr_arg (τ u) h
          simpa [Equiv.Perm.inv_def, show τ u 0 = 0 from hu] using this)
        rw [ite_eq_right hy, ite_eq_right hne]
    have hentry_row : ∀ u : PauliVec n, u ∈ S₀ →
        ∀ x : Fin n → Bool, (W * pauliVecUnitary u * W⁻¹).1 0 x =
          if x = 0 then diagEntry (Dv u) 0 else 0 := by
      intro u hu x
      rw [hW_eq u, unitary_mul_val, permUnitaryHom_mul_apply, (hDv_diag u).val_eq_diagonal,
        Matrix.diagonal_apply, hinv0 u hu]
      by_cases hx : x = 0
      · subst hx; simp
      · simp [hx, Ne.symm hx]
    have h00_vw : ((W * pauliVecUnitary v * W⁻¹) * (W * pauliVecUnitary w * W⁻¹)).1 0 0 =
        diagEntry (Dv v) 0 * diagEntry (Dv w) 0 := by
      rw [unitary_mul_val, Matrix.mul_apply, Finset.sum_eq_single 0]
      · rw [hentry_row v hv 0, hentry w hw 0]; simp
      · intro z _ hz; rw [hentry_row v hv z, ite_eq_right hz, zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have h00_wv : ((W * pauliVecUnitary w * W⁻¹) * (W * pauliVecUnitary v * W⁻¹)).1 0 0 =
        diagEntry (Dv w) 0 * diagEntry (Dv v) 0 := by
      rw [unitary_mul_val, Matrix.mul_apply, Finset.sum_eq_single 0]
      · rw [hentry_row w hw 0, hentry v hv 0]; simp
      · intro z _ hz; rw [hentry_row w hw z, ite_eq_right hz, zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    let φ : ZMod 4 := if bitEquiv (sympForm v w) then 2 else 0
    have hrel : (W * pauliVecUnitary v * W⁻¹) * (W * pauliVecUnitary w * W⁻¹) =
        pauliPhaseUnitary n φ *
          ((W * pauliVecUnitary w * W⁻¹) * (W * pauliVecUnitary v * W⁻¹)) := by
      calc (W * pauliVecUnitary v * W⁻¹) * (W * pauliVecUnitary w * W⁻¹)
          = W * (pauliVecUnitary v * pauliVecUnitary w) * W⁻¹ := by group
        _ = W * (pauliPhaseUnitary n φ * (pauliVecUnitary w * pauliVecUnitary v)) * W⁻¹ := by
              rw [pauliVecUnitary_comm]
        _ = (W * pauliPhaseUnitary n φ) * (pauliVecUnitary w * pauliVecUnitary v) * W⁻¹ := by group
        _ = (pauliPhaseUnitary n φ * W) * (pauliVecUnitary w * pauliVecUnitary v) * W⁻¹ := by
              rw [pauliPhaseUnitary_mul_comm]
        _ = _ := by group
    have h00 := congr_arg (fun M : QubitUnitary n => M.1 0 0) hrel
    rw [h00_vw, unitary_mul_val, pauliPhaseUnitary_val, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul, h00_wv, mul_comm (diagEntry (Dv w) 0)] at h00
    have hne : diagEntry (Dv v) 0 * diagEntry (Dv w) 0 ≠ 0 :=
      mul_ne_zero ((hDv_diag v).diagEntry_ne_zero 0) ((hDv_diag w).diagEntry_ne_zero 0)
    have hI1 : Complex.I ^ φ.val = 1 :=
      mul_right_cancel₀ hne (by simpa [one_mul] using h00.symm)
    apply bitEquiv.injective
    dsimp only [φ] at hI1
    cases hb : bitEquiv (sympForm v w)
    · rfl
    · simp only [hb, ↓reduceIte] at hI1
      have hI2 : Complex.I ^ (2 : ZMod 4).val = -1 := by
        change Complex.I ^ 2 = -1; exact Complex.I_sq
      rw [hI2] at hI1
      simp only [Complex.ext_iff, Complex.neg_re, Complex.one_re] at hI1
      norm_num at hI1
  have hS₀_le_n : Module.finrank (ZMod 2) S₀ ≤ n := by
    let φ : PauliVec n →ₗ[ZMod 2] (S₀ →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun v => (sympBilin n v).comp S₀.subtype
        map_add' := fun v₁ v₂ => LinearMap.ext fun x => by simp
        map_smul' := fun r v => LinearMap.ext fun x => by simp }
    have hker_le : S₀ ≤ LinearMap.ker φ := by
      intro v hv; rw [LinearMap.mem_ker]
      exact LinearMap.ext fun x => by
        change sympBilin n v x.1 = 0
        rw [sympBilin_apply]
        exact hS₀_iso v hv x.1 x.2
    have hsurj : Function.Surjective φ := by
      -- Since `sympBilin n` is nondegenerate, `PauliVec n →ₗ (PauliVec n →ₗ ZMod 2)` is bijective
      let ψ : PauliVec n →ₗ[ZMod 2] (PauliVec n →ₗ[ZMod 2] ZMod 2) := sympBilin n
      have hψ_inj : Function.Injective ψ := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        by_contra hne
        rcases sympForm_nondegenerate hne with ⟨u, hu⟩
        have := LinearMap.congr_fun hv u
        change sympBilin n v u = 0 at this
        rw [sympBilin_apply, hu] at this; exact one_ne_zero this
      have hψ_surj : Function.Surjective ψ := by
        rw [← LinearMap.range_eq_top]
        apply Submodule.eq_top_of_finrank_eq
        rw [(LinearEquiv.ofInjective ψ hψ_inj).finrank_eq.symm, Subspace.dual_finrank_eq]
      intro f
      rcases Submodule.exists_isCompl S₀ with ⟨U, hU⟩
      let p := Submodule.prodEquivOfIsCompl S₀ U hU
      let g : PauliVec n →ₗ[ZMod 2] ZMod 2 :=
        f.comp ((LinearMap.fst (ZMod 2) S₀ U).comp p.symm.toLinearMap)
      rcases hψ_surj g with ⟨v, hv⟩
      refine ⟨v, ?_⟩
      apply LinearMap.ext; intro x
      have hsym : p.symm x.1 = (x, 0) :=
        Submodule.prodEquivOfIsCompl_symm_apply_left S₀ U hU x
      have := LinearMap.congr_fun hv x.1
      simpa [φ, g, hsym] using this
    have hnull := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hdim] at hnull
    have hle := Submodule.finrank_mono hker_le
    omega
  -- Orbit map `PauliVec n ⧸ S₀ → (Fin n → Bool)` is injective!
  let ev : (PauliVec n ⧸ S₀) → (Fin n → Bool) :=
    Quotient.lift (fun v => τ v 0) (fun v w hvw => by
      have hmem : v - w ∈ S₀ := (Submodule.quotientRel_def S₀).mp hvw
      have hadd : v + w ∈ S₀ := by
        have hneg : -w = w := by
          ext j <;> exact (add_eq_zero_iff_eq_neg.mp (zmod2_add_self_bs _)).symm
        simpa [sub_eq_add_neg, hneg] using hmem
      have htw : τ (v + w) 0 = 0 := hadd
      rw [hτ_add, Equiv.Perm.mul_apply] at htw
      have hsq : τ v * τ v = 1 := by
        rw [← hτ_add, show v + v = 0 from by ext j <;> exact zmod2_add_self_bs _, hτ_zero]
      have h1 := congr_arg (τ v) htw
      have h2 : τ v (τ v (τ w 0)) = τ w 0 := by
        change (τ v * τ v) (τ w 0) = τ w 0; rw [hsq]; rfl
      rw [h2] at h1
      exact h1.symm)
  have hev_inj : Function.Injective ev := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun v w h => ?_) hq
    change Submodule.Quotient.mk v = Submodule.Quotient.mk w
    rw [Submodule.Quotient.eq]
    have hneg : -w = w := by ext j <;> exact (add_eq_zero_iff_eq_neg.mp (zmod2_add_self_bs _)).symm
    rw [sub_eq_add_neg, hneg]
    change τ (v + w) 0 = 0
    have hsq : τ v * τ v = 1 := by
      rw [← hτ_add, show v + v = 0 from by ext j <;> exact zmod2_add_self_bs _, hτ_zero]
    have h' : τ v 0 = τ w 0 := h
    rw [hτ_add, Equiv.Perm.mul_apply, ← h']
    change (τ v * τ v) 0 = 0; rw [hsq]; rfl
  have hcard_le : Fintype.card (PauliVec n ⧸ S₀) ≤ Fintype.card (Fin n → Bool) :=
    Fintype.card_le_of_injective ev hev_inj
  have hcard_bool : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hcard_q :
      Fintype.card (PauliVec n ⧸ S₀) = 2 ^ Module.finrank (ZMod 2) (PauliVec n ⧸ S₀) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hq_le : Module.finrank (ZMod 2) (PauliVec n ⧸ S₀) ≤ n := by
    rw [hcard_q, hcard_bool] at hcard_le
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard_le
  have hS₀_dim : Module.finrank (ZMod 2) S₀ = n := by
    have hsum := Submodule.finrank_quotient_add_finrank S₀
    rw [hdim] at hsum
    omega
  have hq_dim : Module.finrank (ZMod 2) (PauliVec n ⧸ S₀) = n := by
    have hsum := Submodule.finrank_quotient_add_finrank S₀
    rw [hdim, hS₀_dim] at hsum
    omega
  have hev_surj : Function.Surjective ev :=
    (Fintype.bijective_iff_injective_and_card ev).mpr
      ⟨hev_inj, by rw [hcard_q, hq_dim, hcard_bool]⟩ |>.2
  have hS₀_ker : ∀ v ∈ S₀, τ v = 1 := by
    intro v hv
    apply Equiv.ext; intro x
    rcases hev_surj x with ⟨q, hq⟩
    rcases Quotient.exists_rep q with ⟨w, rfl⟩
    have hwx : τ w 0 = x := hq
    rw [← hwx]
    change (τ v * τ w) 0 = τ w 0
    rw [← hτ_add, add_comm v w, hτ_add, Equiv.Perm.mul_apply, show τ v 0 = 0 from hv]
  -- Step 6: Map `S₀` to `Z`-Paulis via right Clifford `C_R`; then `W * C_R⁻¹` is monomial!
  rcases exists_clifford_lagrangian_to_pauliZ S₀ hS₀_dim hS₀_iso with ⟨C_R, hC_R, hC_R_Z⟩
  have hS₀_eq : ∀ b : Fin n → ZMod 2,
      cliffordSymp ((cliffordGroup n).inv_mem hC_R) (0, b) ∈ S₀ := by
    let Zsub : Submodule (ZMod 2) (PauliVec n) :=
      { carrier := { v | v.1 = 0 }
        add_mem' := fun {a b} hx hy => by
          change a.1 + b.1 = 0
          rw [show a.1 = 0 from hx, show b.1 = 0 from hy, add_zero]
        zero_mem' := rfl
        smul_mem' := fun r x hx => by
          change r • x.1 = 0
          rw [show x.1 = 0 from hx, smul_zero] }
    have hmap_le : S₀.map (cliffordSymp hC_R) ≤ Zsub := by
      rintro _ ⟨x, hx, rfl⟩; exact hC_R_Z x hx
    have hZ_dim : Module.finrank (ZMod 2) Zsub = n := by
      let eZ : (Fin n → ZMod 2) ≃ₗ[ZMod 2] Zsub :=
        { toFun := fun b => ⟨(0, b), rfl⟩
          invFun := fun v => v.1.2
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨a, b⟩, ha⟩ => Subtype.ext (Prod.ext ha.symm rfl)
          map_add' := fun _ _ => Subtype.ext (by simp)
          map_smul' := fun _ _ => Subtype.ext (by simp) }
      rw [← eZ.finrank_eq]; simp
    have hmap_eq : S₀.map (cliffordSymp hC_R) = Zsub :=
      Submodule.eq_of_le_of_finrank_eq hmap_le
        (by
          rw [finrank_submodule_map_of_injective_bs _ (cliffordSymp_injective hC_R),
            hS₀_dim, hZ_dim])
    intro b
    have hmem : ((0, b) : PauliVec n) ∈ S₀.map (cliffordSymp hC_R) := by rw [hmap_eq]; rfl
    rcases Submodule.mem_map.mp hmem with ⟨x, hxS₀, hxb⟩
    rw [← hxb, ← cliffordSymp_mul,
      cliffordSymp_congr _ (cliffordGroup n).one_mem (inv_mul_cancel C_R) x, cliffordSymp_one]
    exact hxS₀
  let V : QubitUnitary n := W * C_R⁻¹
  have hV_diag : ∀ b : Fin n → Bool, IsDiagonal (V * pauliZUnitary b * V⁻¹) := by
    intro b
    have hpZ : pauliZUnitary b = pauliVecUnitary (0, boolToZMod2Vec b) := by
      simp [pauliVecUnitary_eq, pauliStringUnitary_eq_mul, pauliXUnitary_zero]
    rcases cliffordSympFun_spec ((cliffordGroup n).inv_mem hC_R) (0, boolToZMod2Vec b) with ⟨r, hr⟩
    have hvS₀ : cliffordSympFun ((cliffordGroup n).inv_mem hC_R) (0, boolToZMod2Vec b) ∈ S₀ := by
      rw [← cliffordSymp_apply]
      exact hS₀_eq (boolToZMod2Vec b)
    have hstep : V * pauliZUnitary b * V⁻¹ =
        pauliPhaseUnitary n r *
          Dv (cliffordSympFun ((cliffordGroup n).inv_mem hC_R) (0, boolToZMod2Vec b)) := by
      calc V * pauliZUnitary b * V⁻¹
          = W * (C_R⁻¹ * pauliVecUnitary (0, boolToZMod2Vec b) * (C_R⁻¹)⁻¹) * W⁻¹ := by
              simp only [V, hpZ]; group
        _ = W * (pauliPhaseUnitary n r * pauliVecUnitary
              (cliffordSympFun ((cliffordGroup n).inv_mem hC_R) (0, boolToZMod2Vec b))) * W⁻¹ := by
              rw [hr]
        _ = (W * pauliPhaseUnitary n r) * pauliVecUnitary
              (cliffordSympFun ((cliffordGroup n).inv_mem hC_R) (0, boolToZMod2Vec b)) * W⁻¹ := by
              group
        _ = (pauliPhaseUnitary n r * W) * pauliVecUnitary
              (cliffordSympFun ((cliffordGroup n).inv_mem hC_R) (0, boolToZMod2Vec b)) * W⁻¹ := by
              rw [pauliPhaseUnitary_mul_comm]
        _ = pauliPhaseUnitary n r * (W * pauliVecUnitary
              (cliffordSympFun ((cliffordGroup n).inv_mem hC_R) (0, boolToZMod2Vec b)) * W⁻¹) := by
              group
        _ = pauliPhaseUnitary n r *
              (permUnitaryHom n (τ _) * Dv _) := by rw [hW_eq]
        _ = _ := by rw [hS₀_ker _ hvS₀, map_one, one_mul]
    rw [hstep]
    exact (pauliPhaseUnitary_isDiagonal n r).mul (hDv_diag _)
  rcases exists_perm_mul_diag_of_conj_pauliZ_isDiagonal V hV_diag with ⟨σ, D, hD, hVeq⟩
  rw [isGeneralizedSemiClifford_iff]
  refine ⟨C_L⁻¹, (cliffordGroup n).inv_mem hC_L, C_R, hC_R, σ, D,
    (mem_diagSubgroup_iff D).mpr hD, ?_⟩
  have hUV : U = C_L⁻¹ * V * C_R := by simp only [V, W]; group
  rw [hUV, hVeq]; group

/-! ### Section 4 Reduction Lemmas (`main.tex:178–280`) -/

/-- Equivalence relation on diagonal gates defined by multiplication by a diagonal Clifford gate
(`Lemma \ref{Lem:easy1}`, main.tex:178). -/
def DiagCliffordEquiv {n : ℕ} (D₁ D₂ : QubitUnitary n) : Prop :=
  ∃ D_C ∈ diagSubgroup n ⊓ cliffordGroup n, D₁ = D₂ * D_C

theorem diagCliffordEquiv_iff {n : ℕ} (D₁ D₂ : QubitUnitary n) :
    DiagCliffordEquiv D₁ D₂ ↔ ∃ D_C ∈ diagSubgroup n ⊓ cliffordGroup n, D₁ = D₂ * D_C :=
  Iff.rfl

/-- **Lemma `Lem:easy1` (main.tex:178)**: Diagonal-Clifford equivalence is an equivalence relation,
partitioning the diagonal gates in $\mathcal{CH}_k$ into equivalence classes. -/
theorem diagCliffordEquiv_equivalence (n : ℕ) : Equivalence (@DiagCliffordEquiv n) := by
  refine ⟨fun D => ⟨1, (diagSubgroup n ⊓ cliffordGroup n).one_mem, (mul_one D).symm⟩, ?_, ?_⟩
  · rintro D₁ D₂ ⟨D_C, hDC, rfl⟩
    exact ⟨D_C⁻¹, (diagSubgroup n ⊓ cliffordGroup n).inv_mem hDC, by group⟩
  · rintro D₁ D₂ D₃ ⟨D₁₂, h12, rfl⟩ ⟨D₂₃, h23, rfl⟩
    exact ⟨D₂₃ * D₁₂, (diagSubgroup n ⊓ cliffordGroup n).mul_mem h23 h12, by group⟩

/-- Setoid on diagonal gates in $\mathcal{CH}_k$ induced by `DiagCliffordEquiv` (`Lemma Lem:easy1`).
-/
def diagCliffordEquivSetoid (n k : ℕ) :
    Setoid { D : QubitUnitary n // IsDiagonal D ∧ D ∈ cliffordHierarchy n k } where
  r D₁ D₂ := DiagCliffordEquiv D₁.1 D₂.1
  iseqv := ⟨fun D => (diagCliffordEquiv_equivalence n).refl D.1,
    fun h => (diagCliffordEquiv_equivalence n).symm h,
    fun h₁ h₂ => (diagCliffordEquiv_equivalence n).trans h₁ h₂⟩

/-- **Lemma `Lem:easy2` (main.tex:182)**: Conjugation by any Clifford permutation
$\phi \in \mathcal{P}_C$ preserves diagonal gates in $\mathcal{CH}_k$ ($k \ge 2$), preserves
`DiagCliffordEquiv`, and induces bijections on both the set of equivalence classes (preserving the
number of classes) and each individual equivalence class (preserving class sizes). -/
theorem cliffordPerm_conj_diagCliffordEquiv_equiv {n k : ℕ} (hk : 2 ≤ k)
    {φ : Equiv.Perm (Fin n → Bool)} (hφ : φ ∈ affinePermSubgroup n) :
    let conjMap : { D : QubitUnitary n // IsDiagonal D ∧ D ∈ cliffordHierarchy n k } →
        { D : QubitUnitary n // IsDiagonal D ∧ D ∈ cliffordHierarchy n k } :=
      fun D => ⟨permUnitaryHom n φ * D.1 * (permUnitaryHom n φ)⁻¹,
        D.2.1.conj_perm φ,
        (mul_clifford_mem_cliffordHierarchy_iff hk
          ((mem_cliffordGroup_perm_iff_isAffineMap φ).mpr hφ)
          ((cliffordGroup n).inv_mem ((mem_cliffordGroup_perm_iff_isAffineMap φ).mpr hφ)) D.1).mpr
          D.2.2⟩
    (∀ D₁ D₂, DiagCliffordEquiv (conjMap D₁).1 (conjMap D₂).1 ↔ DiagCliffordEquiv D₁.1 D₂.1) ∧
    Nonempty (Quotient (diagCliffordEquivSetoid n k) ≃ Quotient (diagCliffordEquivSetoid n k)) ∧
    ∀ c : Quotient (diagCliffordEquivSetoid n k),
      Nat.card { D : { D : QubitUnitary n // IsDiagonal D ∧ D ∈ cliffordHierarchy n k } //
        Quotient.mk (diagCliffordEquivSetoid n k) D = c } =
      Nat.card { D : { D : QubitUnitary n // IsDiagonal D ∧ D ∈ cliffordHierarchy n k } //
        Quotient.mk (diagCliffordEquivSetoid n k) (conjMap D) =
          Quotient.lift (fun D => Quotient.mk (diagCliffordEquivSetoid n k) (conjMap D))
            (fun D₁ D₂ h => Quotient.sound (by
              rcases h with ⟨D_C, ⟨hDC_d, hDC_c⟩, heq⟩
              refine ⟨permUnitaryHom n φ * D_C * (permUnitaryHom n φ)⁻¹,
                ⟨(mem_diagSubgroup_iff _).mpr (((mem_diagSubgroup_iff D_C).mp hDC_d).conj_perm φ),
                 (cliffordGroup n).mul_mem ((cliffordGroup n).mul_mem
                   ((mem_cliffordGroup_perm_iff_isAffineMap φ).mpr hφ) hDC_c)
                   ((cliffordGroup n).inv_mem
                     ((mem_cliffordGroup_perm_iff_isAffineMap φ).mpr hφ))⟩, ?_⟩
              dsimp only [conjMap]; rw [heq]; group)) c } := by
  intro conjMap
  have hφC : permUnitaryHom n φ ∈ cliffordGroup n :=
    (mem_cliffordGroup_perm_iff_isAffineMap φ).mpr hφ
  have hrel : ∀ D₁ D₂,
      DiagCliffordEquiv (conjMap D₁).1 (conjMap D₂).1 ↔ DiagCliffordEquiv D₁.1 D₂.1 := by
    intro D₁ D₂
    constructor
    · rintro ⟨D_C, ⟨hDC_d, hDC_c⟩, heq⟩
      refine ⟨(permUnitaryHom n φ)⁻¹ * D_C * permUnitaryHom n φ,
        ⟨by
          have h1 : (permUnitaryHom n φ)⁻¹ * D_C * permUnitaryHom n φ =
              permUnitaryHom n φ⁻¹ * D_C * (permUnitaryHom n φ⁻¹)⁻¹ := by rw [map_inv, inv_inv]
          rw [h1]
          exact (mem_diagSubgroup_iff _).mpr (((mem_diagSubgroup_iff D_C).mp hDC_d).conj_perm φ⁻¹),
         (cliffordGroup n).mul_mem ((cliffordGroup n).mul_mem ((cliffordGroup n).inv_mem hφC) hDC_c)
           hφC⟩, ?_⟩
      have h1 : permUnitaryHom n φ * D₁.1 * (permUnitaryHom n φ)⁻¹ =
          permUnitaryHom n φ * D₂.1 * (permUnitaryHom n φ)⁻¹ * D_C := heq
      calc D₁.1 = (permUnitaryHom n φ)⁻¹ * (permUnitaryHom n φ * D₁.1 * (permUnitaryHom n φ)⁻¹) *
            permUnitaryHom n φ := by group
        _ = (permUnitaryHom n φ)⁻¹ * (permUnitaryHom n φ * D₂.1 * (permUnitaryHom n φ)⁻¹ * D_C) *
            permUnitaryHom n φ := by rw [h1]
        _ = _ := by group
    · rintro ⟨D_C, ⟨hDC_d, hDC_c⟩, heq⟩
      refine ⟨permUnitaryHom n φ * D_C * (permUnitaryHom n φ)⁻¹,
        ⟨(mem_diagSubgroup_iff _).mpr (((mem_diagSubgroup_iff D_C).mp hDC_d).conj_perm φ),
         (cliffordGroup n).mul_mem ((cliffordGroup n).mul_mem hφC hDC_c)
           ((cliffordGroup n).inv_mem hφC)⟩, ?_⟩
      dsimp only [conjMap]; rw [heq]; group
  let invMap : { D : QubitUnitary n // IsDiagonal D ∧ D ∈ cliffordHierarchy n k } →
      { D : QubitUnitary n // IsDiagonal D ∧ D ∈ cliffordHierarchy n k } :=
    fun D => ⟨permUnitaryHom n φ⁻¹ * D.1 * (permUnitaryHom n φ⁻¹)⁻¹,
      D.2.1.conj_perm φ⁻¹,
      (mul_clifford_mem_cliffordHierarchy_iff hk
        ((mem_cliffordGroup_perm_iff_isAffineMap φ⁻¹).mpr ((affinePermSubgroup n).inv_mem hφ))
        ((cliffordGroup n).inv_mem ((mem_cliffordGroup_perm_iff_isAffineMap φ⁻¹).mpr
          ((affinePermSubgroup n).inv_mem hφ))) D.1).mpr D.2.2⟩
  have hleft : ∀ D, invMap (conjMap D) = D := fun D => Subtype.ext (by
    simp only [invMap, conjMap, map_inv, inv_inv]; group)
  have hright : ∀ D, conjMap (invMap D) = D := fun D => Subtype.ext (by
    simp only [invMap, conjMap, map_inv, inv_inv]; group)
  let qMap : Quotient (diagCliffordEquivSetoid n k) → Quotient (diagCliffordEquivSetoid n k) :=
    Quotient.lift (fun D => Quotient.mk _ (conjMap D))
      (fun D₁ D₂ h => Quotient.sound ((hrel D₁ D₂).mpr h))
  let qInv : Quotient (diagCliffordEquivSetoid n k) → Quotient (diagCliffordEquivSetoid n k) :=
    Quotient.lift (fun D => Quotient.mk _ (invMap D))
      (fun D₁ D₂ h => Quotient.sound (by
        have := (hrel (invMap D₁) (invMap D₂)).mp (by rwa [hright, hright])
        exact this))
  let hqEquiv : Quotient (diagCliffordEquivSetoid n k) ≃ Quotient (diagCliffordEquivSetoid n k) :=
    { toFun := qMap
      invFun := qInv
      left_inv := fun c => Quotient.inductionOn c (fun D => by
        change Quotient.mk _ (invMap (conjMap D)) = Quotient.mk _ D; rw [hleft])
      right_inv := fun c => Quotient.inductionOn c (fun D => by
        change Quotient.mk _ (conjMap (invMap D)) = Quotient.mk _ D; rw [hright]) }
  refine ⟨hrel, ⟨hqEquiv⟩, fun c => ?_⟩
  let eClass : { D // Quotient.mk (diagCliffordEquivSetoid n k) D = c } ≃
      { D // Quotient.mk (diagCliffordEquivSetoid n k) (conjMap D) = qMap c } :=
    { toFun := fun ⟨D, hD⟩ => ⟨D, by rw [← hD]; rfl⟩
      invFun := fun ⟨D, hD⟩ => ⟨D, hqEquiv.injective hD⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr eClass

/-- **Theorem (main.tex:188)**: Every generalized semi-Clifford gate $U = C_1 \pi d C_2$ is
Clifford-equivalent to $\tilde{\pi} \tilde{d}$ for any chosen affine-equivalent permutation
$\tilde{\pi}$ ($\pi = \phi_1 \tilde{\pi} \phi_2^{-1}$) and any diagonal-Clifford-equivalent
representative $\tilde{d}$ of $\phi_2^{-1} d \phi_2$. -/
theorem gsc_cliffordEquiv_rep {n : ℕ} {U : QubitUnitary n}
    {C₁ C₂ : QubitUnitary n} (hC₁ : C₁ ∈ cliffordGroup n) (hC₂ : C₂ ∈ cliffordGroup n)
    {σ σ' φ₁ φ₂ : Equiv.Perm (Fin n → Bool)}
    (hφ₁ : φ₁ ∈ affinePermSubgroup n) (hφ₂ : φ₂ ∈ affinePermSubgroup n)
    (hσ : σ = φ₁ * σ' * φ₂⁻¹)
    {D D' : QubitUnitary n}
    (hD : DiagCliffordEquiv (permUnitaryHom n φ₂⁻¹ * D * (permUnitaryHom n φ₂⁻¹)⁻¹) D')
    (hU : U = C₁ * permUnitaryHom n σ * D * C₂) :
    CliffordEquiv U (permUnitaryHom n σ' * D') := by
  rcases hD with ⟨D_C, ⟨_, hDC_c⟩, hDeq⟩
  have hφ₁C : permUnitaryHom n φ₁ ∈ cliffordGroup n :=
    (mem_cliffordGroup_perm_iff_isAffineMap φ₁).mpr hφ₁
  have hφ₂C : permUnitaryHom n φ₂ ∈ cliffordGroup n :=
    (mem_cliffordGroup_perm_iff_isAffineMap φ₂).mpr hφ₂
  rw [cliffordEquiv_iff]
  refine ⟨C₁ * permUnitaryHom n φ₁, (cliffordGroup n).mul_mem hC₁ hφ₁C,
    D_C * (permUnitaryHom n φ₂)⁻¹ * C₂,
    (cliffordGroup n).mul_mem ((cliffordGroup n).mul_mem hDC_c ((cliffordGroup n).inv_mem hφ₂C))
      hC₂, ?_⟩
  have hD' : D = permUnitaryHom n φ₂ * (D' * D_C) * (permUnitaryHom n φ₂)⁻¹ := by
    rw [← hDeq, map_inv, inv_inv]; group
  rw [hU, hσ, hD', map_mul, map_mul, map_inv]
  group

/-- **Corollary (main.tex:196)**: Clifford-equivalent representatives $\tilde{\pi} \tilde{d}$ have
the exact same Clifford-hierarchy level ($k \ge 2$) and the same semi-Clifford status as $U$. -/
theorem cliffordEquiv_mem_cliffordHierarchy_and_isSemiClifford {n k : ℕ} (hk : 2 ≤ k)
    {U V : QubitUnitary n} (h : CliffordEquiv U V) :
    (U ∈ cliffordHierarchy n k ↔ V ∈ cliffordHierarchy n k) ∧
      (IsSemiClifford U ↔ IsSemiClifford V) := by
  refine ⟨?_, h.isSemiClifford_iff⟩
  rcases (cliffordEquiv_iff U V).mp h with ⟨C_L, hL, C_R, hR, rfl⟩
  exact mul_clifford_mem_cliffordHierarchy_iff hk hL hR V

/-- **Lemma `piXd` (main.tex:202)**: If $\pi \in \mathcal{CH}_3$ and $D$ is diagonal, then
$\pi D \in \mathcal{CH}_3 \iff \forall \vec{X},\, \pi \vec{X} D \vec{X} D^{-1} \pi^{-1} \in
\mathcal{CH}_2$. -/
theorem perm_mul_diag_mem_cliffordHierarchy_three_iff {n : ℕ}
    {σ : Equiv.Perm (Fin n → Bool)} (hσ : permUnitaryHom n σ ∈ cliffordHierarchy n 3)
    {D : QubitUnitary n} (hD : IsDiagonal D) :
    permUnitaryHom n σ * D ∈ cliffordHierarchy n 3 ↔
      ∀ a : Fin n → Bool,
        permUnitaryHom n σ * pauliXUnitary a * D * pauliXUnitary a * D⁻¹ *
          (permUnitaryHom n σ)⁻¹ ∈ cliffordGroup n := by
  rw [mem_cliffordHierarchy_succ_iff_pauliString (by omega)]
  constructor
  · intro h a
    have hX := (mem_cliffordGroup_iff _).mpr (h a 0)
    have hσX : permUnitaryHom n σ * pauliXUnitary a * (permUnitaryHom n σ)⁻¹ ∈ cliffordGroup n :=
      (mem_cliffordGroup_iff _).mpr ((mem_cliffordHierarchy_succ_iff (by omega) _).mp hσ
        (pauliXUnitary a) (pauliXUnitary_mem_pauliGroup a))
    have hfac : (permUnitaryHom n σ * D) * pauliStringUnitary a 0 * (permUnitaryHom n σ * D)⁻¹ =
        (permUnitaryHom n σ * pauliXUnitary a * (permUnitaryHom n σ)⁻¹) *
        (permUnitaryHom n σ * pauliXUnitary a * D * pauliXUnitary a * D⁻¹ *
          (permUnitaryHom n σ)⁻¹) := by
      have hX2 : pauliXUnitary a * pauliXUnitary a = 1 := pauliXUnitary_mul_self a
      rw [pauliStringUnitary_eq_mul, pauliZUnitary_zero, mul_one]
      calc (permUnitaryHom n σ * D) * pauliXUnitary a * (permUnitaryHom n σ * D)⁻¹
          = permUnitaryHom n σ * ((pauliXUnitary a * pauliXUnitary a) * D * pauliXUnitary a * D⁻¹) *
              (permUnitaryHom n σ)⁻¹ := by rw [hX2, one_mul]; group
        _ = _ := by group
    rw [hfac] at hX
    have hres := (cliffordGroup n).mul_mem ((cliffordGroup n).inv_mem hσX) hX
    rw [← mul_assoc, inv_mul_cancel, one_mul] at hres
    exact hres
  · intro h a b
    rw [← mem_cliffordGroup_iff]
    have hσZ : permUnitaryHom n σ * pauliZUnitary b * (permUnitaryHom n σ)⁻¹ ∈ cliffordGroup n :=
      (mem_cliffordGroup_iff _).mpr ((mem_cliffordHierarchy_succ_iff (by omega) _).mp hσ
        (pauliZUnitary b) (pauliZUnitary_mem_pauliGroup b))
    have hσX : permUnitaryHom n σ * pauliXUnitary a * (permUnitaryHom n σ)⁻¹ ∈ cliffordGroup n :=
      (mem_cliffordGroup_iff _).mpr ((mem_cliffordHierarchy_succ_iff (by omega) _).mp hσ
        (pauliXUnitary a) (pauliXUnitary_mem_pauliGroup a))
    have hfac : (permUnitaryHom n σ * D) * pauliStringUnitary a b * (permUnitaryHom n σ * D)⁻¹ =
        (permUnitaryHom n σ * pauliXUnitary a * (permUnitaryHom n σ)⁻¹) *
        (permUnitaryHom n σ * pauliXUnitary a * D * pauliXUnitary a * D⁻¹ *
          (permUnitaryHom n σ)⁻¹) *
        (permUnitaryHom n σ * pauliZUnitary b * (permUnitaryHom n σ)⁻¹) := by
      have hX2 : pauliXUnitary a * pauliXUnitary a = 1 := pauliXUnitary_mul_self a
      rw [pauliStringUnitary_eq_mul]
      calc (permUnitaryHom n σ * D) * (pauliXUnitary a * pauliZUnitary b) *
            (permUnitaryHom n σ * D)⁻¹
          = permUnitaryHom n σ * (D * pauliXUnitary a * (pauliZUnitary b * D⁻¹)) *
              (permUnitaryHom n σ)⁻¹ := by group
        _ = permUnitaryHom n σ * (D * pauliXUnitary a * (D⁻¹ * pauliZUnitary b)) *
              (permUnitaryHom n σ)⁻¹ := by
                rw [hD.inv.mul_comm (pauliZUnitary_isDiagonal b)]
        _ = permUnitaryHom n σ * ((pauliXUnitary a * pauliXUnitary a) * D * pauliXUnitary a *
              D⁻¹ * pauliZUnitary b) * (permUnitaryHom n σ)⁻¹ := by rw [hX2, one_mul]; group
        _ = _ := by group
    rw [hfac]
    exact (cliffordGroup n).mul_mem ((cliffordGroup n).mul_mem hσX (h a)) hσZ

/-- **Lemma `noC3` (main.tex:271, sharp form for all $k \ge 3$)**:
If `T` is a set of wires containing all targets of a permutation $\sigma$ (i.e. $\sigma$ fixes all
coordinates outside `T`), $D_T$ and $D_{\bar{T}}$ are diagonal, $D_{\bar{T}} \in \mathcal{CH}_3$,
and $D_{\bar{T}}$ has no support on `T`, then for every $k \ge 3$:
$\sigma (D_T D_{\bar{T}}) \in \mathcal{CH}_k \iff \sigma D_T \in \mathcal{CH}_k$. -/
theorem perm_mul_diag_ignore_ch3_off_targets {n k : ℕ} (hk : 3 ≤ k)
    (T : Finset (Fin n)) (σ : Equiv.Perm (Fin n → Bool))
    (hσ_tgt : ∀ x : Fin n → Bool, ∀ i ∉ T, σ x i = x i)
    {D_T D_Tbar : QubitUnitary n} (hDT : IsDiagonal D_T) (hDTbar : IsDiagonal D_Tbar)
    (hDTbar_ch3 : D_Tbar ∈ cliffordHierarchy n 3)
    (hDTbar_supp : ∀ x y : Fin n → Bool, (∀ i ∉ T, x i = y i) →
      diagEntry D_Tbar x = diagEntry D_Tbar y) :
    permUnitaryHom n σ * (D_T * D_Tbar) ∈ cliffordHierarchy n k ↔
      permUnitaryHom n σ * D_T ∈ cliffordHierarchy n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm2 : 2 ≤ m + 2 := by omega
  have hσ_inv_tgt : ∀ x : Fin n → Bool, ∀ i ∉ T, σ⁻¹ x i = x i := fun x i hi => by
    have h := hσ_tgt (σ⁻¹ x) i hi
    simpa [Equiv.Perm.inv_def] using h.symm
  rw [mem_cliffordHierarchy_succ_iff_pauliString (by omega),
    mem_cliffordHierarchy_succ_iff_pauliString (by omega)]
  refine forall₂_congr fun a b => ?_
  let E : QubitUnitary n := D_Tbar * pauliXUnitary a * D_Tbar⁻¹ * pauliXUnitary a
  have hE_diag : IsDiagonal E := by
    have h1 : pauliXUnitary a * D_Tbar⁻¹ * pauliXUnitary a =
        pauliXUnitary a * D_Tbar⁻¹ * (pauliXUnitary a)⁻¹ := by rw [pauliXUnitary_inv]
    have h2 : E = D_Tbar * (pauliXUnitary a * D_Tbar⁻¹ * (pauliXUnitary a)⁻¹) := by
      simp only [E, ← h1]; group
    rw [h2, pauliXUnitary_eq_permUnitaryHom]
    exact hDTbar.mul (hDTbar.inv.conj_perm _)
  have hE_C : E ∈ cliffordGroup n := by
    have hconj : D_Tbar * pauliXUnitary a * D_Tbar⁻¹ ∈ cliffordGroup n :=
      (mem_cliffordGroup_iff _).mpr ((mem_cliffordHierarchy_succ_iff (by omega) _).mp hDTbar_ch3
        (pauliXUnitary a) (pauliXUnitary_mem_pauliGroup a))
    exact (cliffordGroup n).mul_mem hconj
      (pauliGroup_le_cliffordGroup n (pauliXUnitary_mem_pauliGroup a))
  have hE_comm_σ : permUnitaryHom n σ * E = E * permUnitaryHom n σ := by
    have hconj_eq : permUnitaryHom n σ * E * (permUnitaryHom n σ)⁻¹ = E := by
      apply IsDiagonal.ext (hE_diag.conj_perm σ) hE_diag
      intro x
      rw [diagEntry_conj_perm]
      have hentry : ∀ u : Fin n → Bool,
          diagEntry E u = diagEntry D_Tbar u * (diagEntry D_Tbar (u + a))⁻¹ := by
        intro u
        have h1 : pauliXUnitary a * D_Tbar⁻¹ * pauliXUnitary a =
            pauliXUnitary a * D_Tbar⁻¹ * (pauliXUnitary a)⁻¹ := by rw [pauliXUnitary_inv]
        have h2 : E = D_Tbar * (pauliXUnitary a * D_Tbar⁻¹ * (pauliXUnitary a)⁻¹) := by
          simp only [E, ← h1]; group
        rw [h2, pauliXUnitary_eq_permUnitaryHom,
          hDTbar.diagEntry_mul (hDTbar.inv.conj_perm _), diagEntry_conj_perm, hDTbar.diagEntry_inv]
        have hinv : (Equiv.addRight a)⁻¹ u = u + a := by
          change Equiv.addRight (-a) u = u + a
          have hneg : (-a : Fin n → Bool) = a := by
            ext i; exact (add_eq_zero_iff_eq_neg.mp (Cslib.BitString.add_self a) ▸ rfl)
          simp [Equiv.addRight, hneg]
        rw [hinv]
      rw [hentry (σ⁻¹ x), hentry x]
      have h1 : diagEntry D_Tbar (σ⁻¹ x) = diagEntry D_Tbar x :=
        hDTbar_supp _ _ fun i hi => hσ_inv_tgt x i hi
      have h2 : diagEntry D_Tbar (σ⁻¹ x + a) = diagEntry D_Tbar (x + a) :=
        hDTbar_supp _ _ fun i hi => by
          change (σ⁻¹ x i ^^ a i) = (x i ^^ a i)
          rw [hσ_inv_tgt x i hi]
      rw [h1, h2]
    calc permUnitaryHom n σ * E = (permUnitaryHom n σ * E * (permUnitaryHom n σ)⁻¹) *
          permUnitaryHom n σ := by group
      _ = E * permUnitaryHom n σ := by rw [hconj_eq]
  have hfac : (permUnitaryHom n σ * (D_T * D_Tbar)) * pauliStringUnitary a b *
      (permUnitaryHom n σ * (D_T * D_Tbar))⁻¹ =
      E * ((permUnitaryHom n σ * D_T) * pauliStringUnitary a b * (permUnitaryHom n σ * D_T)⁻¹) := by
    have hX2 : pauliXUnitary a * pauliXUnitary a = 1 := pauliXUnitary_mul_self a
    rw [pauliStringUnitary_eq_mul]
    calc (permUnitaryHom n σ * (D_T * D_Tbar)) * (pauliXUnitary a * pauliZUnitary b) *
          (permUnitaryHom n σ * (D_T * D_Tbar))⁻¹
        = permUnitaryHom n σ * (D_T * (D_Tbar * pauliXUnitary a *
            (pauliZUnitary b * D_Tbar⁻¹)) * D_T⁻¹) * (permUnitaryHom n σ)⁻¹ := by group
      _ = permUnitaryHom n σ * (D_T * (D_Tbar * pauliXUnitary a *
            (D_Tbar⁻¹ * pauliZUnitary b)) * D_T⁻¹) * (permUnitaryHom n σ)⁻¹ := by
            rw [hDTbar.inv.mul_comm (pauliZUnitary_isDiagonal b)]
      _ = permUnitaryHom n σ * ((D_T * E) *
            (pauliXUnitary a * pauliZUnitary b * D_T⁻¹)) * (permUnitaryHom n σ)⁻¹ := by
            simp only [E]
            calc permUnitaryHom n σ * (D_T * (D_Tbar * pauliXUnitary a *
                  (D_Tbar⁻¹ * pauliZUnitary b)) * D_T⁻¹) * (permUnitaryHom n σ)⁻¹
                = permUnitaryHom n σ * (D_T * D_Tbar * pauliXUnitary a * D_Tbar⁻¹ *
                    (pauliXUnitary a * pauliXUnitary a) * pauliZUnitary b * D_T⁻¹) *
                    (permUnitaryHom n σ)⁻¹ := by rw [hX2, mul_one]; group
              _ = _ := by group
      _ = (permUnitaryHom n σ * E) *
            (D_T * pauliXUnitary a * pauliZUnitary b * D_T⁻¹ * (permUnitaryHom n σ)⁻¹) := by
            rw [hDT.mul_comm hE_diag]; group
      _ = E * ((permUnitaryHom n σ * D_T) * (pauliXUnitary a * pauliZUnitary b) *
            (permUnitaryHom n σ * D_T)⁻¹) := by rw [hE_comm_σ]; group
  rw [hfac, ← mul_one (E * _),
    mul_clifford_mem_cliffordHierarchy_iff hm2 hE_C (cliffordGroup n).one_mem]

/-- **Counterexample witness for Formalization Note on `Lemma \ref{noC3}` (`main.tex:271–279`)**:
At $k = 2$, $n = 1$, $\pi = I$ (target set $T = \emptyset$), $d_T = I$, and
$d_{\bar{T}} = T_{\text{gate}} = \Lambda^0(Z^{1/4}) \in \mathcal{CH}_3 \setminus \mathcal{CH}_2$,
all hypotheses of `Lemma \ref{noC3}` hold, yet $\pi d_T = I \in \mathcal{CH}_2$ while
$\pi (d_T d_{\bar{T}}) = T_{\text{gate}} \notin \mathcal{CH}_2$. -/
theorem noC3_counterexample_k2 :
    let D_Tbar : QubitUnitary 1 := multiCtrlZPow ({0} : Finset (Fin 1)) 2
    IsDiagonal D_Tbar ∧
    D_Tbar ∈ cliffordHierarchy 1 3 ∧
    (∀ x y : Fin 1 → Bool, (∀ i ∉ (∅ : Finset (Fin 1)), x i = y i) →
      diagEntry D_Tbar x = diagEntry D_Tbar y) ∧
    (permUnitaryHom 1 1 * (1 : QubitUnitary 1) ∈ cliffordHierarchy 1 2) ∧
    (permUnitaryHom 1 1 * ((1 : QubitUnitary 1) * D_Tbar) ∉ cliffordHierarchy 1 2) := by
  intro D_Tbar
  have hS : ({0} : Finset (Fin 1)).Nonempty := Finset.singleton_nonempty 0
  have hcard : ({0} : Finset (Fin 1)).card = 1 := rfl
  have hmem3 : D_Tbar ∈ cliffordHierarchy 1 3 := by
    have h := ((mem_diagHierarchySet_iff _).mp (multiCtrlZPow_mem_diagHierarchySet hS 2)).2.2
    simpa [D_Tbar, hcard] using h
  refine ⟨multiCtrlZPow_isDiagonal _ _, hmem3, ?_, ?_, ?_⟩
  · intro x y hxy
    have : x = y := funext fun i => hxy i (Finset.notMem_empty i)
    rw [this]
  · simp only [map_one, mul_one]
    exact (mem_cliffordGroup_iff 1).mp (cliffordGroup 1).one_mem
  · simp only [map_one, one_mul]
    intro h2
    have hnot := multiCtrlZPow_not_mem_diagHierarchySet_pred hS 2 (by simp)
    apply hnot
    rw [mem_diagHierarchySet_iff]
    refine ⟨multiCtrlZPow_isDiagonal _ _, ?_, by simpa [hcard] using h2⟩
    rw [diagEntry_multiCtrlZPow, bitSupp_zero]
    simp

/-! ### Appendix B: Monomial Clifford Equivalence (`main.tex:755–800`) -/

/-- The subgroup $\mathcal{G}_C$ of monomial (generalized permutation) Clifford gates,
generated by $\mathcal{P}_C \cup \mathcal{D}_C$ (main.tex:780). -/
noncomputable def monomialCliffordGroup (n : ℕ) : Subgroup (QubitUnitary n) where
  carrier := { G | ∃ (σ : Equiv.Perm (Fin n → Bool)) (D : QubitUnitary n),
    σ ∈ affinePermSubgroup n ∧ D ∈ diagSubgroup n ⊓ cliffordGroup n ∧
      G = permUnitaryHom n σ * D }
  one_mem' := ⟨1, 1, (affinePermSubgroup n).one_mem,
    (diagSubgroup n ⊓ cliffordGroup n).one_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨σ₁, D₁, hσ₁, ⟨hD₁_d, hD₁_c⟩, rfl⟩ ⟨σ₂, D₂, hσ₂, ⟨hD₂_d, hD₂_c⟩, rfl⟩
    have hσ₂C : permUnitaryHom n σ₂ ∈ cliffordGroup n :=
      (mem_cliffordGroup_perm_iff_isAffineMap σ₂).mpr hσ₂
    refine ⟨σ₁ * σ₂, (permUnitaryHom n σ₂)⁻¹ * D₁ * permUnitaryHom n σ₂ * D₂,
      (affinePermSubgroup n).mul_mem hσ₁ hσ₂, ⟨?_, ?_⟩, ?_⟩
    · have hc : (permUnitaryHom n σ₂)⁻¹ * D₁ * permUnitaryHom n σ₂ =
          permUnitaryHom n σ₂⁻¹ * D₁ * (permUnitaryHom n σ₂⁻¹)⁻¹ := by rw [map_inv, inv_inv]
      rw [hc]
      exact (mem_diagSubgroup_iff _).mpr
        ((((mem_diagSubgroup_iff D₁).mp hD₁_d).conj_perm σ₂⁻¹).mul
          ((mem_diagSubgroup_iff D₂).mp hD₂_d))
    · exact (cliffordGroup n).mul_mem
        ((cliffordGroup n).mul_mem ((cliffordGroup n).mul_mem ((cliffordGroup n).inv_mem hσ₂C)
          hD₁_c) hσ₂C) hD₂_c
    · rw [map_mul]; group
  inv_mem' := by
    rintro _ ⟨σ, D, hσ, ⟨hD_d, hD_c⟩, rfl⟩
    have hσC : permUnitaryHom n σ ∈ cliffordGroup n :=
      (mem_cliffordGroup_perm_iff_isAffineMap σ).mpr hσ
    refine ⟨σ⁻¹, permUnitaryHom n σ * D⁻¹ * (permUnitaryHom n σ)⁻¹,
      (affinePermSubgroup n).inv_mem hσ,
      ⟨(mem_diagSubgroup_iff _).mpr (((mem_diagSubgroup_iff D).mp hD_d).inv.conj_perm σ),
       (cliffordGroup n).mul_mem ((cliffordGroup n).mul_mem hσC ((cliffordGroup n).inv_mem hD_c))
         ((cliffordGroup n).inv_mem hσC)⟩, ?_⟩
    rw [map_inv]; group

theorem mem_monomialCliffordGroup_iff {n : ℕ} (G : QubitUnitary n) :
    G ∈ monomialCliffordGroup n ↔
      ∃ (σ : Equiv.Perm (Fin n → Bool)) (D : QubitUnitary n),
        σ ∈ affinePermSubgroup n ∧ D ∈ diagSubgroup n ⊓ cliffordGroup n ∧
          G = permUnitaryHom n σ * D :=
  Iff.rfl

/-- `monomialCliffordGroup n` equals the subgroup generated by `cliffordPermGroup n` and diagonal
Cliffords (`main.tex:780`). -/
theorem monomialCliffordGroup_eq_closure (n : ℕ) :
    monomialCliffordGroup n =
      Subgroup.closure ((cliffordPermGroup n : Set (QubitUnitary n)) ∪
        ((diagSubgroup n ⊓ cliffordGroup n : Subgroup (QubitUnitary n)) :
          Set (QubitUnitary n))) := by
  apply le_antisymm
  · rintro _ ⟨σ, D, hσ, hD, rfl⟩
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure (Or.inl ((mem_cliffordPermGroup_iff _).mpr ⟨σ, hσ, rfl⟩)))
      (Subgroup.subset_closure (Or.inr hD))
  · rw [Subgroup.closure_le]
    rintro U (hP | hD)
    · rcases (mem_cliffordPermGroup_iff U).mp hP with ⟨σ, hσ, rfl⟩
      exact ⟨σ, 1, hσ, (diagSubgroup n ⊓ cliffordGroup n).one_mem, (mul_one _).symm⟩
    · exact ⟨1, U, (affinePermSubgroup n).one_mem, hD, by simp⟩

theorem monomialCliffordGroup_le_cliffordGroup (n : ℕ) :
    monomialCliffordGroup n ≤ cliffordGroup n := by
  rintro _ ⟨σ, D, hσ, ⟨_, hDC⟩, rfl⟩
  exact (cliffordGroup n).mul_mem ((mem_cliffordGroup_perm_iff_isAffineMap σ).mpr hσ) hDC

/-- For $n \ge 1$, $\mathcal{G}_C \subsetneq \mathcal{C}$ (witnessed by Hadamard `singleH 0`,
main.tex:780). -/
theorem monomialCliffordGroup_lt_cliffordGroup {n : ℕ} (hn : 1 ≤ n) :
    monomialCliffordGroup n < cliffordGroup n := by
  refine lt_of_le_of_ne (monomialCliffordGroup_le_cliffordGroup n) ?_
  intro heq
  let i0 : Fin n := ⟨0, hn⟩
  have hH : singleH i0 ∈ monomialCliffordGroup n := by
    rw [heq]; exact singleH_mem_cliffordGroup i0
  rcases (mem_monomialCliffordGroup_iff _).mp hH with ⟨σ, D, _, ⟨hD_d, _⟩, hHeq⟩
  have hD : IsDiagonal D := (mem_diagSubgroup_iff D).mp hD_d
  -- `singleH i0` has two nonzero entries in column `0` (`y = 0` and `y = singleBit i0`)
  have h0 : (singleH i0).1 0 0 ≠ 0 := by
    rw [singleH_apply]; simp
  have h1 : (singleH i0).1 (singleBit i0) 0 ≠ 0 := by
    rw [singleH_apply]
    have hoff : ∀ j, j ≠ i0 → singleBit i0 j = (0 : Fin n → Bool) j := fun j hj => by
      rw [← bitInd_singleton, bitInd_apply]; simp [hj]; rfl
    simp only [eq_true hoff, ↓reduceIte]; simp
  have hne : (0 : Fin n → Bool) ≠ singleBit i0 := by
    intro h
    have hi := congr_fun h i0
    have hs : singleBit i0 i0 = true := by rw [← bitInd_singleton, bitInd_apply]; simp
    rw [hs] at hi; exact Bool.false_ne_true hi
  rw [hHeq, unitary_mul_val, permUnitaryHom_mul_apply, hD.val_eq_diagonal,
    Matrix.diagonal_apply] at h0 h1
  have hσ0 : σ⁻¹ 0 = 0 := by by_contra hc; exact h0 (ite_eq_right hc)
  have hσ1 : σ⁻¹ (singleBit i0) = 0 := by by_contra hc; exact h1 (ite_eq_right hc)
  exact hne (σ⁻¹.injective (hσ0.trans hσ1.symm))

/-- **Equivalence relation 1.5 (main.tex:777)**: Monomial-Clifford equivalence of permutations,
$P_1 \equiv_{1.5} P_2 \iff \exists G_L, G_R \in \mathcal{G}_C,\, P_1 = G_L P_2 G_R$. -/
def MonomialCliffordEquiv {n : ℕ} (P₁ P₂ : Equiv.Perm (Fin n → Bool)) : Prop :=
  ∃ G_L ∈ monomialCliffordGroup n, ∃ G_R ∈ monomialCliffordGroup n,
    permUnitaryHom n P₁ = G_L * permUnitaryHom n P₂ * G_R

theorem monomialCliffordEquiv_iff {n : ℕ} (P₁ P₂ : Equiv.Perm (Fin n → Bool)) :
    MonomialCliffordEquiv P₁ P₂ ↔
      ∃ G_L ∈ monomialCliffordGroup n, ∃ G_R ∈ monomialCliffordGroup n,
        permUnitaryHom n P₁ = G_L * permUnitaryHom n P₂ * G_R :=
  Iff.rfl

/-- **Appendix B Main Result (main.tex:797–799)**:
Affine equivalence ($\equiv_1$) and monomial-Clifford equivalence ($\equiv_{1.5}$) of permutations
coincide: $P_1 \equiv_1 P_2 \iff P_1 \equiv_{1.5} P_2$. -/
theorem affineEquiv_iff_monomialCliffordEquiv {n : ℕ} (P₁ P₂ : Equiv.Perm (Fin n → Bool)) :
    AffineEquiv P₁ P₂ ↔ MonomialCliffordEquiv P₁ P₂ := by
  constructor
  · intro h
    rcases (affineEquiv_iff P₁ P₂).mp h with ⟨L, hL, R, hR, rfl⟩
    refine (monomialCliffordEquiv_iff _ _).mpr
      ⟨permUnitaryHom n L, ⟨L, 1, hL, (diagSubgroup n ⊓ cliffordGroup n).one_mem, by simp⟩,
       permUnitaryHom n R, ⟨R, 1, hR, (diagSubgroup n ⊓ cliffordGroup n).one_mem, by simp⟩,
       by simp⟩
  · intro h
    rcases (monomialCliffordEquiv_iff P₁ P₂).mp h with
      ⟨G_L, ⟨A_L, D_L, hAL, ⟨hDL_d, _⟩, rfl⟩, G_R, ⟨A_R, D_R, hAR, ⟨hDR_d, _⟩, rfl⟩, hEq⟩
    have hfac : (permUnitaryHom n A_L * D_L) * permUnitaryHom n P₂ *
        (permUnitaryHom n A_R * D_R) =
        permUnitaryHom n (A_L * P₂ * A_R) *
          ((permUnitaryHom n (P₂ * A_R))⁻¹ * D_L * permUnitaryHom n (P₂ * A_R) * D_R) := by
      simp only [map_mul]; group
    rw [hfac] at hEq
    have hdiag_rhs : IsDiagonal
        ((permUnitaryHom n (P₂ * A_R))⁻¹ * D_L * permUnitaryHom n (P₂ * A_R) * D_R) := by
      have hc : (permUnitaryHom n (P₂ * A_R))⁻¹ * D_L * permUnitaryHom n (P₂ * A_R) =
          permUnitaryHom n (P₂ * A_R)⁻¹ * D_L * (permUnitaryHom n (P₂ * A_R)⁻¹)⁻¹ := by
        rw [map_inv, inv_inv]
      rw [hc]
      exact (((mem_diagSubgroup_iff D_L).mp hDL_d).conj_perm _).mul
        ((mem_diagSubgroup_iff D_R).mp hDR_d)
    have hEq' : permUnitaryHom n P₁ * 1 =
        permUnitaryHom n (A_L * P₂ * A_R) *
          ((permUnitaryHom n (P₂ * A_R))⁻¹ * D_L * permUnitaryHom n (P₂ * A_R) * D_R) := by
      simpa using hEq
    have hPeq := ((perm_mul_diag_eq_iff (isDiagonal_one n) hdiag_rhs).mp hEq').1
    exact (affineEquiv_iff P₁ P₂).mpr ⟨A_L, hAL, A_R, hAR, hPeq⟩

/-- **Appendix B Implication (main.tex:782)**: $P_1 \equiv_{1.5} P_2 \implies P_1 \equiv_2 P_2$. -/
theorem monomialCliffordEquiv_imp_cliffordEquiv {n : ℕ} {P₁ P₂ : Equiv.Perm (Fin n → Bool)}
    (h : MonomialCliffordEquiv P₁ P₂) :
    CliffordEquiv (permUnitaryHom n P₁) (permUnitaryHom n P₂) := by
  rcases (monomialCliffordEquiv_iff P₁ P₂).mp h with ⟨G_L, hL, G_R, hR, hEq⟩
  exact (cliffordEquiv_iff _ _).mpr ⟨G_L, monomialCliffordGroup_le_cliffordGroup n hL,
    G_R, monomialCliffordGroup_le_cliffordGroup n hR, hEq⟩

end Papers.arxiv_2507_14370
