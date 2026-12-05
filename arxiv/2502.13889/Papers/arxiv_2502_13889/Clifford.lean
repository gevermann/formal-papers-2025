module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, Samuel Jaques, "On the
   Addressability Problem on CSS Codes", arXiv:2502.13889, https://arxiv.org/abs/2502.13889,
   DOI: https://doi.org/10.22331/q-2026-06-30-2145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13889.CliffordBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 1-Local Clifford Circuits and Stabilizer Taxonomy (Section 4.1)

Formalizes 1-local tensor-product circuits, exact Clifford-hierarchy factorization, and the
Section 4.1 propositions of Guyot–Jaques (`arXiv:2502.13889`): stabilizer conjugation for Clifford
logical operators (`main.tex:466-480`), Proposition `prop:small-clifford-set` (with sharp repair
and counterexample to exact logicality equivalence), the worked support example
(`main.tex:516-518`), and Proposition `prop:clifford-split-taxonomy`.

## Main definitions

* `tensorOneLocal`, `IsOneLocal`, `oneLocalCliffordSet`: 1-local circuits `⊗_i U_i`.
* `SmallCliffordCircuit`, `gateSupport`: depth-1 `C_{P,H}` circuits and support subsets `U_K`.
* `PreservesStabilizersUpToPhase`: up-to-phase CSS stabilizer preservation.

## Main results

* `tensorOneLocal_mem_cliffordHierarchy_iff`: for `r ≥ 1`, `⊗_i U_i ∈ C_n^r ↔ ∀ i, U_i ∈ C_1^r`.
* `clifford_logicalOp_conj_stabilizer` (Section 4.1 Proposition): Clifford logical operators
  preserve CSS stabilizers under conjugation.
* `oneLocalClifford_factorization`, `smallClifford_preservesStabilizersUpToPhase_iff`,
  `exists_pauli_comp_isLogicalOp_of_preservesUpToPhase`,
  `counterexample_smallCliffordSet_exact_iff` (Proposition `prop:small-clifford-set`).
* `clifford_split_taxonomy` (Proposition `prop:clifford-split-taxonomy`): the four stabilizer
  restriction relations for any 1-local Clifford logical operator.
-/

public section

namespace Papers.arxiv_2502_13889

open scoped InnerProductSpace Matrix BigOperators
open InformationTheory Coding TauCeti

/-! ### 1. 1-local circuits `⊗_i U_i` and Clifford-hierarchy tensor factorization -/

section TensorOneLocal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma ofLp_sum_eq {α β : Type*} (s : Finset β)
    (f : β → EuclideanSpace ℂ α) (x : α) :
    (∑ b ∈ s, f b).ofLp x = ∑ b ∈ s, (f b).ofLp x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma single_qubit_decomp (ψ : QuditSpace (ZMod 2) (Fin 1)) :
    ψ = ∑ v : ZMod 2, ψ.ofLp (fun _ ↦ v) • EuclideanSpace.single (fun _ ↦ v) (1 : ℂ) := by
  ext x
  rw [ofLp_sum_eq]
  have hx : x = fun _ ↦ x 0 := by ext i; fin_cases i; rfl
  rw [Finset.sum_eq_single (x 0)]
  · rw [hx]; simp
  · intro v _ hne
    have hfun : x ≠ (fun _ : Fin 1 ↦ v) := fun h ↦ hne (congrFun h 0).symm
    simp [hfun]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma single_qubit_mat_mul (U V : UnitaryOp (ZMod 2) (Fin 1)) (u w : ZMod 2) :
    (compUnitary U V (EuclideanSpace.single (fun _ ↦ u) (1 : ℂ))).ofLp (fun _ ↦ w) =
      ∑ v : ZMod 2,
        (U (EuclideanSpace.single (fun _ ↦ v) 1)).ofLp (fun _ ↦ w) *
          (V (EuclideanSpace.single (fun _ ↦ u) 1)).ofLp (fun _ ↦ v) := by
  rw [compUnitary_apply]
  conv_lhs => rw [single_qubit_decomp (V (EuclideanSpace.single (fun _ ↦ u) (1 : ℂ)))]
  rw [map_sum, ofLp_sum_eq]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

private noncomputable def tensorOneLocalFun (f : ι → UnitaryOp (ZMod 2) (Fin 1))
    (ψ : QuditSpace (ZMod 2) ι) : QuditSpace (ZMod 2) ι :=
  WithLp.toLp 2 (fun y : ι → ZMod 2 ↦
    ∑ x : ι → ZMod 2,
      (∏ i : ι, (f i (EuclideanSpace.single (fun _ ↦ x i) 1)).ofLp (fun _ ↦ y i)) * ψ.ofLp x)

private lemma tensorOneLocalFun_comp (f g : ι → UnitaryOp (ZMod 2) (Fin 1))
    (ψ : QuditSpace (ZMod 2) ι) :
    tensorOneLocalFun (fun i ↦ compUnitary (f i) (g i)) ψ =
      tensorOneLocalFun f (tensorOneLocalFun g ψ) := by
  ext y
  change ∑ x : ι → ZMod 2,
      (∏ i : ι, (compUnitary (f i) (g i) (EuclideanSpace.single (fun _ ↦ x i) 1)).ofLp
        (fun _ ↦ y i)) * ψ.ofLp x =
    ∑ z : ι → ZMod 2,
      (∏ i : ι, (f i (EuclideanSpace.single (fun _ ↦ z i) 1)).ofLp (fun _ ↦ y i)) *
        ∑ x : ι → ZMod 2,
          (∏ i : ι, (g i (EuclideanSpace.single (fun _ ↦ x i) 1)).ofLp (fun _ ↦ z i)) * ψ.ofLp x
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [single_qubit_mat_mul, Fintype.prod_sum, Finset.sum_mul, Finset.prod_mul_distrib,
    mul_assoc]

private lemma tensorOneLocalFun_refl (ψ : QuditSpace (ZMod 2) ι) :
    tensorOneLocalFun (fun _ ↦ LinearIsometryEquiv.refl ℂ _) ψ = ψ := by
  ext y
  change ∑ x : ι → ZMod 2,
      (∏ i : ι, (EuclideanSpace.single (fun _ : Fin 1 ↦ x i) (1 : ℂ)).ofLp (fun _ ↦ y i)) *
        ψ.ofLp x = ψ.ofLp y
  rw [Finset.sum_eq_single y]
  · simp
  · intro x _ hxy
    have hex : ∃ i, x i ≠ y i := by by_contra h; push Not at h; exact hxy (funext h)
    obtain ⟨i, hi⟩ := hex
    have hprod : ∏ j : ι,
        (EuclideanSpace.single (fun _ : Fin 1 ↦ x j) (1 : ℂ)).ofLp (fun _ ↦ y j) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hfun : (fun _ : Fin 1 ↦ y i) ≠ (fun _ : Fin 1 ↦ x i) := fun h ↦ hi (congrFun h 0).symm
      simp [hfun]
    rw [hprod, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma single_qubit_mat_adj (U : UnitaryOp (ZMod 2) (Fin 1)) (u v : ZMod 2) :
    star ((U (EuclideanSpace.single (fun _ ↦ u) (1 : ℂ))).ofLp (fun _ ↦ v)) =
      (U.symm (EuclideanSpace.single (fun _ ↦ v) (1 : ℂ))).ofLp (fun _ ↦ u) := by
  have h1 : ⟪U (EuclideanSpace.single (fun _ ↦ u) 1),
      EuclideanSpace.single (fun _ ↦ v) (1 : ℂ)⟫_ℂ =
      ⟪EuclideanSpace.single (fun _ ↦ u) (1 : ℂ),
        U.symm (EuclideanSpace.single (fun _ ↦ v) 1)⟫_ℂ := by
    have := U.inner_map_map (EuclideanSpace.single (fun _ ↦ u) 1)
      (U.symm (EuclideanSpace.single (fun _ ↦ v) 1))
    simpa using this
  rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left] at h1
  simpa using h1

/-- The 1-local tensor-product unitary `⊗_{i : ι} f i` on `QuditSpace (ZMod 2) ι`. -/
noncomputable def tensorOneLocal (f : ι → UnitaryOp (ZMod 2) (Fin 1)) : UnitaryOp (ZMod 2) ι where
  toLinearEquiv :=
    { toFun := tensorOneLocalFun f
      invFun := tensorOneLocalFun (fun i ↦ (f i).symm)
      map_add' := fun u v ↦ by
        ext y; simp [tensorOneLocalFun, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext y
        simp only [tensorOneLocalFun, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      left_inv := fun ψ ↦ by
        rw [← tensorOneLocalFun_comp]
        simpa using tensorOneLocalFun_refl ψ
      right_inv := fun ψ ↦ by
        rw [← tensorOneLocalFun_comp]
        simpa using tensorOneLocalFun_refl ψ }
  norm_map' := fun ψ ↦ by
    change ‖tensorOneLocalFun f ψ‖ = ‖ψ‖
    have hinner : ⟪tensorOneLocalFun f ψ, tensorOneLocalFun f ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      have h1 : ⟪tensorOneLocalFun f ψ, tensorOneLocalFun f ψ⟫_ℂ =
          ⟪ψ, tensorOneLocalFun (fun i ↦ (f i).symm) (tensorOneLocalFun f ψ)⟫_ℂ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, tensorOneLocalFun, Pi.star_apply, star_sum, star_mul',
          Finset.sum_mul, Finset.mul_sum]
        conv_lhs =>
          arg 2; ext y
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext z
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext z
          rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hstar : star (∏ i : ι, (f i (EuclideanSpace.single (fun _ ↦ z i) 1)).ofLp
              (fun _ ↦ y i)) =
            ∏ i : ι, ((f i).symm (EuclideanSpace.single (fun _ ↦ y i) 1)).ofLp (fun _ ↦ z i) := by
          rw [star_prod]
          refine Finset.prod_congr rfl fun i _ ↦ single_qubit_mat_adj (f i) (z i) (y i)
        rw [hstar]
        ring
      have hcomp : tensorOneLocalFun (fun i ↦ (f i).symm) (tensorOneLocalFun f ψ) = ψ := by
        rw [← tensorOneLocalFun_comp]
        simpa using tensorOneLocalFun_refl ψ
      rw [h1, hcomp]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    have hsq : ‖tensorOneLocalFun f ψ‖ ^ 2 = ‖ψ‖ ^ 2 :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hinner)
    nlinarith [norm_nonneg (tensorOneLocalFun f ψ), norm_nonneg ψ]

theorem tensorOneLocal_apply (f : ι → UnitaryOp (ZMod 2) (Fin 1)) (ψ : QuditSpace (ZMod 2) ι)
    (y : ι → ZMod 2) :
    (tensorOneLocal f ψ).ofLp y =
      ∑ x : ι → ZMod 2,
        (∏ i : ι, (f i (EuclideanSpace.single (fun _ ↦ x i) 1)).ofLp (fun _ ↦ y i)) * ψ.ofLp x :=
  by rfl

@[simp]
theorem tensorOneLocal_refl :
    tensorOneLocal (fun _ : ι ↦ (LinearIsometryEquiv.refl ℂ _ : UnitaryOp (ZMod 2) (Fin 1))) =
      LinearIsometryEquiv.refl ℂ _ := by
  apply LinearIsometryEquiv.ext; intro ψ; exact tensorOneLocalFun_refl ψ

theorem tensorOneLocal_comp (f g : ι → UnitaryOp (ZMod 2) (Fin 1)) :
    tensorOneLocal (fun i ↦ compUnitary (f i) (g i)) =
      compUnitary (tensorOneLocal f) (tensorOneLocal g) := by
  apply LinearIsometryEquiv.ext; intro ψ
  rw [compUnitary_apply]
  exact tensorOneLocalFun_comp f g ψ

theorem tensorOneLocal_symm (f : ι → UnitaryOp (ZMod 2) (Fin 1)) :
    (tensorOneLocal f).symm = tensorOneLocal (fun i ↦ (f i).symm) := by
  apply LinearIsometryEquiv.ext; intro ψ; rfl

theorem tensorOneLocal_conj (f g : ι → UnitaryOp (ZMod 2) (Fin 1)) :
    conjUnitary (tensorOneLocal f) (tensorOneLocal g) =
      tensorOneLocal (fun i ↦ conjUnitary (f i) (g i)) := by
  simp only [conjUnitary_eq_comp, tensorOneLocal_symm, ← tensorOneLocal_comp]

theorem tensorOneLocal_smul (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1)
    (f : ι → UnitaryOp (ZMod 2) (Fin 1)) :
    tensorOneLocal (fun i ↦ smulUnitary (c i) (hc i) (f i)) =
      smulUnitary (∏ i : ι, c i) (by rw [norm_prod]; exact Finset.prod_eq_one fun i _ ↦ hc i)
        (tensorOneLocal f) := by
  ext ψ y
  simp only [tensorOneLocal_apply, smulUnitary_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]

theorem stdQuditPauliUnitary_eq_tensorOneLocal (a b : ι → ZMod 2) :
    stdQuditPauliUnitary a b =
      tensorOneLocal (fun i ↦ stdQuditPauliUnitary (fun _ ↦ a i) (fun _ ↦ b i)) := by
  ext ψ y
  rw [tensorOneLocal_apply, stdQuditPauliUnitary_apply, stdQuditPauli_apply]
  rw [Finset.sum_eq_single (y - a)]
  · have hprod : ∏ i : ι,
        (stdQuditPauliUnitary (fun _ : Fin 1 ↦ a i) (fun _ : Fin 1 ↦ b i)
          (EuclideanSpace.single (fun _ : Fin 1 ↦ (y - a) i) 1)).ofLp (fun _ : Fin 1 ↦ y i) =
        AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b ⬝ᵥ y) := by
      have hterm : ∀ i : ι,
          (stdQuditPauliUnitary (fun _ : Fin 1 ↦ a i) (fun _ : Fin 1 ↦ b i)
            (EuclideanSpace.single (fun _ : Fin 1 ↦ (y - a) i) 1)).ofLp (fun _ : Fin 1 ↦ y i) =
          AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b i * y i) := by
        intro i
        simp only [stdQuditPauliUnitary_apply, stdQuditPauli_apply, single_ofLp_apply, Pi.sub_apply]
        have hdot : (fun _ : Fin 1 ↦ b i) ⬝ᵥ (fun _ ↦ y i) = b i * y i := by simp [dotProduct]
        have hsub : ((fun _ : Fin 1 ↦ y i) - (fun _ : Fin 1 ↦ a i)) = fun _ ↦ y i - a i := by
          ext; rfl
        simp only [hdot, hsub, ↓reduceIte, mul_one]
      rw [Finset.prod_congr rfl fun i _ ↦ hterm i]
      have hprod_sum : ∀ (s : Finset ι) (g : ι → ZMod 2),
          ∏ i ∈ s, AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (g i) =
            AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (∑ i ∈ s, g i) := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddChar.map_add_eq_mul]
      exact hprod_sum Finset.univ (fun i ↦ b i * y i)
    rw [hprod]
  · intro x _ hx
    have hex : ∃ i, x i ≠ y i - a i := by
      by_contra h; push Not at h; exact hx (funext h)
    obtain ⟨i, hi⟩ := hex
    have hprod : ∏ j : ι,
        (stdQuditPauliUnitary (fun _ : Fin 1 ↦ a j) (fun _ : Fin 1 ↦ b j)
          (EuclideanSpace.single (fun _ : Fin 1 ↦ x j) 1)).ofLp (fun _ : Fin 1 ↦ y j) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [stdQuditPauliUnitary_apply, stdQuditPauli_apply, single_ofLp_apply]
      have hne : (fun _ : Fin 1 ↦ y i) - (fun _ ↦ a i) ≠ (fun _ : Fin 1 ↦ x i) := fun h ↦
        hi (congrFun h 0).symm
      simp [hne]
    rw [hprod, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Extract single-qubit factors from a tensor-product equality `⊗_i f i = c • ⊗_i g i`. -/
theorem tensorOneLocal_eq_smul_imp_factors {f g : ι → UnitaryOp (ZMod 2) (Fin 1)}
    {c : ℂ} {hc : ‖c‖ = 1}
    (heq : tensorOneLocal f = smulUnitary c hc (tensorOneLocal g)) (i : ι) :
    ∃ (cᵢ : ℂ) (hcᵢ : ‖cᵢ‖ = 1), f i = smulUnitary cᵢ hcᵢ (g i) := by
  have hex_nz : ∀ j : ι, ∃ x y : ZMod 2,
      (f j (EuclideanSpace.single (fun _ ↦ x) 1)).ofLp (fun _ ↦ y) ≠ 0 := by
    intro j
    by_contra hall
    push Not at hall
    have h0 : f j (EuclideanSpace.single (fun _ ↦ 0) (1 : ℂ)) = 0 := by
      ext z; have hz : z = fun _ ↦ z 0 := by ext k; fin_cases k; rfl
      rw [hz]; exact hall 0 (z 0)
    have hnorm := (f j).norm_map (EuclideanSpace.single (fun _ ↦ 0) (1 : ℂ))
    rw [h0, norm_zero, norm_single_one] at hnorm
    norm_num at hnorm
  choose x₀ y₀ hxy₀ using hex_nz
  let C : ℂ := ∏ j ∈ Finset.univ.erase i,
    (f j (EuclideanSpace.single (fun _ ↦ x₀ j) 1)).ofLp (fun _ ↦ y₀ j)
  have hC : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxy₀ j
  let D : ℂ := ∏ j ∈ Finset.univ.erase i,
    (g j (EuclideanSpace.single (fun _ ↦ x₀ j) 1)).ofLp (fun _ ↦ y₀ j)
  let cᵢ : ℂ := c * D / C
  have hmat : ∀ u v : ZMod 2,
      (f i (EuclideanSpace.single (fun _ ↦ u) 1)).ofLp (fun _ ↦ v) =
        cᵢ * (g i (EuclideanSpace.single (fun _ ↦ u) 1)).ofLp (fun _ ↦ v) := by
    intro u v
    let x : ι → ZMod 2 := Function.update x₀ i u
    let y : ι → ZMod 2 := Function.update y₀ i v
    have h := congrArg (fun (U : UnitaryOp (ZMod 2) ι) ↦
      (U (EuclideanSpace.single x 1)).ofLp y) heq
    have hsingle : ∀ (hfun : ι → UnitaryOp (ZMod 2) (Fin 1)),
        (tensorOneLocal hfun (EuclideanSpace.single x 1)).ofLp y =
          ∏ j : ι, (hfun j (EuclideanSpace.single (fun _ ↦ x j) 1)).ofLp (fun _ ↦ y j) := by
      intro hfun
      rw [tensorOneLocal_apply, Finset.sum_eq_single x]
      · simp
      · intro z _ hzx; simp [hzx]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    simp only [smulUnitary_apply, PiLp.smul_apply, smul_eq_mul, hsingle] at h
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h
    have hx_i : x i = u := Function.update_self i u x₀
    have hy_i : y i = v := Function.update_self i v y₀
    have hCf : ∏ j ∈ Finset.univ.erase i,
        (f j (EuclideanSpace.single (fun _ ↦ x j) 1)).ofLp (fun _ ↦ y j) = C := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [x, y, hne]
    have hDg : ∏ j ∈ Finset.univ.erase i,
        (g j (EuclideanSpace.single (fun _ ↦ x j) 1)).ofLp (fun _ ↦ y j) = D := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [x, y, hne]
    rw [hx_i, hy_i, hCf, hDg] at h
    have hmul : (f i (EuclideanSpace.single (fun _ ↦ u) 1)).ofLp (fun _ ↦ v) * C =
        (c * D) * (g i (EuclideanSpace.single (fun _ ↦ u) 1)).ofLp (fun _ ↦ v) := by
      linear_combination h
    calc (f i (EuclideanSpace.single (fun _ ↦ u) 1)).ofLp (fun _ ↦ v)
        = ((f i (EuclideanSpace.single (fun _ ↦ u) 1)).ofLp (fun _ ↦ v) * C) / C := by
            rw [mul_div_cancel_right₀ _ hC]
      _ = ((c * D) * (g i (EuclideanSpace.single (fun _ ↦ u) 1)).ofLp (fun _ ↦ v)) / C := by
            rw [hmul]
      _ = cᵢ * (g i (EuclideanSpace.single (fun _ ↦ u) 1)).ofLp (fun _ ↦ v) := by
            simp only [cᵢ, mul_div_right_comm]
  have hact : ∀ ψ : QuditSpace (ZMod 2) (Fin 1), f i ψ = cᵢ • g i ψ := by
    intro ψ
    conv_lhs => rw [single_qubit_decomp ψ]
    conv_rhs => rw [single_qubit_decomp ψ]
    rw [map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_smul, map_smul, smul_comm]
    congr 1
    ext z
    have hz : z = fun _ ↦ z 0 := by ext k; fin_cases k; rfl
    rw [hz]; exact hmat u (z 0)
  have hcᵢ : ‖cᵢ‖ = 1 := by
    have h1 := (f i).norm_map (EuclideanSpace.single (fun _ ↦ 0) (1 : ℂ))
    have h2 := (g i).norm_map (EuclideanSpace.single (fun _ ↦ 0) (1 : ℂ))
    rw [hact, norm_smul, h2, norm_single_one, mul_one] at h1
    exact h1
  refine ⟨cᵢ, hcᵢ, ?_⟩
  apply LinearIsometryEquiv.ext; intro ψ
  rw [smulUnitary_apply]
  exact hact ψ

/-- Exact Clifford-hierarchy tensor factorization for 1-local circuits: for every `r ≥ 1`,
`⊗_i f i ∈ C_n^r` if and only if `f i ∈ C_1^r` for every qubit `i`. -/
theorem tensorOneLocal_mem_cliffordHierarchy_iff (r : ℕ) (hr : 1 ≤ r)
    (f : ι → UnitaryOp (ZMod 2) (Fin 1)) :
    tensorOneLocal f ∈ cliffordHierarchy ι r ↔ ∀ i : ι, f i ∈ cliffordHierarchy (Fin 1) r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k generalizing f with
  | zero =>
    constructor
    · rintro ⟨c, hc, a, b, heq⟩ i
      rw [stdQuditPauliUnitary_eq_tensorOneLocal] at heq
      obtain ⟨cᵢ, hcᵢ, hfi⟩ := tensorOneLocal_eq_smul_imp_factors heq i
      exact ⟨cᵢ, hcᵢ, fun _ ↦ a i, fun _ ↦ b i, hfi⟩
    · intro hall
      choose c hc a b hfi using hall
      have hf : f = fun i ↦ smulUnitary (c i) (hc i) (stdQuditPauliUnitary (a i) (b i)) :=
        funext hfi
      rw [hf, tensorOneLocal_smul]
      refine ⟨∏ i, c i, by rw [norm_prod]; exact Finset.prod_eq_one fun i _ ↦ hc i,
        fun i ↦ a i 0, fun i ↦ b i 0, ?_⟩
      congr 1
      rw [stdQuditPauliUnitary_eq_tensorOneLocal]
      congr 1; ext i ψ y
      have ha : a i = fun _ ↦ a i 0 := by ext k; fin_cases k; rfl
      have hb : b i = fun _ ↦ b i 0 := by ext k; fin_cases k; rfl
      rw [← ha, ← hb]
  | succ k ih =>
    constructor
    · intro h i P₁ hP₁
      obtain ⟨c₁, hc₁, a₁, b₁, rfl⟩ := hP₁
      rw [conjUnitary_smulUnitary_right, smulUnitary_mem_cliffordHierarchy_iff]
      let P : UnitaryOp (ZMod 2) ι :=
        stdQuditPauliUnitary (Pi.single i (a₁ 0)) (Pi.single i (b₁ 0))
      have hconj := h P (stdQuditPauliUnitary_mem_pauliGroup _ _)
      dsimp only [P] at hconj
      rw [stdQuditPauliUnitary_eq_tensorOneLocal, tensorOneLocal_conj] at hconj
      have hi := (ih _ (by omega)).mp hconj i
      have ha : (fun _ : Fin 1 ↦ (Pi.single i (a₁ 0) : ι → ZMod 2) i) = a₁ := by
        ext j; fin_cases j; simp
      have hb : (fun _ : Fin 1 ↦ (Pi.single i (b₁ 0) : ι → ZMod 2) i) = b₁ := by
        ext j; fin_cases j; simp
      rwa [ha, hb] at hi
    · intro hall P hP
      obtain ⟨c, hc, a, b, rfl⟩ := hP
      rw [conjUnitary_smulUnitary_right, smulUnitary_mem_cliffordHierarchy_iff,
        stdQuditPauliUnitary_eq_tensorOneLocal, tensorOneLocal_conj, ih _ (by omega)]
      intro i
      exact hall i _ (stdQuditPauliUnitary_mem_pauliGroup _ _)

/-- A unitary `U` is *1-local* if it decomposes as `⊗_i f i` of single-qubit gates. -/
@[expose] def IsOneLocal (U : UnitaryOp (ZMod 2) ι) : Prop :=
  ∃ f : ι → UnitaryOp (ZMod 2) (Fin 1), U = tensorOneLocal f

end TensorOneLocal

/-- The family of 1-local Clifford circuits on `ι` qubits. -/
@[expose] def oneLocalCliffordSet (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set (UnitaryOp (ZMod 2) ι) :=
  {U | IsOneLocal U ∧ U ∈ cliffordHierarchy ι 2}

section OneLocalCliffordSet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem oneLocalCliffordSet_comp {U V : UnitaryOp (ZMod 2) ι}
    (hU : U ∈ oneLocalCliffordSet ι) (hV : V ∈ oneLocalCliffordSet ι) :
    compUnitary U V ∈ oneLocalCliffordSet ι := by
  obtain ⟨⟨f, rfl⟩, hUc⟩ := hU
  obtain ⟨⟨g, rfl⟩, hVc⟩ := hV
  exact ⟨⟨fun i ↦ compUnitary (f i) (g i), (tensorOneLocal_comp f g).symm⟩,
    compUnitary_mem_clifford hUc hVc⟩

theorem oneLocalCliffordSet_refl :
    (LinearIsometryEquiv.refl ℂ _ : UnitaryOp (ZMod 2) ι) ∈ oneLocalCliffordSet ι :=
  ⟨⟨fun _ ↦ LinearIsometryEquiv.refl ℂ _, tensorOneLocal_refl.symm⟩,
    refl_mem_cliffordHierarchy 2⟩

end OneLocalCliffordSet

/-! ### 2. Section 4.1 Propositions (`prop:small-clifford-set`, `prop:clifford-split-taxonomy`) -/

section Section4Tools

variable {mX mZ ι : Type*} [Fintype mX] [Fintype mZ] [Fintype ι] [DecidableEq ι]

/-- **Section 4.1 Proposition** (`main.tex:466-480`): if a Clifford circuit `U ∈ C_n^2` is a
logical operator on a CSS code `Q`, then `U` conjugates every CSS stabilizer `X^a Z^b` to a CSS
stabilizer `X^{a'} Z^{b'}` (with `+1` phase, i.e., `m` even). -/
theorem clifford_logicalOp_conj_stabilizer (Q : CSSCode (ZMod 2) mX mZ ι)
    {U : UnitaryOp (ZMod 2) ι} (hU_cliff : U ∈ cliffordHierarchy ι 2)
    (hU_log : IsLogicalOp (cssCodespace Q) U)
    {a b : ι → ZMod 2} (ha : a ∈ Q.xStabilizer) (hb : b ∈ Q.zStabilizer) :
    ∃ a' ∈ Q.xStabilizer, ∃ b' ∈ Q.zStabilizer,
      conjUnitary U (stdQuditPauliUnitary a b) = stdQuditPauliUnitary a' b' := by
  have hstab_id : IsUnitaryLogicalIdentity (cssCodespace Q) (stdQuditPauliUnitary a b) := by
    intro u hu
    rw [stdQuditPauliUnitary_apply]
    exact stdQuditPauli_eq_self_of_mem_stabilizer Q ha hb hu
  have hconj_id : IsUnitaryLogicalIdentity (cssCodespace Q)
      (conjUnitary U (stdQuditPauliUnitary a b)) :=
    (isLogicalOp_iff_conj_unitaryLogicalIdentity (cssCodespace Q) U).mp hU_log _ hstab_id
  obtain ⟨c, hc, a', b', hconj_eq⟩ := hU_cliff _ (stdQuditPauliUnitary_mem_pauliGroup a b)
  have hc0 : c ≠ 0 := by intro hz; rw [hz, norm_zero] at hc; norm_num at hc
  have hact : ∀ u ∈ cssCodespace Q, stdQuditPauli a' b' u = c⁻¹ • u := by
    intro u hu
    have h1 := hconj_id u hu
    rw [hconj_eq, smulUnitary_apply, stdQuditPauliUnitary_apply] at h1
    have h2 := congrArg (c⁻¹ • ·) h1
    simpa [smul_smul, inv_mul_cancel₀ hc0] using h2
  obtain ⟨ha', hb', hcinv⟩ := (stdQuditPauli_acts_as_scalar_on_codespace_iff Q a' b' c⁻¹).mp hact
  have hc1 : c = 1 := inv_eq_one.mp hcinv
  refine ⟨a', ha', b', hb', ?_⟩
  rw [hconj_eq]
  apply LinearIsometryEquiv.ext; intro ψ; simp [hc1]

/-- A depth-1 circuit assigning a gate in `C_{P,H}` to each physical qubit. -/
abbrev SmallCliffordCircuit (ι : Type*) := ι → SmallClifford

/-- Unitary operator of a `SmallCliffordCircuit`. -/
noncomputable def SmallCliffordCircuit.toUnitary (v : SmallCliffordCircuit ι) :
    UnitaryOp (ZMod 2) ι :=
  tensorOneLocal (fun i ↦ (v i).toUnitary)

theorem SmallCliffordCircuit.toUnitary_eq (v : SmallCliffordCircuit ι) :
    v.toUnitary = tensorOneLocal (fun i ↦ (v i).toUnitary) := by rfl

theorem SmallCliffordCircuit.toUnitary_mem_oneLocalClifford (v : SmallCliffordCircuit ι) :
    v.toUnitary ∈ oneLocalCliffordSet ι :=
  ⟨⟨fun i ↦ (v i).toUnitary, rfl⟩,
    (tensorOneLocal_mem_cliffordHierarchy_iff 2 (by omega) _).mpr
      fun i ↦ (v i).toUnitary_mem_clifford⟩

/-- **Section 4.1 Definition** (`main.tex:512-514`): for a `SmallCliffordCircuit v` and a set
`K ⊆ C_{P,H}`, `gateSupport v K = {i | v i ∈ K}` (written `U_K` in the paper). -/
@[expose] def gateSupport (v : SmallCliffordCircuit ι) (K : Finset SmallClifford) : Finset ι :=
  Finset.univ.filter fun i ↦ v i ∈ K

omit [DecidableEq ι] in
theorem mem_gateSupport_iff (v : SmallCliffordCircuit ι) (K : Finset SmallClifford) (i : ι) :
    i ∈ gateSupport v K ↔ v i ∈ K := by
  simp [gateSupport]

/-- **1-local Clifford factorization** (`main.tex:487`): every 1-local Clifford circuit `U` factors
as `c • (v.toUnitary ∘ stdQuditPauliUnitary a b)` for a `SmallCliffordCircuit v` and Pauli
`stdQuditPauliUnitary a b`. -/
theorem oneLocalClifford_factorization {U : UnitaryOp (ZMod 2) ι}
    (hU : U ∈ oneLocalCliffordSet ι) :
    ∃ (v : SmallCliffordCircuit ι) (c : ℂ) (hc : ‖c‖ = 1) (a b : ι → ZMod 2),
      U = smulUnitary c hc (compUnitary v.toUnitary (stdQuditPauliUnitary a b)) := by
  obtain ⟨⟨f, rfl⟩, hcliff⟩ := hU
  have hall := (tensorOneLocal_mem_cliffordHierarchy_iff 2 (by omega) f).mp hcliff
  choose v c hc a b hfac using fun i ↦ exists_smallClifford_mul_pauli (hall i)
  refine ⟨v, ∏ i, c i, by rw [norm_prod]; exact Finset.prod_eq_one fun i _ ↦ hc i,
    fun i ↦ a i 0, fun i ↦ b i 0, ?_⟩
  have hf : f = fun i ↦ smulUnitary (c i) (hc i)
      (compUnitary (v i).toUnitary (stdQuditPauliUnitary (fun _ ↦ a i 0) (fun _ ↦ b i 0))) := by
    ext i ψ y
    have ha : a i = fun _ ↦ a i 0 := by ext k; fin_cases k; rfl
    have hb : b i = fun _ ↦ b i 0 := by ext k; fin_cases k; rfl
    rw [hfac i, ha, hb]
  rw [hf, tensorOneLocal_smul, tensorOneLocal_comp, ← stdQuditPauliUnitary_eq_tensorOneLocal]
  rfl

/-- Up-to-phase stabilizer preservation for a unitary `V` on a CSS code `Q`. -/
@[expose] def PreservesStabilizersUpToPhase (Q : CSSCode (ZMod 2) mX mZ ι)
    (V : UnitaryOp (ZMod 2) ι) : Prop :=
  ∀ a ∈ Q.xStabilizer, ∀ b ∈ Q.zStabilizer,
    ∃ (s : ℂ) (hs : ‖s‖ = 1), ∃ a' ∈ Q.xStabilizer, ∃ b' ∈ Q.zStabilizer,
      conjUnitary V (stdQuditPauliUnitary a b) = smulUnitary s hs (stdQuditPauliUnitary a' b')

/-- **Proposition `prop:small-clifford-set`, part 1** (`main.tex:483-499`): for `U = c • (V ∘ P)`
with `P` a Pauli circuit, `U` preserves stabilizers up to phase iff `V` does. -/
theorem smallClifford_preservesStabilizersUpToPhase_iff (Q : CSSCode (ZMod 2) mX mZ ι)
    (V : UnitaryOp (ZMod 2) ι) (c : ℂ) (hc : ‖c‖ = 1) (a₀ b₀ : ι → ZMod 2) :
    PreservesStabilizersUpToPhase Q
        (smulUnitary c hc (compUnitary V (stdQuditPauliUnitary a₀ b₀))) ↔
      PreservesStabilizersUpToPhase Q V := by
  constructor
  · intro h a ha b hb
    obtain ⟨s, hs, a', ha', b', hb', heq⟩ := h a ha b hb
    rw [conjUnitary_smulUnitary_left, conjUnitary_comp, stdQuditPauliUnitary_conj_zmod2,
      conjUnitary_smulUnitary_right] at heq
    let φ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b ⬝ᵥ a₀ + b₀ ⬝ᵥ a)
    have hφ : ‖φ‖ = 1 := norm_primitiveChar_zmod2 _
    have hφ0 : φ ≠ 0 := by intro hz; rw [hz, norm_zero] at hφ; norm_num at hφ
    refine ⟨φ⁻¹ * s, by rw [norm_mul, norm_inv, hφ, hs, inv_one, mul_one], a', ha', b', hb', ?_⟩
    apply LinearIsometryEquiv.ext; intro ψ
    rw [smulUnitary_apply]
    have h1 := congrArg (fun (W : UnitaryOp (ZMod 2) ι) ↦ φ⁻¹ • W ψ) heq
    simp only [smulUnitary_apply, smul_smul] at h1
    change (φ⁻¹ * φ) • conjUnitary V (stdQuditPauliUnitary a b) ψ =
      (φ⁻¹ * s) • stdQuditPauliUnitary a' b' ψ at h1
    rwa [inv_mul_cancel₀ hφ0, one_smul] at h1
  · intro h a ha b hb
    obtain ⟨s, hs, a', ha', b', hb', heq⟩ := h a ha b hb
    rw [conjUnitary_smulUnitary_left, conjUnitary_comp, stdQuditPauliUnitary_conj_zmod2,
      conjUnitary_smulUnitary_right, heq, smulUnitary_smulUnitary]
    exact ⟨_, _, a', ha', b', hb', rfl⟩

/-- **Proposition `prop:small-clifford-set`, part 2** (`main.tex:483-499`): if a 1-local Clifford
`U = c • (V ∘ P)` is an exact logical operator, then `V` preserves stabilizers up to phase. -/
theorem smallClifford_isLogicalOp_imp_preservesUpToPhase (Q : CSSCode (ZMod 2) mX mZ ι)
    (v : SmallCliffordCircuit ι) (c : ℂ) (hc : ‖c‖ = 1) (a₀ b₀ : ι → ZMod 2)
    (hlog : IsLogicalOp (cssCodespace Q)
      (smulUnitary c hc (compUnitary v.toUnitary (stdQuditPauliUnitary a₀ b₀)))) :
    PreservesStabilizersUpToPhase Q v.toUnitary := by
  have hcliff : smulUnitary c hc (compUnitary v.toUnitary (stdQuditPauliUnitary a₀ b₀)) ∈
      cliffordHierarchy ι 2 := by
    rw [smulUnitary_mem_cliffordHierarchy_iff]
    exact compUnitary_mem_clifford v.toUnitary_mem_oneLocalClifford.2
      (cliffordHierarchy_mono (by omega : 1 ≤ 2) (stdQuditPauliUnitary_mem_pauliGroup _ _))
  rw [← smallClifford_preservesStabilizersUpToPhase_iff Q v.toUnitary c hc a₀ b₀]
  intro a ha b hb
  obtain ⟨a', ha', b', hb', heq⟩ := clifford_logicalOp_conj_stabilizer Q hcliff hlog ha hb
  exact ⟨1, norm_one, a', ha', b', hb', by simpa using heq⟩

/-- **Proposition `prop:small-clifford-set`, part 3 (sharp Pauli-corrected converse)**
(`main.tex:483-499`): if a unitary `V` preserves CSS stabilizers up to phase, then there exists a
Pauli circuit `stdQuditPauliUnitary a₀ b₀` such that `V ∘ stdQuditPauliUnitary a₀ b₀` is an exact
logical operator on `Q`. -/
theorem exists_pauli_comp_isLogicalOp_of_preservesUpToPhase (Q : CSSCode (ZMod 2) mX mZ ι)
    {V : UnitaryOp (ZMod 2) ι} (hpres : PreservesStabilizersUpToPhase Q V) :
    ∃ a₀ b₀ : ι → ZMod 2,
      IsLogicalOp (cssCodespace Q) (compUnitary V (stdQuditPauliUnitary a₀ b₀)) := by
  have hsign_of_stab : ∀ (a : ι → ZMod 2) (ha : a ∈ Q.xStabilizer)
      (b : ι → ZMod 2) (hb : b ∈ Q.zStabilizer),
      ∃ (t : ZMod 2), ∃ a' ∈ Q.xStabilizer, ∃ b' ∈ Q.zStabilizer,
        conjUnitary V (stdQuditPauliUnitary a b) =
          smulUnitary (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) t)
            (norm_primitiveChar_zmod2 t) (stdQuditPauliUnitary a' b') := by
    intro a ha b hb
    obtain ⟨s, hs, a', ha', b', hb', heq⟩ := hpres a ha b hb
    have hab_dot : b ⬝ᵥ a = 0 :=
      (Submodule.mem_euclideanDual'.mp (Q.euclideanDual_zCode.symm ▸ hb)) a
        (Q.xStabilizer_le_zCode ha)
    have hab'_dot : b' ⬝ᵥ a' = 0 :=
      (Submodule.mem_euclideanDual'.mp (Q.euclideanDual_zCode.symm ▸ hb')) a'
        (Q.xStabilizer_le_zCode ha')
    have hP2 : compUnitary (stdQuditPauliUnitary a b) (stdQuditPauliUnitary a b) =
        LinearIsometryEquiv.refl ℂ _ := by
      rw [stdQuditPauliUnitary_comp_zmod2]
      have ha2 : a + a = 0 := by ext i; exact CharTwo.add_self_eq_zero _
      have hb2 : b + b = 0 := by ext i; exact CharTwo.add_self_eq_zero _
      apply LinearIsometryEquiv.ext; intro ψ
      simp [hab_dot, ha2, hb2]
    have hP'2 : compUnitary (stdQuditPauliUnitary a' b') (stdQuditPauliUnitary a' b') =
        LinearIsometryEquiv.refl ℂ _ := by
      rw [stdQuditPauliUnitary_comp_zmod2]
      have ha2 : a' + a' = 0 := by ext i; exact CharTwo.add_self_eq_zero _
      have hb2 : b' + b' = 0 := by ext i; exact CharTwo.add_self_eq_zero _
      apply LinearIsometryEquiv.ext; intro ψ
      simp [hab'_dot, ha2, hb2]
    have hsq : conjUnitary V (compUnitary (stdQuditPauliUnitary a b) (stdQuditPauliUnitary a b)) =
        smulUnitary (s * s) (by rw [norm_mul, hs, mul_one])
          (compUnitary (stdQuditPauliUnitary a' b') (stdQuditPauliUnitary a' b')) := by
      rw [conjUnitary_mul, heq, compUnitary_smulUnitary_left, compUnitary_smulUnitary_right,
        smulUnitary_smulUnitary]
    rw [hP2, hP'2, conjUnitary_refl_right] at hsq
    have h1 := congrArg (fun (W : UnitaryOp (ZMod 2) ι) ↦
      (W (EuclideanSpace.single 0 (1 : ℂ))).ofLp 0) hsq
    have hrefl : ((LinearIsometryEquiv.refl ℂ (QuditSpace (ZMod 2) ι))
        (EuclideanSpace.single (0 : ι → ZMod 2) (1 : ℂ))).ofLp 0 = 1 := by
      change (EuclideanSpace.single (0 : ι → ZMod 2) (1 : ℂ)).ofLp 0 = 1
      simp
    simp only [smulUnitary_apply, PiLp.smul_apply, smul_eq_mul, hrefl, mul_one] at h1
    have hfac : (s - 1) * (s + 1) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp hfac with h | h
    · refine ⟨0, a', ha', b', hb', ?_⟩
      have hs1 : s = 1 := sub_eq_zero.mp h
      rw [heq]; apply LinearIsometryEquiv.ext; intro ψ; simp [hs1]
    · refine ⟨1, a', ha', b', hb', ?_⟩
      have hs1 : s = -1 := eq_neg_of_add_eq_zero_left h
      rw [heq]; apply LinearIsometryEquiv.ext; intro ψ; simp [hs1, primitiveChar_zmod2_one]
  choose tX aX' haX' bX' hbX' hconjX using fun a : Q.xStabilizer ↦
    hsign_of_stab a.1 a.2 0 Q.zStabilizer.zero_mem
  choose tZ aZ' haZ' bZ' hbZ' hconjZ using fun b : Q.zStabilizer ↦
    hsign_of_stab 0 Q.xStabilizer.zero_mem b.1 b.2
  have hchar_inj : ∀ x y : ZMod 2,
      AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) x =
      AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) y → x = y := by
    intro x y h
    rw [primitiveChar_zmod2_apply, primitiveChar_zmod2_apply] at h
    rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl
    · rfl
    · simp at h; norm_num at h
    · simp at h; norm_num at h
    · rfl
  have htX_add : ∀ x y : Q.xStabilizer, tX (x + y) = tX x + tX y := by
    intro x y
    have hmul : stdQuditPauliUnitary (x + y : Q.xStabilizer).1 0 =
        compUnitary (stdQuditPauliUnitary x.1 0) (stdQuditPauliUnitary y.1 0) := by
      rw [stdQuditPauliUnitary_comp_zmod2]
      apply LinearIsometryEquiv.ext; intro ψ; simp
    have h1 := congrArg (conjUnitary V) hmul
    rw [hconjX (x + y), conjUnitary_mul, hconjX x, hconjX y, compUnitary_smulUnitary_left,
      compUnitary_smulUnitary_right, stdQuditPauliUnitary_comp_zmod2] at h1
    have hdot0 : bX' y ⬝ᵥ aX' x = 0 :=
      (Submodule.mem_euclideanDual'.mp (Q.euclideanDual_zCode.symm ▸ hbX' y)) (aX' x)
        (Q.xStabilizer_le_zCode (haX' x))
    rw [smulUnitary_smulUnitary, smulUnitary_smulUnitary] at h1
    have ⟨hc_eq, _, _⟩ := smul_stdQuditPauliUnitary_injective h1
    rw [hdot0, AddChar.map_zero_eq_one, mul_one, ← AddChar.map_add_eq_mul] at hc_eq
    exact hchar_inj _ _ hc_eq
  have htZ_add : ∀ x y : Q.zStabilizer, tZ (x + y) = tZ x + tZ y := by
    intro x y
    have hmul : stdQuditPauliUnitary 0 (x + y : Q.zStabilizer).1 =
        compUnitary (stdQuditPauliUnitary 0 x.1) (stdQuditPauliUnitary 0 y.1) := by
      rw [stdQuditPauliUnitary_comp_zmod2]
      apply LinearIsometryEquiv.ext; intro ψ; simp
    have h1 := congrArg (conjUnitary V) hmul
    rw [hconjZ (x + y), conjUnitary_mul, hconjZ x, hconjZ y, compUnitary_smulUnitary_left,
      compUnitary_smulUnitary_right, stdQuditPauliUnitary_comp_zmod2] at h1
    have hdot0 : bZ' y ⬝ᵥ aZ' x = 0 :=
      (Submodule.mem_euclideanDual'.mp (Q.euclideanDual_zCode.symm ▸ hbZ' y)) (aZ' x)
        (Q.xStabilizer_le_zCode (haZ' x))
    rw [smulUnitary_smulUnitary, smulUnitary_smulUnitary] at h1
    have ⟨hc_eq, _, _⟩ := smul_stdQuditPauliUnitary_injective h1
    rw [hdot0, AddChar.map_zero_eq_one, mul_one, ← AddChar.map_add_eq_mul] at hc_eq
    exact hchar_inj _ _ hc_eq
  let φX : Q.xStabilizer →ₗ[ZMod 2] ZMod 2 :=
    { toFun := tX
      map_add' := htX_add
      map_smul' := fun r x ↦ by
        rcases zmod2_cases r with rfl | rfl
        · have h0 : tX 0 = 0 := by
            have := htX_add 0 0; rw [zero_add] at this
            simpa [CharTwo.add_self_eq_zero] using this
          simp [h0]
        · simp }
  let φZ : Q.zStabilizer →ₗ[ZMod 2] ZMod 2 :=
    { toFun := tZ
      map_add' := htZ_add
      map_smul' := fun r x ↦ by
        rcases zmod2_cases r with rfl | rfl
        · have h0 : tZ 0 = 0 := by
            have := htZ_add 0 0; rw [zero_add] at this
            simpa [CharTwo.add_self_eq_zero] using this
          simp [h0]
        · simp }
  obtain ⟨pX, hpX⟩ := Q.xStabilizer.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  obtain ⟨pZ, hpZ⟩ := Q.zStabilizer.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let b₀ : ι → ZMod 2 := fun i ↦ (φX.comp pX) (Pi.single i 1)
  let a₀ : ι → ZMod 2 := fun i ↦ (φZ.comp pZ) (Pi.single i 1)
  have hb₀_dot : ∀ a : Q.xStabilizer, b₀ ⬝ᵥ a.1 = tX a := by
    intro a
    have ha_sum : a.1 = ∑ i : ι, a.1 i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Pi.single_apply]
    have hval : (φX.comp pX) a.1 = tX a := by
      have := congrArg φX (LinearMap.congr_fun hpX a)
      simpa [φX] using this
    conv_rhs => rw [← hval, ha_sum, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, b₀, mul_comm]
  have ha₀_dot : ∀ b : Q.zStabilizer, b.1 ⬝ᵥ a₀ = tZ b := by
    intro b
    have hb_sum : b.1 = ∑ i : ι, b.1 i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Pi.single_apply]
    have hval : (φZ.comp pZ) b.1 = tZ b := by
      have := congrArg φZ (LinearMap.congr_fun hpZ b)
      simpa [φZ] using this
    conv_rhs => rw [← hval, hb_sum, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, a₀]
  refine ⟨a₀, b₀, ?_⟩
  let U := compUnitary V (stdQuditPauliUnitary a₀ b₀)
  have hU_symm_log : IsLogicalOp (cssCodespace Q) U.symm := by
    intro ψ hψ
    rw [mem_cssCodespace_iff_stabilized]
    have hfix : ∀ (a : ι → ZMod 2) (b : ι → ZMod 2),
        IsUnitaryLogicalIdentity (cssCodespace Q) (conjUnitary U (stdQuditPauliUnitary a b)) →
        stdQuditPauli a b (U.symm ψ) = U.symm ψ := by
      intro a b hconj
      have h1 := hconj ψ hψ
      have h2 := congrArg U.symm h1
      simpa [conjUnitary_apply, stdQuditPauliUnitary_apply] using h2
    refine ⟨fun a ha ↦ hfix a 0 ?_, fun b hb ↦ hfix 0 b ?_⟩
    · simp only [U, conjUnitary_comp, stdQuditPauliUnitary_conj_zmod2, zero_dotProduct, zero_add,
        conjUnitary_smulUnitary_right, hconjX ⟨a, ha⟩, smulUnitary_smulUnitary]
      intro u hu
      have hsum : b₀ ⬝ᵥ a + tX ⟨a, ha⟩ = 0 := by
        rw [hb₀_dot ⟨a, ha⟩]; exact CharTwo.add_self_eq_zero _
      simp only [smulUnitary_apply, ← AddChar.map_add_eq_mul, hsum, AddChar.map_zero_eq_one,
        one_smul, stdQuditPauliUnitary_apply]
      exact stdQuditPauli_eq_self_of_mem_stabilizer Q (haX' ⟨a, ha⟩) (hbX' ⟨a, ha⟩) hu
    · simp only [U, conjUnitary_comp, stdQuditPauliUnitary_conj_zmod2, dotProduct_zero, add_zero,
        conjUnitary_smulUnitary_right, hconjZ ⟨b, hb⟩, smulUnitary_smulUnitary]
      intro u hu
      have hsum : b ⬝ᵥ a₀ + tZ ⟨b, hb⟩ = 0 := by
        rw [ha₀_dot ⟨b, hb⟩]; exact CharTwo.add_self_eq_zero _
      simp only [smulUnitary_apply, ← AddChar.map_add_eq_mul, hsum, AddChar.map_zero_eq_one,
        one_smul, stdQuditPauliUnitary_apply]
      exact stdQuditPauli_eq_self_of_mem_stabilizer Q (haZ' ⟨b, hb⟩) (hbZ' ⟨b, hb⟩) hu
  exact (isLogicalOp_symm_iff (cssCodespace Q) U).mp hU_symm_log

/-- **Counterexample to the literal exact-logicality equivalence in Proposition
`prop:small-clifford-set`** (`main.tex:484`): on the `⟦7, 1, 3⟧` Steane code, the single-qubit
Pauli `U = X₀` is a 1-local Clifford circuit whose `C_{P,H}` factor is `V = I^{\otimes 7}`. Here
`V` is an exact logical operator, whereas `U` is not (it flips a `Z`-stabilizer supported on site
`0`). -/
theorem counterexample_smallCliffordSet_exact_iff :
    ∃ (v : SmallCliffordCircuit (Fin 7)) (a b : Fin 7 → ZMod 2),
      (∀ i, v i = .I) ∧
      compUnitary v.toUnitary (stdQuditPauliUnitary a b) ∈ oneLocalCliffordSet (Fin 7) ∧
      IsLogicalOp (cssCodespace steaneCSSCode) v.toUnitary ∧
      ¬ IsLogicalOp (cssCodespace steaneCSSCode)
        (compUnitary v.toUnitary (stdQuditPauliUnitary a b)) := by
  let v : SmallCliffordCircuit (Fin 7) := fun _ ↦ .I
  let a : Fin 7 → ZMod 2 := Pi.single 0 1
  let U : UnitaryOp (ZMod 2) (Fin 7) := compUnitary v.toUnitary (stdQuditPauliUnitary a 0)
  have hv : v.toUnitary = LinearIsometryEquiv.refl ℂ _ := by
    simp only [SmallCliffordCircuit.toUnitary, v, SmallClifford.toUnitary_I, tensorOneLocal_refl]
  have hU_mem : U ∈ oneLocalCliffordSet (Fin 7) :=
    oneLocalCliffordSet_comp v.toUnitary_mem_oneLocalClifford
      ⟨⟨fun i ↦ stdQuditPauliUnitary (fun _ ↦ a i) (fun _ ↦ 0),
          stdQuditPauliUnitary_eq_tensorOneLocal _ _⟩,
        cliffordHierarchy_mono (by omega : 1 ≤ 2) (stdQuditPauliUnitary_mem_pauliGroup _ _)⟩
  have hv_log : IsLogicalOp (cssCodespace steaneCSSCode) v.toUnitary := by
    intro ψ hψ; rwa [hv]
  have hU_not : ¬ IsLogicalOp (cssCodespace steaneCSSCode) U := by
    intro hlog
    have hU_eq : U = stdQuditPauliUnitary a 0 := by
      dsimp only [U]; rw [hv, compUnitary_refl_left]
    have hrow0 : steaneParityCheck 0 ∈ steaneCSSCode.zStabilizer :=
      Matrix.row_mem_generatedBy steaneParityCheck 0
    have hstab : IsUnitaryLogicalIdentity (cssCodespace steaneCSSCode)
        (stdQuditPauliUnitary 0 (steaneParityCheck 0)) := by
      intro u hu
      rw [stdQuditPauliUnitary_apply]
      exact stdQuditPauli_z_eq_self_of_mem_cssCodespace steaneCSSCode hrow0 hu
    have hconj := (isLogicalOp_iff_conj_unitaryLogicalIdentity
      (cssCodespace steaneCSSCode) U).mp hlog _ hstab
    rw [hU_eq, stdQuditPauliUnitary_conj_zmod2] at hconj
    have hdot : steaneParityCheck 0 ⬝ᵥ a + (0 : Fin 7 → ZMod 2) ⬝ᵥ 0 = 1 := by
      simp only [a, dotProduct_single, mul_one, zero_dotProduct, add_zero]
      decide
    obtain ⟨ψ, hψ, hψ0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (cssCodespace_ne_bot steaneCSSCode)
    have h1 := hconj ψ hψ
    rw [smulUnitary_apply, hdot, primitiveChar_zmod2_one, neg_one_smul, stdQuditPauliUnitary_apply,
      stdQuditPauli_z_eq_self_of_mem_cssCodespace steaneCSSCode hrow0 hψ] at h1
    have h2 : (2 : ℂ) • ψ = 0 := by
      calc (2 : ℂ) • ψ = ψ + ψ := two_smul ℂ ψ
        _ = (-ψ) + ψ := by nth_rw 1 [← h1]
        _ = 0 := neg_add_cancel ψ
    exact hψ0 ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  exact ⟨v, a, 0, fun _ ↦ rfl, hU_mem, hv_log, hU_not⟩

/-- **Section 4.1 Example** (`main.tex:516-518`): for `U = P ⊗ (X Z H) ⊗ PH ⊗ H`, the canonical
`C_{P,H}` circuit is `v = ![.P, .H, .PH, .H]` with `U_H = {1, 3}` (1-indexed `{2, 4}`) and
`U_{P,H} = {0, 1, 3}` (1-indexed `{1, 2, 4}`). -/
theorem example_smallClifford_gateSupport :
    let v : SmallCliffordCircuit (Fin 4) := ![.P, .H, .PH, .H]
    gateSupport v {.H} = {1, 3} ∧ gateSupport v {.P, .H} = {0, 1, 3} := by
  decide

/-- Conjugation of an arbitrary binary `X`-Pauli `stdQuditPauliUnitary a 0` by a
`SmallCliffordCircuit v`. -/
theorem conjUnitary_smallClifford_x (v : SmallCliffordCircuit ι) (a : ι → ZMod 2) :
    ∃ (c : ℂ) (hc : ‖c‖ = 1),
      conjUnitary v.toUnitary (stdQuditPauliUnitary a 0) =
        smulUnitary c hc (stdQuditPauliUnitary
          (restrictVec (gateSupport v {.I, .P, .HP, .PHP}) a)
          (restrictVec (gateSupport v {.P, .HP, .PH, .H}) a)) := by
  have hsite : ∀ i : ι, ∃ (cᵢ : ℂ) (hcᵢ : ‖cᵢ‖ = 1),
      conjUnitary (v i).toUnitary (stdQuditPauliUnitary (fun _ ↦ a i) (fun _ ↦ 0)) =
        smulUnitary cᵢ hcᵢ (stdQuditPauliUnitary
          (fun _ ↦ restrictVec (gateSupport v {.I, .P, .HP, .PHP}) a i)
          (fun _ ↦ restrictVec (gateSupport v {.P, .HP, .PH, .H}) a i)) := by
    intro i
    rcases zmod2_cases (a i) with hai | hai
    · refine ⟨1, norm_one, ?_⟩
      have h0 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) = 0 := rfl
      simp only [restrictVec_apply, hai, ite_self, h0, stdQuditPauliUnitary_zero,
        conjUnitary_refl_right, smulUnitary_one]
    · obtain ⟨cᵢ, hcᵢ, hX⟩ := (v i).conj_X
      refine ⟨cᵢ, hcᵢ, ?_⟩
      have ha1 : (fun _ : Fin 1 ↦ a i) = fun _ ↦ 1 := by ext; exact hai
      rw [ha1, ← gateX1_eq, hX]
      congr 1; congr 1
      · ext _; cases hvi : v i <;>
          simp [restrictVec_apply, gateSupport, hvi, hai]
      · ext _; cases hvi : v i <;>
          simp [restrictVec_apply, gateSupport, hvi, hai]
  choose c hc hsite_eq using hsite
  refine ⟨∏ i, c i, by rw [norm_prod]; exact Finset.prod_eq_one fun i _ ↦ hc i, ?_⟩
  rw [SmallCliffordCircuit.toUnitary, stdQuditPauliUnitary_eq_tensorOneLocal a 0,
    tensorOneLocal_conj]
  have hf : (fun i ↦ conjUnitary (v i).toUnitary
        (stdQuditPauliUnitary (fun _ ↦ a i) (fun _ ↦ (0 : ι → ZMod 2) i))) =
      fun i ↦ smulUnitary (c i) (hc i) (stdQuditPauliUnitary
        (fun _ ↦ restrictVec (gateSupport v {.I, .P, .HP, .PHP}) a i)
        (fun _ ↦ restrictVec (gateSupport v {.P, .HP, .PH, .H}) a i)) :=
    funext hsite_eq
  rw [hf, tensorOneLocal_smul, ← stdQuditPauliUnitary_eq_tensorOneLocal]

/-- Conjugation of an arbitrary binary `Z`-Pauli `stdQuditPauliUnitary 0 b` by a
`SmallCliffordCircuit v`. -/
theorem conjUnitary_smallClifford_z (v : SmallCliffordCircuit ι) (b : ι → ZMod 2) :
    ∃ (c : ℂ) (hc : ‖c‖ = 1),
      conjUnitary v.toUnitary (stdQuditPauliUnitary 0 b) =
        smulUnitary c hc (stdQuditPauliUnitary
          (restrictVec (gateSupport v {.HP, .PHP, .PH, .H}) b)
          (restrictVec (gateSupport v {.I, .P, .PHP, .PH}) b)) := by
  have hsite : ∀ i : ι, ∃ (cᵢ : ℂ) (hcᵢ : ‖cᵢ‖ = 1),
      conjUnitary (v i).toUnitary (stdQuditPauliUnitary (fun _ ↦ 0) (fun _ ↦ b i)) =
        smulUnitary cᵢ hcᵢ (stdQuditPauliUnitary
          (fun _ ↦ restrictVec (gateSupport v {.HP, .PHP, .PH, .H}) b i)
          (fun _ ↦ restrictVec (gateSupport v {.I, .P, .PHP, .PH}) b i)) := by
    intro i
    rcases zmod2_cases (b i) with hbi | hbi
    · refine ⟨1, norm_one, ?_⟩
      have h0 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) = 0 := rfl
      simp only [restrictVec_apply, hbi, ite_self, h0, stdQuditPauliUnitary_zero,
        conjUnitary_refl_right, smulUnitary_one]
    · obtain ⟨cᵢ, hcᵢ, hZ⟩ := (v i).conj_Z
      refine ⟨cᵢ, hcᵢ, ?_⟩
      have hb1 : (fun _ : Fin 1 ↦ b i) = fun _ ↦ 1 := by ext; exact hbi
      rw [hb1, ← gateZ1_eq, hZ]
      congr 1; congr 1
      · ext _; cases hvi : v i <;>
          simp [restrictVec_apply, gateSupport, hvi, hbi]
      · ext _; cases hvi : v i <;>
          simp [restrictVec_apply, gateSupport, hvi, hbi]
  choose c hc hsite_eq using hsite
  refine ⟨∏ i, c i, by rw [norm_prod]; exact Finset.prod_eq_one fun i _ ↦ hc i, ?_⟩
  rw [SmallCliffordCircuit.toUnitary, stdQuditPauliUnitary_eq_tensorOneLocal 0 b,
    tensorOneLocal_conj]
  have hf : (fun i ↦ conjUnitary (v i).toUnitary
        (stdQuditPauliUnitary (fun _ ↦ (0 : ι → ZMod 2) i) (fun _ ↦ b i))) =
      fun i ↦ smulUnitary (c i) (hc i) (stdQuditPauliUnitary
        (fun _ ↦ restrictVec (gateSupport v {.HP, .PHP, .PH, .H}) b i)
        (fun _ ↦ restrictVec (gateSupport v {.I, .P, .PHP, .PH}) b i)) :=
    funext hsite_eq
  rw [hf, tensorOneLocal_smul, ← stdQuditPauliUnitary_eq_tensorOneLocal]

/-- **Proposition `prop:clifford-split-taxonomy`** (`main.tex:522-543`), stated directly for any
`SmallCliffordCircuit v` preserving stabilizers up to phase: all four restriction inclusions
(`eq:cliff-ab`, `eq:cliff-aa`, `eq:cliff-ba`, `eq:cliff-bb`) hold. -/
theorem clifford_split_taxonomy_of_preserves (Q : CSSCode (ZMod 2) mX mZ ι)
    {v : SmallCliffordCircuit ι} (hpres : PreservesStabilizersUpToPhase Q v.toUnitary) :
    (∀ a ∈ Q.xStabilizer, restrictVec (gateSupport v {.P, .HP, .PH, .H}) a ∈ Q.zStabilizer) ∧
    (∀ a ∈ Q.xStabilizer, restrictVec (gateSupport v {.PH, .H}) a ∈ Q.xStabilizer) ∧
    (∀ b ∈ Q.zStabilizer, restrictVec (gateSupport v {.HP, .PHP, .PH, .H}) b ∈ Q.xStabilizer) ∧
    (∀ b ∈ Q.zStabilizer, restrictVec (gateSupport v {.HP, .H}) b ∈ Q.zStabilizer) := by
  have hX : ∀ a ∈ Q.xStabilizer,
      restrictVec (gateSupport v {.P, .HP, .PH, .H}) a ∈ Q.zStabilizer ∧
      restrictVec (gateSupport v {.PH, .H}) a ∈ Q.xStabilizer := by
    intro a ha
    obtain ⟨s, hs, a', ha', b', hb', h1⟩ := hpres a ha 0 Q.zStabilizer.zero_mem
    obtain ⟨c, hc, h2⟩ := conjUnitary_smallClifford_x v a
    have ⟨_, hax, hbz⟩ := smul_stdQuditPauliUnitary_injective (h1.symm.trans h2)
    have hcomp : restrictVec (gateSupport v {.PH, .H}) a =
        a + restrictVec (gateSupport v {.I, .P, .HP, .PHP}) a := by
      ext i
      cases hvi : v i <;> simp [restrictVec_apply, gateSupport, hvi, CharTwo.add_self_eq_zero]
    exact ⟨hbz ▸ hb', hcomp ▸ Q.xStabilizer.add_mem ha (hax ▸ ha')⟩
  have hZ : ∀ b ∈ Q.zStabilizer,
      restrictVec (gateSupport v {.HP, .PHP, .PH, .H}) b ∈ Q.xStabilizer ∧
      restrictVec (gateSupport v {.HP, .H}) b ∈ Q.zStabilizer := by
    intro b hb
    obtain ⟨s, hs, a', ha', b', hb', h1⟩ := hpres 0 Q.xStabilizer.zero_mem b hb
    obtain ⟨c, hc, h2⟩ := conjUnitary_smallClifford_z v b
    have ⟨_, hax, hbz⟩ := smul_stdQuditPauliUnitary_injective (h1.symm.trans h2)
    have hcomp : restrictVec (gateSupport v {.HP, .H}) b =
        b + restrictVec (gateSupport v {.I, .P, .PHP, .PH}) b := by
      ext i
      cases hvi : v i <;> simp [restrictVec_apply, gateSupport, hvi, CharTwo.add_self_eq_zero]
    exact ⟨hax ▸ ha', hcomp ▸ Q.zStabilizer.add_mem hb (hbz ▸ hb')⟩
  exact ⟨fun a ha ↦ (hX a ha).1, fun a ha ↦ (hX a ha).2,
    fun b hb ↦ (hZ b hb).1, fun b hb ↦ (hZ b hb).2⟩

/-- **Proposition `prop:clifford-split-taxonomy`** (`main.tex:522-543`): every 1-local Clifford
logical operator `U` on `Q` factors into `v : SmallCliffordCircuit ι` (followed by a Pauli and
global phase) satisfying the four stabilizer restriction relations. -/
theorem clifford_split_taxonomy (Q : CSSCode (ZMod 2) mX mZ ι)
    {U : UnitaryOp (ZMod 2) ι} (hU_mem : U ∈ oneLocalCliffordSet ι)
    (hU_log : IsLogicalOp (cssCodespace Q) U) :
    ∃ (v : SmallCliffordCircuit ι) (c : ℂ) (hc : ‖c‖ = 1) (a₀ b₀ : ι → ZMod 2),
      U = smulUnitary c hc (compUnitary v.toUnitary (stdQuditPauliUnitary a₀ b₀)) ∧
      (∀ a ∈ Q.xStabilizer, restrictVec (gateSupport v {.P, .HP, .PH, .H}) a ∈ Q.zStabilizer) ∧
      (∀ a ∈ Q.xStabilizer, restrictVec (gateSupport v {.PH, .H}) a ∈ Q.xStabilizer) ∧
      (∀ b ∈ Q.zStabilizer, restrictVec (gateSupport v {.HP, .PHP, .PH, .H}) b ∈ Q.xStabilizer) ∧
      (∀ b ∈ Q.zStabilizer, restrictVec (gateSupport v {.HP, .H}) b ∈ Q.zStabilizer) := by
  obtain ⟨v, c, hc, a₀, b₀, rfl⟩ := oneLocalClifford_factorization hU_mem
  have hpres := smallClifford_isLogicalOp_imp_preservesUpToPhase Q v c hc a₀ b₀ hU_log
  obtain ⟨h1, h2, h3, h4⟩ := clifford_split_taxonomy_of_preserves Q hpres
  exact ⟨v, c, hc, a₀, b₀, rfl, h1, h2, h3, h4⟩

end Section4Tools

end Papers.arxiv_2502_13889
