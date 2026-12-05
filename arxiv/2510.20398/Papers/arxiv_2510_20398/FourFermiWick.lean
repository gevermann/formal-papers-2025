module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2510_20398.FourFermiPfaffian

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Four-Fermi Action, Swap Duality, and Pfaffian–Wick Representation

Formalizes `Z_⊥` (`arXiv:2510.20398v1`, Section 5.4 and Appendix C), copy-flavour swap duality,
`p = 1` / `m = 1` degeneracies, and the Pfaffian–Wick exponential-derivative representation.

## Main declarations

* `bbDot`, `ffDot`, `bfDot`, `transFourFermiAction`, `transPartitionFnRing`, `transPartitionFn`,
  `transPartitionFn_zero`.
* `transPartitionFnRing_swap`, `transPartitionFn_swap`, `transPartitionFn_one_left`,
  `transPartitionFn_one_right`.
* `expDiffOp`, `fourFermiDiffOp`, `evalAtFree`, `expDiffOp_exp_bilinear`,
  `transPartitionFnRing_eq_diffOp_pfaffian`, `transPartitionFn_eq_diffOp_pfaffian`.

## Source correspondence & errata

* `arXiv:2510.20398v1`, Section 5.4 (`main.tex:914-987`) and Appendix C (`main.tex:2275-2290`).
* Errata: None in this module (see `FourFermiPolynomials.lean` for Erratum 2 on `main.tex:994`).
-/

public section

namespace Papers.arxiv_2510_20398

/-! ### 1. Four-Fermi Action and Partition Function -/

section FourFermiAction

noncomputable section

private lemma copyIdx_lt {p m : ℕ} (a : Fin m) (i : Fin p) : a.1 * p + i.1 < p * m := by
  nlinarith [a.2, i.2]

private lemma ι_piSingle_eq_of_val {R : Type*} [CommRing R] {n a b : ℕ} (ha : a < n)
    (hb : b < n) (h : a = b) :
    ExteriorAlgebra.ι R (Pi.single (M := fun _ ↦ R) (⟨a, ha⟩ : Fin n) (1 : R)) =
      ExteriorAlgebra.ι R (Pi.single (M := fun _ ↦ R) (⟨b, hb⟩ : Fin n) (1 : R)) := by
  subst h; rfl

/-- Transverse Grassmann bilinear `ψ̄^i · ψ̄^j = ∑_a ψ̄^i_a ψ̄^j_a`. -/
def bbDot {R : Type*} [CommRing R] (p m : ℕ) (i j : Fin p) :
    ExteriorAlgebra R (Fin (2 * p * m) → R) :=
  ∑ a : Fin m,
    ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + i.1),
      by rw [Nat.mul_assoc]; nlinarith [a.2, i.2]⟩ 1) *
    ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + j.1),
      by rw [Nat.mul_assoc]; nlinarith [a.2, j.2]⟩ 1)

/-- Definitional unfolding of `bbDot`. -/
theorem bbDot_def {R : Type*} [CommRing R] (p m : ℕ) (i j : Fin p) :
    bbDot (R := R) p m i j = ∑ a : Fin m,
      ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + i.1),
        by rw [Nat.mul_assoc]; nlinarith [a.2, i.2]⟩ (1 : R)) *
        ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + j.1),
          by rw [Nat.mul_assoc]; nlinarith [a.2, j.2]⟩ (1 : R)) := by rfl

/-- Transverse Grassmann bilinear `ψ^i · ψ^j = ∑_a ψ^i_a ψ^j_a`. -/
def ffDot {R : Type*} [CommRing R] (p m : ℕ) (i j : Fin p) :
    ExteriorAlgebra R (Fin (2 * p * m) → R) :=
  ∑ a : Fin m,
    ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + i.1) + 1,
      by rw [Nat.mul_assoc]; nlinarith [a.2, i.2]⟩ 1) *
    ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + j.1) + 1,
      by rw [Nat.mul_assoc]; nlinarith [a.2, j.2]⟩ 1)

/-- Definitional unfolding of `ffDot`. -/
theorem ffDot_def {R : Type*} [CommRing R] (p m : ℕ) (i j : Fin p) :
    ffDot (R := R) p m i j = ∑ a : Fin m,
      ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + i.1) + 1,
        by rw [Nat.mul_assoc]; nlinarith [a.2, i.2]⟩ (1 : R)) *
        ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + j.1) + 1,
          by rw [Nat.mul_assoc]; nlinarith [a.2, j.2]⟩ (1 : R)) := by rfl

/-- Transverse Grassmann bilinear `ψ̄^i · ψ^j = ∑_a ψ̄^i_a ψ^j_a`. -/
def bfDot {R : Type*} [CommRing R] (p m : ℕ) (i j : Fin p) :
    ExteriorAlgebra R (Fin (2 * p * m) → R) :=
  ∑ a : Fin m,
    ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + i.1),
      by rw [Nat.mul_assoc]; nlinarith [a.2, i.2]⟩ 1) *
    ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + j.1) + 1,
      by rw [Nat.mul_assoc]; nlinarith [a.2, j.2]⟩ 1)

/-- Definitional unfolding of `bfDot`. -/
theorem bfDot_def {R : Type*} [CommRing R] (p m : ℕ) (i j : Fin p) :
    bfDot (R := R) p m i j = ∑ a : Fin m,
      ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + i.1),
        by rw [Nat.mul_assoc]; nlinarith [a.2, i.2]⟩ (1 : R)) *
        ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + j.1) + 1,
          by rw [Nat.mul_assoc]; nlinarith [a.2, j.2]⟩ (1 : R)) := by rfl

/-- Transverse four-fermion Grassmann action (`eq:spsi-final-fourfermi`, `main.tex:919-920`)
with coupling `c` (`= (ν^2)^(p - 2) / (4 α p!)`). -/
def transFourFermiAction {R : Type*} [CommRing R] (p m : ℕ) (c : R) :
    ExteriorAlgebra R (Fin (2 * p * m) → R) :=
  ∑ i : Fin p, bfDot p m i i - c • ∑ i : Fin p, ∑ j : Fin p,
    (bbDot p m i j * ffDot p m i j + bfDot p m i i * bfDot p m j j -
      bfDot p m i j * bfDot p m i j)

/-- Definitional unfolding of `transFourFermiAction`. -/
theorem transFourFermiAction_def {R : Type*} [CommRing R] (p m : ℕ) (c : R) :
    transFourFermiAction p m c = ∑ i : Fin p, bfDot p m i i - c • ∑ i : Fin p, ∑ j : Fin p,
      (bbDot p m i j * ffDot p m i j + bfDot p m i i * bfDot p m j j -
        bfDot p m i j * bfDot p m i j) := by rfl

/-- Ring-polymorphic transverse four-fermion partition function `Z_⊥` (`eq:psi-trans-integral-def`,
`main.tex:928`) over any commutative `ℚ`-algebra `R`. -/
def transPartitionFnRing {R : Type*} [CommRing R] [Algebra ℚ R] (p m : ℕ) (c : R) : R :=
  (Pi.basisFun R (Fin (2 * p * m))).topIntegral
    (grassmannExp (p * m) (transFourFermiAction p m c))

/-- Definitional unfolding of `transPartitionFnRing`. -/
theorem transPartitionFnRing_def {R : Type*} [CommRing R] [Algebra ℚ R] (p m : ℕ) (c : R) :
    transPartitionFnRing p m c = (Pi.basisFun R (Fin (2 * p * m))).topIntegral
      (grassmannExp (p * m) (transFourFermiAction p m c)) := by rfl

/-- Real transverse four-fermion partition function `Z_⊥` (`eq:psi-trans-integral-def`,
`main.tex:928`). -/
def transPartitionFn (p m : ℕ) (c : ℝ) : ℝ :=
  (Pi.basisFun ℝ (Fin (2 * p * m))).topIntegral
    (grassmannExp (p * m) (transFourFermiAction p m c))

/-- Definitional unfolding of `transPartitionFn`. -/
theorem transPartitionFn_def (p m : ℕ) (c : ℝ) :
    transPartitionFn p m c = (Pi.basisFun ℝ (Fin (2 * p * m))).topIntegral
      (grassmannExp (p * m) (transFourFermiAction p m c)) := by rfl

private lemma transFourFermiAction_zero {R : Type*} [CommRing R] (p m : ℕ) :
    transFourFermiAction p m (0 : R) = transQuadAction p m 0 0 1 := by
  rw [transFourFermiAction_def, zero_smul, sub_zero, transQuadAction_def]
  simp only [Matrix.zero_apply, zero_smul, zero_add, Matrix.one_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]; simp [bfDot_def]

/-- Normalization of the free four-fermion transverse partition function:
`Z_⊥(p, m, 0) = 1`. -/
theorem transPartitionFn_zero (p m : ℕ) : transPartitionFn p m 0 = 1 := by
  rw [transPartitionFn_def, transFourFermiAction_zero, ← transQuadPartition_def]
  exact transQuadPartition_free_eq_one p m

end

end FourFermiAction

/-! ### 2. Copy-Flavour Swap Duality and `p = 1` Degeneracy -/

section SwapDuality

noncomputable section

private def swapPairIdx (p m : ℕ) : Fin (p * m) ≃ Fin (m * p) :=
  ((finCongr (Nat.mul_comm p m)).trans finProdFinEquiv.symm).trans
    ((Equiv.prodComm (Fin m) (Fin p)).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm p m))))

private lemma swapPairIdx_val {p m : ℕ} (a : Fin m) (i : Fin p) :
    (swapPairIdx p m ⟨a.1 * p + i.1, copyIdx_lt a i⟩).1 = i.1 * m + a.1 := by
  have hlt : p * a.1 + i.1 < m * p := by
    rw [Nat.mul_comm p a.1, Nat.mul_comm m p]; exact copyIdx_lt a i
  have h1 : finProdFinEquiv.symm (⟨p * a.1 + i.1, hlt⟩ : Fin (m * p)) = (a, i) :=
    finProdFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp [finProdFinEquiv, Nat.add_comm]))
  have hcast : (Fin.cast (Nat.mul_comm p m) ⟨a.1 * p + i.1, copyIdx_lt a i⟩ : Fin (m * p)) =
      ⟨p * a.1 + i.1, hlt⟩ := Fin.ext (by simp [Nat.mul_comm])
  simp only [swapPairIdx, Equiv.trans_apply, finCongr_apply, hcast, h1, Equiv.prodComm_apply]
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private def pairPM (p m : ℕ) : Fin (p * m) × Fin 2 ≃ Fin (2 * p * m) where
  toFun kr := ⟨2 * kr.1.1 + kr.2.1, by rw [Nat.mul_assoc]; omega⟩
  invFun x := (⟨x.1 / 2, Nat.div_lt_of_lt_mul (Nat.mul_assoc 2 p m ▸ x.2)⟩,
    ⟨x.1 % 2, Nat.mod_lt _ (by omega)⟩)
  left_inv kr := by have := kr.2.2; ext <;> simp <;> omega
  right_inv x := by ext; simp; omega

private def swapPM (p m : ℕ) : Fin (2 * p * m) ≃ Fin (2 * m * p) :=
  ((pairPM p m).symm.trans (Equiv.prodCongr (swapPairIdx p m) (Equiv.refl (Fin 2)))).trans
    (pairPM m p)

private lemma swapPM_pair {p m : ℕ} (k : Fin (p * m)) :
    (swapPM p m ⟨2 * k.1, by rw [Nat.mul_assoc]; omega⟩).1 = 2 * (swapPairIdx p m k).1 ∧
      (swapPM p m ⟨2 * k.1 + 1, by rw [Nat.mul_assoc]; omega⟩).1 =
        2 * (swapPairIdx p m k).1 + 1 := by
  have h0 : (pairPM p m).symm ⟨2 * k.1, by rw [Nat.mul_assoc]; omega⟩ = (k, 0) :=
    (pairPM p m).symm_apply_eq.mpr (Fin.ext (by simp [pairPM]))
  have h1 : (pairPM p m).symm ⟨2 * k.1 + 1, by rw [Nat.mul_assoc]; omega⟩ = (k, 1) :=
    (pairPM p m).symm_apply_eq.mpr (Fin.ext (by simp [pairPM]))
  simp only [swapPM, Equiv.trans_apply, Equiv.prodCongr_apply, h0, h1]
  exact ⟨by simp [pairPM], by simp [pairPM]⟩

private lemma prod_pair_ι_eq_basis_univ_mul_assoc {R : Type*} [CommRing R] (p m : ℕ) :
    (Pi.basisFun R (Fin (2 * p * m))).ExteriorAlgebra Finset.univ =
      (List.ofFn fun k : Fin (p * m) ↦
        ExteriorAlgebra.ι R (Pi.single ⟨2 * k.1, by rw [Nat.mul_assoc]; omega⟩ (1 : R)) *
          ExteriorAlgebra.ι R
            (Pi.single ⟨2 * k.1 + 1, by rw [Nat.mul_assoc]; omega⟩ (1 : R))).prod := by
  have hdim : 2 * p * m = 2 * (p * m) := Nat.mul_assoc 2 p m
  let b := Pi.basisFun R (Fin (2 * p * m))
  let c : (Fin (2 * (p * m)) → R) ≃ₗ[R] (Fin (2 * p * m) → R) :=
    LinearEquiv.funCongrLeft R R (finCongr hdim)
  have hc (r : Fin (2 * (p * m))) :
      c.toLinearMap (Pi.single r (1 : R)) = Pi.single (Fin.cast hdim.symm r) 1 := by
    ext j; simp [c, LinearEquiv.funCongrLeft_apply, Pi.single_apply, Fin.ext_iff, eq_comm]
  have hprod := congrArg (ExteriorAlgebra.map c.toLinearMap)
    (prod_univ_pair_ι_eq_basis_univ (R := R) (p * m))
  rw [map_list_prod, List.map_ofFn] at hprod
  have hmap_univ : ExteriorAlgebra.map c.toLinearMap
      ((Pi.basisFun R (Fin (2 * (p * m)))).ExteriorAlgebra Finset.univ) =
      b.ExteriorAlgebra Finset.univ := by
    rw [basis_univ_eq_prod_ofFn, basis_univ_eq_prod_ofFn, map_list_prod, List.map_ofFn]
    have hlist : (List.ofFn (⇑(ExteriorAlgebra.map c.toLinearMap) ∘
        fun i : Fin (2 * (p * m)) ↦ ExteriorAlgebra.ι R (Pi.basisFun R _ i))).prod =
        ExteriorAlgebra.ιMulti R (2 * (p * m)) (fun i ↦ b (Fin.cast hdim.symm i)) := by
      rw [ExteriorAlgebra.ιMulti_apply]
      exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ by simp [hc, b]))
    rw [hlist, ← ExteriorAlgebra.ιMulti_apply]
    exact (by intro n₁ n₂ h u v huv; subst h; congr 1; exact funext huv :
      ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : Fin n₁ → _) (v : Fin n₂ → _), (∀ i, u i = v (Fin.cast h i)) →
        ExteriorAlgebra.ιMulti R n₁ u = ExteriorAlgebra.ιMulti R n₂ v) hdim.symm _ b (fun _ ↦ rfl)
  rw [hmap_univ] at hprod; rw [← hprod]
  refine congrArg List.prod (congrArg List.ofFn (funext fun k ↦ ?_))
  simp only [Function.comp_apply, map_mul, ExteriorAlgebra.map_apply_ι, hc]; rfl

private lemma topIntegral_swapPM {R : Type*} [CommRing R] (p m : ℕ)
    (z : ExteriorAlgebra R (Fin (2 * p * m) → R)) :
    let T : (Fin (2 * p * m) → R) ≃ₗ[R] (Fin (2 * m * p) → R) :=
      LinearEquiv.funCongrLeft R R (swapPM p m).symm
    (Pi.basisFun R (Fin (2 * m * p))).topIntegral (ExteriorAlgebra.map T.toLinearMap z) =
      (Pi.basisFun R (Fin (2 * p * m))).topIntegral z := by
  intro T; let b₁ := Pi.basisFun R (Fin (2 * p * m)); let b₂ := Pi.basisFun R (Fin (2 * m * p))
  have hT (k : Fin (2 * p * m)) :
      T.toLinearMap (Pi.single k (1 : R)) = Pi.single (swapPM p m k) 1 := by
    ext j; simp [T, LinearEquiv.funCongrLeft_apply, Pi.single_apply, Equiv.symm_apply_eq]
  change (b₂.topIntegral.comp (ExteriorAlgebra.map T.toLinearMap).toLinearMap) z = b₁.topIntegral z
  refine LinearMap.congr_fun (b₁.ExteriorAlgebra.ext fun S ↦ ?_) z
  change b₂.topIntegral (ExteriorAlgebra.map T.toLinearMap (b₁.ExteriorAlgebra S)) =
    b₁.topIntegral (b₁.ExteriorAlgebra S)
  by_cases hS : S = Finset.univ
  · subst hS; rw [b₁.topIntegral_basis_univ]
    let Qc (k : Fin (m * p)) : Subalgebra.center R (ExteriorAlgebra R (Fin (2 * m * p) → R)) :=
      ⟨ExteriorAlgebra.ι R (Pi.single ⟨2 * k.1, by rw [Nat.mul_assoc]; omega⟩ 1) *
          ExteriorAlgebra.ι R (Pi.single ⟨2 * k.1 + 1, by rw [Nat.mul_assoc]; omega⟩ 1),
        Subalgebra.mem_center_iff.mpr fun a ↦
          (commute_evenPos (ι_mul_ι_mem_evenPos _ _) a).symm⟩
    have hcoe (l : List (Subalgebra.center R (ExteriorAlgebra R (Fin (2 * m * p) → R)))) :
        (l.map Subtype.val).prod = (l.prod : ExteriorAlgebra R (Fin (2 * m * p) → R)) := by
      induction l with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.prod_cons, ih]; rfl
    have h1 : (List.ofFn (⇑(ExteriorAlgebra.map T.toLinearMap) ∘ fun k : Fin (p * m) ↦
        ExteriorAlgebra.ι R (Pi.single ⟨2 * k.1, by rw [Nat.mul_assoc]; omega⟩ (1 : R)) *
          ExteriorAlgebra.ι R
            (Pi.single ⟨2 * k.1 + 1, by rw [Nat.mul_assoc]; omega⟩ (1 : R)))).prod =
        (List.ofFn fun k : Fin (p * m) ↦ (Qc (swapPairIdx p m k)).1).prod := by
      refine congrArg List.prod (congrArg List.ofFn (funext fun k ↦ ?_))
      simp only [Function.comp_apply, map_mul, ExteriorAlgebra.map_apply_ι, hT]
      have ⟨he0, he1⟩ := swapPM_pair k
      congr 1 <;> exact ι_piSingle_eq_of_val _ _ (by assumption)
    rw [prod_pair_ι_eq_basis_univ_mul_assoc p m, map_list_prod, List.map_ofFn, h1,
      show (List.ofFn fun k : Fin (p * m) ↦ (Qc (swapPairIdx p m k)).1).prod =
        ((∏ k : Fin (p * m), Qc (swapPairIdx p m k)) : Subalgebra.center R _) by
        rw [← List.prod_ofFn (f := fun k ↦ Qc (swapPairIdx p m k)), ← hcoe, List.map_ofFn]; rfl,
      Fintype.prod_equiv (swapPairIdx p m) _ _ (fun _ ↦ rfl),
      show ((∏ k : Fin (m * p), Qc k) : Subalgebra.center R _).1 =
        (List.ofFn fun k ↦ (Qc k).1).prod by
        rw [← List.prod_ofFn (f := Qc), ← hcoe, List.map_ofFn]; rfl,
      ← prod_pair_ι_eq_basis_univ_mul_assoc m p, b₂.topIntegral_basis_univ]
  · rw [b₁.topIntegral_basis_of_ne hS]
    refine b₂.topIntegral_eq_zero_of_mem_exteriorPower_ne (d := S.card) ?_ ?_
    · rw [ExteriorAlgebra.basis_apply_ofCard b₁ rfl, ExteriorAlgebra.map_apply_ιMulti]
      exact ExteriorAlgebra.ιMulti_range R S.card ⟨_, rfl⟩
    · have hle := Finset.card_le_univ S; rw [Fintype.card_fin] at hle
      have hne : S.card ≠ 2 * p * m := fun h ↦ hS (Finset.eq_univ_of_card S (by simpa using h))
      rw [Fintype.card_fin]; exact fun h ↦ hne (h.trans (by ring))

private lemma map_transFourFermiAction_swap {R : Type*} [CommRing R] (p m : ℕ) (c : R) :
    let T : (Fin (2 * p * m) → R) ≃ₗ[R] (Fin (2 * m * p) → R) :=
      LinearEquiv.funCongrLeft R R (swapPM p m).symm
    ExteriorAlgebra.map T.toLinearMap (transFourFermiAction p m c) =
      transFourFermiAction m p c := by
  intro T
  have hT (k : Fin (2 * p * m)) :
      T.toLinearMap (Pi.single k (1 : R)) = Pi.single (swapPM p m k) 1 := by
    ext j; simp [T, LinearEquiv.funCongrLeft_apply, Pi.single_apply, Equiv.symm_apply_eq]
  let ψBar2 (a : Fin m) (i : Fin p) : ExteriorAlgebra R (Fin (2 * m * p) → R) :=
    ExteriorAlgebra.ι R
      (Pi.single ⟨2 * (i.1 * m + a.1), by have := copyIdx_lt i a; rw [Nat.mul_assoc]; omega⟩ 1)
  let ψ2 (a : Fin m) (i : Fin p) : ExteriorAlgebra R (Fin (2 * m * p) → R) :=
    ExteriorAlgebra.ι R
      (Pi.single ⟨2 * (i.1 * m + a.1) + 1, by have := copyIdx_lt i a; rw [Nat.mul_assoc]; omega⟩ 1)
  have hev (a : Fin m) (i : Fin p) : ExteriorAlgebra.map T.toLinearMap (ExteriorAlgebra.ι R
      (Pi.single ⟨2 * (a.1 * p + i.1), by have := copyIdx_lt a i; rw [Nat.mul_assoc]; omega⟩ 1)) =
      ψBar2 a i := by
    rw [ExteriorAlgebra.map_apply_ι, hT]; exact ι_piSingle_eq_of_val _ _
      ((swapPM_pair ⟨a.1 * p + i.1, copyIdx_lt a i⟩).1.trans (by rw [swapPairIdx_val]))
  have hod (a : Fin m) (i : Fin p) : ExteriorAlgebra.map T.toLinearMap (ExteriorAlgebra.ι R
      (Pi.single ⟨2 * (a.1 * p + i.1) + 1,
        by have := copyIdx_lt a i; rw [Nat.mul_assoc]; omega⟩ 1)) = ψ2 a i := by
    rw [ExteriorAlgebra.map_apply_ι, hT]; exact ι_piSingle_eq_of_val _ _
      ((swapPM_pair ⟨a.1 * p + i.1, copyIdx_lt a i⟩).2.trans (by rw [swapPairIdx_val]))
  have hbb (i j : Fin p) : ExteriorAlgebra.map T.toLinearMap (bbDot p m i j) =
      ∑ a : Fin m, ψBar2 a i * ψBar2 a j := by simp only [bbDot_def, map_sum, map_mul, hev]
  have hff (i j : Fin p) : ExteriorAlgebra.map T.toLinearMap (ffDot p m i j) =
      ∑ a : Fin m, ψ2 a i * ψ2 a j := by simp only [ffDot_def, map_sum, map_mul, hod]
  have hbf (i j : Fin p) : ExteriorAlgebra.map T.toLinearMap (bfDot p m i j) =
      ∑ a : Fin m, ψBar2 a i * ψ2 a j := by simp only [bfDot_def, map_sum, map_mul, hev, hod]
  have hswap4 (w : ExteriorAlgebra R (Fin (2 * m * p) → R)) (v₁ v₂ : Fin (2 * m * p) → R)
      (z : ExteriorAlgebra R (Fin (2 * m * p) → R)) :
      (w * ExteriorAlgebra.ι R v₁) * (ExteriorAlgebra.ι R v₂ * z) =
        -((w * ExteriorAlgebra.ι R v₂) * (ExteriorAlgebra.ι R v₁ * z)) := by
    have hxy := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := R) v₁ v₂)
    rw [mul_assoc w, ← mul_assoc (ExteriorAlgebra.ι R v₁), hxy]
    simp only [mul_neg, neg_mul, mul_assoc]
  have hreord (f : Fin p → Fin p → Fin m → Fin m → ExteriorAlgebra R (Fin (2 * m * p) → R)) :
      (∑ i : Fin p, ∑ j : Fin p, ∑ a : Fin m, ∑ b : Fin m, f i j a b) =
        ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin p, ∑ j : Fin p, f i j a b := by
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (x : Fin p × Fin p) (y : Fin m × Fin m) ↦ f x.1 x.2 y.1 y.2))
  rw [transFourFermiAction_def, map_sub, map_smul, transFourFermiAction_def]; congr 1
  · simp_rw [map_sum, hbf]; rw [Finset.sum_comm]; rfl
  · congr 1; simp only [map_sum, map_sub, map_add, map_mul, hbb, hff, hbf, Finset.sum_mul_sum]
    have h1 (i j : Fin p) : (∑ a : Fin m, ∑ b : Fin m,
        (ψBar2 a i * ψBar2 a j) * (ψ2 b i * ψ2 b j)) =
        - ∑ a : Fin m, ∑ b : Fin m, (ψBar2 a i * ψ2 b i) * (ψBar2 a j * ψ2 b j) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun b _ ↦ hswap4 _ _ _ _
    have h2 (i j : Fin p) : (∑ a : Fin m, ∑ b : Fin m, (ψBar2 a i * ψ2 a j) *
        (ψBar2 b i * ψ2 b j)) =
        - ∑ a : Fin m, ∑ b : Fin m, (ψBar2 a i * ψBar2 b i) * (ψ2 a j * ψ2 b j) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun b _ ↦ hswap4 _ _ _ _
    simp only [h1, h2, sub_neg_eq_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hreord (fun i j a b ↦ (ψBar2 a i * ψ2 b i) * (ψBar2 a j * ψ2 b j)),
      hreord (fun i j a b ↦ (ψBar2 a i * ψ2 a i) * (ψBar2 b j * ψ2 b j)),
      hreord (fun i j a b ↦ (ψBar2 a i * ψBar2 b i) * (ψ2 a j * ψ2 b j))]
    simp only [bbDot_def, ffDot_def, bfDot_def, Finset.sum_mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]; abel

/-- **Copy-flavour swap duality** over any commutative `ℚ`-algebra `R`:
`Z_⊥(p, m, c) = Z_⊥(m, p, c)`. -/
theorem transPartitionFnRing_swap {R : Type*} [CommRing R] [Algebra ℚ R] (p m : ℕ) (c : R) :
    transPartitionFnRing p m c = transPartitionFnRing m p c := by
  rw [transPartitionFnRing_def, transPartitionFnRing_def, ← topIntegral_swapPM p m,
    grassmannExp_map, map_transFourFermiAction_swap, Nat.mul_comm p m]

/-- **Copy-flavour swap duality** over `ℝ`: `Z_⊥(p, m, c) = Z_⊥(m, p, c)`. -/
theorem transPartitionFn_swap (p m : ℕ) (c : ℝ) :
    transPartitionFn p m c = transPartitionFn m p c :=
  transPartitionFnRing_swap p m c

/-- **Single-flavour (`p = 1`) degeneracy**: `Z_⊥(1, m, c) = 1` for all `m` and `c`. -/
theorem transPartitionFn_one_left (m : ℕ) (c : ℝ) : transPartitionFn 1 m c = 1 := by
  have hact : transFourFermiAction (R := ℝ) 1 m c = transQuadAction 1 m 0 0 1 := by
    have hbb : bbDot (R := ℝ) 1 m 0 0 = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ ExteriorAlgebra.ι_sq_zero _
    have hff : ffDot (R := ℝ) 1 m 0 0 = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ ExteriorAlgebra.ι_sq_zero _
    rw [transFourFermiAction_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
      hbb, hff, zero_mul, zero_add, sub_self, smul_zero, sub_zero, ← transFourFermiAction_zero]
    simp [transFourFermiAction_def]
  rw [transPartitionFn_def, hact, ← transQuadPartition_def]
  exact transQuadPartition_free_eq_one 1 m

/-- **Single-copy (`m = 1`, `N = p + 1`) degeneracy**: `Z_⊥(p, 1, c) = 1` for all `p` and `c`. -/
theorem transPartitionFn_one_right (p : ℕ) (c : ℝ) : transPartitionFn p 1 c = 1 := by
  rw [transPartitionFn_swap, transPartitionFn_one_left]

end

end SwapDuality

/-! ### 3. Exponential Derivative and Pfaffian–Wick Representation -/

section ExponentialDerivative

noncomputable section

/-- Truncated exponential differential operator `∑_{k ≤ n} (k!)⁻¹ D^k P` on `MvPolynomial σ R`. -/
def expDiffOp {σ R : Type*} [CommRing R] [Algebra ℚ R]
    (D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (n : ℕ)
    (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (D ^ k) P

/-- Definitional unfolding of `expDiffOp`. -/
theorem expDiffOp_def {σ R : Type*} [CommRing R] [Algebra ℚ R]
    (D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (n : ℕ) (P : MvPolynomial σ R) :
    expDiffOp D n P =
      ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (D ^ k) P := by rfl

/-- Four-fermion quadratic differential operator `-c ∂²/∂k²` (`fourfermi-op`,
`eq:exponential-derivative-full-formulation`, `main.tex:945, 950`) on
`MvPolynomial (Fin 3 × Fin p × Fin p) R`. -/
def fourFermiDiffOp {R : Type*} [CommRing R] (p : ℕ) (c : R) :
    MvPolynomial (Fin 3 × Fin p × Fin p) R →ₗ[R] MvPolynomial (Fin 3 × Fin p × Fin p) R :=
  (-c) • ∑ i : Fin p, ∑ j : Fin p,
    ((MvPolynomial.pderiv (0, i, j)).toLinearMap ∘ₗ (MvPolynomial.pderiv (1, i, j)).toLinearMap +
      (MvPolynomial.pderiv (2, i, i)).toLinearMap ∘ₗ (MvPolynomial.pderiv (2, j, j)).toLinearMap -
      (MvPolynomial.pderiv (2, i, j)).toLinearMap ∘ₗ (MvPolynomial.pderiv (2, i, j)).toLinearMap)

/-- Definitional unfolding of `fourFermiDiffOp`. -/
theorem fourFermiDiffOp_def {R : Type*} [CommRing R] (p : ℕ) (c : R) :
    fourFermiDiffOp p c = (-c) • ∑ i : Fin p, ∑ j : Fin p,
      ((MvPolynomial.pderiv (0, i, j)).toLinearMap ∘ₗ (MvPolynomial.pderiv (1, i, j)).toLinearMap +
        (MvPolynomial.pderiv (2, i, i)).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (2, j, j)).toLinearMap -
        (MvPolynomial.pderiv (2, i, j)).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (2, i, j)).toLinearMap) := by rfl

private def extCoeffMap {R σ : Type*} (κ : Type*) [CommRing R] [Fintype κ] [LinearOrder κ]
    (D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :
    ExteriorAlgebra (MvPolynomial σ R) (κ → MvPolynomial σ R) →ₗ[R]
      ExteriorAlgebra (MvPolynomial σ R) (κ → MvPolynomial σ R) where
  toFun ω := ∑ S : Finset κ, D ((Pi.basisFun (MvPolynomial σ R) κ).ExteriorAlgebra.repr ω S) •
    (Pi.basisFun (MvPolynomial σ R) κ).ExteriorAlgebra S
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    have hsm (S : Finset κ) : (Pi.basisFun (MvPolynomial σ R) κ).ExteriorAlgebra.repr (r • x) S =
        r • (Pi.basisFun (MvPolynomial σ R) κ).ExteriorAlgebra.repr x S := by
      rw [← algebraMap_smul (MvPolynomial σ R) r x, map_smul, Finsupp.coe_smul, Pi.smul_apply,
        algebraMap_smul]
    simp_rw [hsm, D.map_smul, smul_assoc, ← Finset.smul_sum, RingHom.id_apply]

/-- Coefficientwise partial derivative `extPDeriv s` on
`ExteriorAlgebra (MvPolynomial σ R) (κ → MvPolynomial σ R)`. -/
def extPDeriv {R σ : Type*} (κ : Type*) [CommRing R] [Fintype κ] [LinearOrder κ] (s : σ) :
    ExteriorAlgebra (MvPolynomial σ R) (κ → MvPolynomial σ R) →ₗ[R]
      ExteriorAlgebra (MvPolynomial σ R) (κ → MvPolynomial σ R) :=
  extCoeffMap κ (MvPolynomial.pderiv s).toLinearMap

/-- Pointwise definitional unfolding of `extPDeriv`. -/
theorem extPDeriv_def {R σ : Type*} (κ : Type*) [CommRing R] [Fintype κ] [LinearOrder κ]
    (s : σ) (ω : ExteriorAlgebra (MvPolynomial σ R) (κ → MvPolynomial σ R)) :
    extPDeriv κ s ω = ∑ S : Finset κ,
      MvPolynomial.pderiv s ((Pi.basisFun (MvPolynomial σ R) κ).ExteriorAlgebra.repr ω S) •
        (Pi.basisFun (MvPolynomial σ R) κ).ExteriorAlgebra S := by rfl

private lemma extCoeffMap_repr {R σ κ : Type*} [CommRing R] [Fintype κ] [LinearOrder κ]
    (D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (ω) (T : Finset κ) :
    (Pi.basisFun (MvPolynomial σ R) κ).ExteriorAlgebra.repr (extCoeffMap κ D ω) T =
      D ((Pi.basisFun (MvPolynomial σ R) κ).ExteriorAlgebra.repr ω T) := by
  dsimp only [extCoeffMap, LinearMap.coe_mk, AddHom.coe_mk]
  simp [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]

private lemma extCoeffMap_topIntegral {R σ κ : Type*} [CommRing R] [Fintype κ] [LinearOrder κ]
    (D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (ω) :
    (Pi.basisFun (MvPolynomial σ R) κ).topIntegral (extCoeffMap κ D ω) =
      D ((Pi.basisFun (MvPolynomial σ R) κ).topIntegral ω) := by
  simp only [Module.Basis.topIntegral_apply, extCoeffMap_repr]

private lemma extCoeffMap_smul_basis {R σ κ : Type*} [CommRing R] [Fintype κ] [LinearOrder κ]
    (D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (a : MvPolynomial σ R) (S : Finset κ) :
    extCoeffMap κ D (a • (Pi.basisFun (MvPolynomial σ R) κ).ExteriorAlgebra S) =
      D a • (Pi.basisFun (MvPolynomial σ R) κ).ExteriorAlgebra S := by
  dsimp only [extCoeffMap, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single S (fun _ _ hT ↦ by simp [hT.symm]) (by simp)]; simp

private lemma extCoeffMap_comp {R σ κ : Type*} [CommRing R] [Fintype κ] [LinearOrder κ]
    (D₁ D₂ : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :
    extCoeffMap κ (D₁ ∘ₗ D₂) = extCoeffMap κ D₁ ∘ₗ extCoeffMap κ D₂ := by
  ext ω; change (∑ S : Finset κ, D₁ (D₂ _) • _) = ∑ S : Finset κ, D₁ _ • _
  simp_rw [extCoeffMap_repr]

private lemma extCoeffMap_pow {R σ κ : Type*} [CommRing R] [Fintype κ] [LinearOrder κ]
    (D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :
    ∀ k : ℕ, extCoeffMap κ (D ^ k) = (extCoeffMap κ D) ^ k
  | 0 => by ext ω; change extCoeffMap κ LinearMap.id ω = ω; simp [extCoeffMap]
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (extCoeffMap_comp (D ^ k) D).trans (congrArg (· ∘ₗ extCoeffMap κ D) (extCoeffMap_pow D k))

private lemma extPDeriv_mul {R σ κ : Type*} [CommRing R] [Fintype κ] [LinearOrder κ] (s : σ)
    (x y : ExteriorAlgebra (MvPolynomial σ R) (κ → MvPolynomial σ R)) :
    extPDeriv κ s (x * y) = x * extPDeriv κ s y + extPDeriv κ s x * y := by
  let A := MvPolynomial σ R; let b := Pi.basisFun A κ
  have hbasis (a b' : A) (S T : Finset κ) :
      extPDeriv κ s ((a • b.ExteriorAlgebra S) * (b' • b.ExteriorAlgebra T)) =
        (a • b.ExteriorAlgebra S) * (MvPolynomial.pderiv s b' • b.ExteriorAlgebra T) +
          (MvPolynomial.pderiv s a • b.ExteriorAlgebra S) * (b' • b.ExteriorAlgebra T) := by
    let s' : Set.powersetCard κ S.card := Set.powersetCard.ofCard rfl
    let t' : Set.powersetCard κ T.card := Set.powersetCard.ofCard rfl
    rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm]
    change extPDeriv κ s ((a * b') • (b.ExteriorAlgebra s'.val * b.ExteriorAlgebra t'.val)) =
      (a * MvPolynomial.pderiv s b') • (b.ExteriorAlgebra s'.val * b.ExteriorAlgebra t'.val) +
        (MvPolynomial.pderiv s a * b') • (b.ExteriorAlgebra s'.val * b.ExteriorAlgebra t'.val)
    by_cases hdisj : Disjoint s'.val t'.val
    · rw [ExteriorAlgebra.basis_mul_of_disjoint b s' t' hdisj, Units.smul_def, smul_comm (a * b'),
        map_zsmul, extPDeriv, extCoeffMap_smul_basis]
      change (_ : ℤ) • (MvPolynomial.pderiv s (a * b')) • _ = _
      rw [MvPolynomial.pderiv_mul, add_smul, zsmul_add, ← smul_comm (a * _), ← smul_comm (_ * b'),
        ← Units.smul_def, add_comm]
    · simp [ExteriorAlgebra.basis_mul_of_not_disjoint b s' t' hdisj]
  have hx := (b.ExteriorAlgebra.sum_repr x).symm; have hy := (b.ExteriorAlgebra.sum_repr y).symm
  conv_lhs => rw [hx, hy]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, hbasis, Finset.sum_add_distrib]; congr 1
  · simp_rw [← Finset.sum_mul, ← hx, ← Finset.mul_sum]; rfl
  · rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← hy, ← Finset.sum_mul]; rfl

private lemma basis_empty_eq_one {R κ : Type*} [CommRing R] [LinearOrder κ]
    (b : Module.Basis κ R (κ → R)) : b.ExteriorAlgebra ∅ = 1 := by
  rw [ExteriorAlgebra.basis_apply_ofCard b Finset.card_empty, ExteriorAlgebra.ιMulti_family,
    ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil]

/-- Canonical coefficient base-change `ExteriorAlgebra R (κ → R) →ₐ[R]
ExteriorAlgebra (MvPolynomial σ R) (κ → MvPolynomial σ R)`. -/
def toPolyExt (R σ κ : Type*) [CommRing R] :
    ExteriorAlgebra R (κ → R) →ₐ[R] ExteriorAlgebra (MvPolynomial σ R) (κ → MvPolynomial σ R) :=
  ExteriorAlgebra.lift R
    ⟨{ toFun := fun v ↦ ExteriorAlgebra.ι (MvPolynomial σ R) (fun i ↦ MvPolynomial.C (v i))
       map_add' := fun u v ↦ by
         rw [show (fun i ↦ (MvPolynomial.C ((u + v) i) : MvPolynomial σ R)) =
           (fun i ↦ MvPolynomial.C (u i)) + (fun i ↦ MvPolynomial.C (v i)) from
             funext fun i ↦ map_add _ _ _, map_add]
       map_smul' := fun r v ↦ by
         rw [show (fun i ↦ (MvPolynomial.C ((r • v) i) : MvPolynomial σ R)) =
           (MvPolynomial.C r : MvPolynomial σ R) • (fun i ↦ MvPolynomial.C (v i)) from
             funext fun i ↦ by simp,
           LinearMap.map_smul, RingHom.id_apply, ← MvPolynomial.algebraMap_eq,
           algebraMap_smul (MvPolynomial σ R) r] },
     fun _ ↦ ExteriorAlgebra.ι_sq_zero _⟩

/-- Definitional unfolding of `toPolyExt` on exterior generators `ExteriorAlgebra.ι R v`. -/
theorem toPolyExt_def (R σ κ : Type*) [CommRing R] (v : κ → R) :
    toPolyExt R σ κ (ExteriorAlgebra.ι R v) =
      ExteriorAlgebra.ι (MvPolynomial σ R) (fun i ↦ MvPolynomial.C (v i)) := by
  simp [toPolyExt]

private lemma extPDeriv_toPolyExt {R σ κ : Type*} [CommRing R] [Fintype κ] [LinearOrder κ]
    (s : σ) (x : ExteriorAlgebra R (κ → R)) : extPDeriv κ s (toPolyExt R σ κ x) = 0 := by
  let b := Pi.basisFun (MvPolynomial σ R) κ
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes,
      show (algebraMap R (ExteriorAlgebra (MvPolynomial σ R) (κ → MvPolynomial σ R))) r =
        (MvPolynomial.C r : MvPolynomial σ R) • b.ExteriorAlgebra ∅ by
        rw [basis_empty_eq_one, ← MvPolynomial.algebraMap_eq, algebraMap_smul,
          Algebra.algebraMap_eq_smul_one],
      extPDeriv, extCoeffMap_smul_basis]
    change MvPolynomial.pderiv s (MvPolynomial.C r) • _ = _; rw [MvPolynomial.pderiv_C, zero_smul]
  | ι v =>
    have hv : (fun i ↦ (MvPolynomial.C (v i) : MvPolynomial σ R)) =
        ∑ i : κ, (MvPolynomial.C (v i) : MvPolynomial σ R) • b i :=
      funext fun j ↦ by simp [b, Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]
    have hbas (i : κ) : b.ExteriorAlgebra {i} = ExteriorAlgebra.ι _ (b i) := by
      rw [ExteriorAlgebra.basis_apply_ofCard b (Finset.card_singleton i),
        ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero,
        List.prod_cons, List.prod_nil, mul_one]
      refine congrArg (ExteriorAlgebra.ι _ ∘ b) (Finset.mem_singleton.mp ?_)
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]; exact Finset.orderEmbOfFin_mem _ _ 0
    have hval : toPolyExt R σ κ (ExteriorAlgebra.ι R v) =
        ∑ i : κ, (MvPolynomial.C (v i) : MvPolynomial σ R) • b.ExteriorAlgebra {i} := by
      simp only [toPolyExt, ExteriorAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hv, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.map_smul, hbas]
    rw [hval, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [extPDeriv, extCoeffMap_smul_basis]
    change MvPolynomial.pderiv s (MvPolynomial.C (v i)) • _ = _
    rw [MvPolynomial.pderiv_C, zero_smul]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul _ _ hx hy => rw [map_mul, extPDeriv_mul, hx, hy, mul_zero, zero_mul, add_zero]

private lemma toPolyExt_mem_evenPos {R σ κ : Type*} [CommRing R]
    {x : ExteriorAlgebra R (κ → R)} (hx : x ∈ evenPosSubmodule R (κ → R)) :
    toPolyExt R σ κ x ∈ evenPosSubmodule (MvPolynomial σ R) (κ → MvPolynomial σ R) := by
  have hpow (k : ℕ) {z : ExteriorAlgebra R (κ → R)} (hz : z ∈ ⋀[R]^k (κ → R)) :
      toPolyExt R σ κ z ∈ ⋀[MvPolynomial σ R]^k (κ → MvPolynomial σ R) := by
    rw [ExteriorAlgebra.exteriorPower] at hz ⊢
    induction hz using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [AlgHom.commutes, pow_zero, IsScalarTower.algebraMap_apply R (MvPolynomial σ R)]
      exact Submodule.algebraMap_mem _
    | add _ _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | mem_mul _ hy _ _ _ ihz =>
      obtain ⟨v, rfl⟩ := hy; rw [map_mul, pow_succ']; refine Submodule.mul_mem_mul ?_ ihz
      rw [toPolyExt, ExteriorAlgebra.lift_ι_apply]; exact LinearMap.mem_range_self _ _
  rw [evenPosSubmodule_def] at hx ⊢
  refine Submodule.iSup_induction _
    (motive := fun z ↦ toPolyExt R σ κ z ∈ ⨆ d : ℕ, ⋀[_]^(2 * (d + 1)) _) hx
    (fun d _ hz ↦ Submodule.mem_iSup_of_mem d (hpow _ hz)) (by simp)
    (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)

private lemma mul_mem_evenPos {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {x y : ExteriorAlgebra A M} (hx : x ∈ evenPosSubmodule A M) (hy : y ∈ evenPosSubmodule A M) :
    x * y ∈ evenPosSubmodule A M := by
  rw [evenPosSubmodule_def] at *
  refine Submodule.iSup_induction _ (motive := fun z ↦ z * y ∈ _) hx
    (fun d₁ _ hp ↦ Submodule.iSup_induction _ (motive := fun w ↦ _ * w ∈ _) hy
      (fun d₂ _ hq ↦ Submodule.mem_iSup_of_mem (d₁ + d₂ + 1) (by
        rw [show 2 * (d₁ + d₂ + 1 + 1) = 2 * (d₁ + 1) + 2 * (d₂ + 1) by omega]
        exact SetLike.mul_mem_graded hp hq))
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂))
    (by simp) (fun _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)

private lemma pow_even_mul_pow_even_eq_zero {A κ : Type*} [CommRing A] [Fintype κ] [LinearOrder κ]
    {x y : ExteriorAlgebra A (κ → A)} (hx : x ∈ evenPosSubmodule A (κ → A))
    (hy : y ∈ evenPosSubmodule A (κ → A)) {i j : ℕ} (hij : Fintype.card κ < 2 * (i + j)) :
    x ^ i * y ^ j = 0 := by
  let b := Pi.basisFun A κ
  let filt (k : ℕ) : Submodule A (ExteriorAlgebra A (κ → A)) := ⨆ d : ℕ, ⋀[A]^(k + d) (κ → A)
  have hmul {a c : ℕ} {u v : ExteriorAlgebra A (κ → A)} (hu : u ∈ filt a) (hv : v ∈ filt c) :
      u * v ∈ filt (a + c) :=
    Submodule.iSup_induction _ (motive := fun u' ↦ u' * v ∈ filt (a + c)) hu
      (fun d₁ _ hp ↦ Submodule.iSup_induction _ (motive := fun v' ↦ _ * v' ∈ filt (a + c)) hv
        (fun d₂ _ hq ↦ Submodule.mem_iSup_of_mem (d₁ + d₂) (by
          rw [← show (a + d₁) + (c + d₂) = a + c + (d₁ + d₂) by omega]
          exact SetLike.mul_mem_graded hp hq))
        (by simp) (fun _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂))
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
  have hpow {z : ExteriorAlgebra A (κ → A)} (hz : z ∈ evenPosSubmodule A (κ → A)) (k : ℕ) :
      z ^ k ∈ filt (k * 2) := by
    induction k with
    | zero => rw [pow_zero, zero_mul]; exact Submodule.mem_iSup_of_mem 0 (by simp)
    | succ k ih =>
      rw [pow_succ, Nat.succ_mul]
      exact hmul ih (Submodule.iSup_induction _ (motive := fun w ↦ w ∈ filt 2)
        (evenPosSubmodule_def A (κ → A) ▸ hz)
        (fun d _ hd ↦ Submodule.mem_iSup_of_mem (2 * d) (by
          rw [show 2 * (d + 1) = 2 + 2 * d by omega] at hd; exact hd))
        (Submodule.zero_mem _) (fun _ _ ↦ Submodule.add_mem _))
  have hmem := hmul (hpow hx i) (hpow hy j)
  have hbot : filt (i * 2 + j * 2) = ⊥ := by
    rw [iSup_eq_bot]; intro t
    have : IsEmpty (Set.powersetCard κ (i * 2 + j * 2 + t)) :=
      ⟨fun ⟨s, hs⟩ ↦ by have := Finset.card_le_univ s; have : s.card = _ := hs; omega⟩
    have htop : (⊤ : Submodule A (⋀[A]^(i * 2 + j * 2 + t) (κ → A))) = ⊥ := by
      rw [← (b.exteriorPower _).span_eq, Set.range_eq_empty, Submodule.span_empty]
    rw [eq_bot_iff]; intro z hz
    have hsub : (⟨z, hz⟩ : ⋀[A]^(i * 2 + j * 2 + t) (κ → A)) ∈ (⊤ : Submodule A _) := trivial
    rw [htop, Submodule.mem_bot] at hsub; exact congrArg Subtype.val hsub
  rwa [hbot, Submodule.mem_bot] at hmem

/-- **Appendix C exponential differentiation identity (`eq:exponenting-differentiation`,
`main.tex:2286`)** for a quadratic differential operator `D = ∑_a c_a ∂_{u_a} ∂_{v_a}` acting
on the top Berezin integral of `grassmannExp n (∑ k_s X_s)`. -/
theorem expDiffOp_exp_bilinear {R σ κ ι : Type*} [CommRing R] [Algebra ℚ R]
    [Fintype κ] [LinearOrder κ] [Fintype σ] [Fintype ι]
    (X : σ → ExteriorAlgebra R (κ → R)) (hX : ∀ s : σ, X s ∈ evenPosSubmodule R (κ → R))
    (coeff : ι → R) (u v : ι → σ) {n N : ℕ} (hn : Fintype.card κ ≤ 2 * n) (hN : n ≤ N) :
    let D : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
      ∑ a : ι, coeff a • ((MvPolynomial.pderiv (u a)).toLinearMap ∘ₗ
        (MvPolynomial.pderiv (v a)).toLinearMap)
    let L : ExteriorAlgebra (MvPolynomial σ R) (κ → MvPolynomial σ R) :=
      ∑ s : σ, (MvPolynomial.X s : MvPolynomial σ R) • toPolyExt R σ κ (X s)
    let Q : ExteriorAlgebra (MvPolynomial σ R) (κ → MvPolynomial σ R) :=
      ∑ a : ι, coeff a • (toPolyExt R σ κ (X (u a)) * toPolyExt R σ κ (X (v a)))
    expDiffOp D N ((Pi.basisFun (MvPolynomial σ R) κ).topIntegral (grassmannExp n L)) =
      (Pi.basisFun (MvPolynomial σ R) κ).topIntegral (grassmannExp n (Q + L)) := by
  classical
  intro D L Q; let A := MvPolynomial σ R; let bA := Pi.basisFun A κ
  have hX_ev (s : σ) : toPolyExt R σ κ (X s) ∈ evenPosSubmodule A (κ → A) :=
    toPolyExt_mem_evenPos (hX s)
  have hL_ev : L ∈ evenPosSubmodule A (κ → A) :=
    Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (hX_ev s)
  have hQ_ev : Q ∈ evenPosSubmodule A (κ → A) := Submodule.sum_mem _ fun a _ ↦ by
    rw [← algebraMap_smul A (coeff a)]
    exact Submodule.smul_mem _ _ (mul_mem_evenPos (hX_ev (u a)) (hX_ev (v a)))
  have hsmul_toPoly (s : σ) (a : A) (z : ExteriorAlgebra R (κ → R)) :
      extPDeriv κ s (a • toPolyExt R σ κ z) = MvPolynomial.pderiv s a • toPolyExt R σ κ z := by
    have h1 : a • toPolyExt R σ κ z = (a • bA.ExteriorAlgebra ∅) * toPolyExt R σ κ z := by
      rw [basis_empty_eq_one, smul_mul_assoc, one_mul]
    rw [h1, extPDeriv_mul, extPDeriv_toPolyExt, mul_zero, zero_add, extPDeriv,
      extCoeffMap_smul_basis, basis_empty_eq_one, smul_mul_assoc, one_mul]; rfl
  have hderiv_L (s : σ) : extPDeriv κ s L = toPolyExt R σ κ (X s) := by
    simp only [L, map_sum, hsmul_toPoly, MvPolynomial.pderiv_X, Pi.single_apply]
    rw [Finset.sum_eq_single s (fun r _ hr ↦ by simp [hr]) (by simp)]; simp
  have hderiv_L_pow (s : σ) (k : ℕ) :
      extPDeriv κ s (L ^ (k + 1)) = (k + 1 : ℕ) • (L ^ k * toPolyExt R σ κ (X s)) := by
    induction k with
    | zero => simp [hderiv_L]
    | succ k ih =>
      rw [pow_succ L (k + 1), extPDeriv_mul, ih, hderiv_L]
      have hc : (L ^ k * toPolyExt R σ κ (X s)) * L = L ^ (k + 1) * toPolyExt R σ κ (X s) := by
        rw [mul_assoc, (commute_evenPos (hX_ev s) L).eq, ← mul_assoc, ← pow_succ]
      rw [smul_mul_assoc, hc, add_comm, ← succ_nsmul]
  have hderiv_exp (s : σ) :
      extPDeriv κ s (grassmannExp n L) = toPolyExt R σ κ (X s) * grassmannExp n L := by
    have h1 : extPDeriv κ s (1 : ExteriorAlgebra A (κ → A)) = 0 := by
      rw [show (1 : ExteriorAlgebra A (κ → A)) = (1 : A) • bA.ExteriorAlgebra ∅ by
        rw [one_smul, basis_empty_eq_one], extPDeriv, extCoeffMap_smul_basis]
      change MvPolynomial.pderiv s 1 • _ = _; rw [MvPolynomial.pderiv_one, zero_smul]
    have hterm (k : ℕ) :
        extPDeriv κ s (algebraMap ℚ A ((k + 1).factorial : ℚ)⁻¹ • L ^ (k + 1)) =
          (algebraMap ℚ A (k.factorial : ℚ)⁻¹ • L ^ k) * toPolyExt R σ κ (X s) := by
      rw [show algebraMap ℚ A ((k + 1).factorial : ℚ)⁻¹ • L ^ (k + 1) =
          algebraMap ℚ R ((k + 1).factorial : ℚ)⁻¹ • L ^ (k + 1) by
        rw [IsScalarTower.algebraMap_apply ℚ R A, algebraMap_smul],
        LinearMap.map_smul, hderiv_L_pow, smul_comm, ← algebraMap_smul A (algebraMap ℚ R _),
        ← IsScalarTower.algebraMap_apply ℚ R A, ← Nat.cast_smul_eq_nsmul A (k + 1), smul_smul,
        ← map_natCast (algebraMap ℚ A), ← map_mul, smul_mul_assoc]
      congr 2; rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
    have hzero : (algebraMap ℚ A (n.factorial : ℚ)⁻¹ • L ^ n) * toPolyExt R σ κ (X s) = 0 := by
      rw [smul_mul_assoc]
      simpa using congrArg (algebraMap ℚ A (n.factorial : ℚ)⁻¹ • ·)
        (pow_even_mul_pow_even_eq_zero hL_ev (hX_ev s) (i := n) (j := 1) (by omega))
    conv_lhs =>
      rw [grassmannExp_def, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one,
        inv_one, map_one, one_smul, map_add, h1, add_zero, map_sum,
        Finset.sum_congr rfl (fun k _ ↦ hterm k)]
    rw [← add_zero (∑ k ∈ Finset.range n, _), ← hzero, ← Finset.sum_range_succ,
      ← Finset.sum_mul, ← grassmannExp_def, (commute_evenPos (hX_ev s) _).eq]
  have hcomm_toPoly (s : σ) (z : ExteriorAlgebra R (κ → R)) (ω : ExteriorAlgebra A (κ → A)) :
      extPDeriv κ s (toPolyExt R σ κ z * ω) = toPolyExt R σ κ z * extPDeriv κ s ω := by
    rw [extPDeriv_mul, extPDeriv_toPolyExt, zero_mul, add_zero]
  have hD_eq : extCoeffMap κ D = ∑ a : ι, coeff a • (extPDeriv κ (u a) ∘ₗ extPDeriv κ (v a)) := by
    have hsum : ∀ (s : Finset ι) (f : ι → MvPolynomial σ R →ₗ[R] MvPolynomial σ R),
        extCoeffMap κ (∑ i ∈ s, f i) = ∑ i ∈ s, extCoeffMap κ (f i) := fun s f ↦ by
      ext ω
      simp only [extCoeffMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum,
        Finset.sum_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
    have hsm : ∀ (r : R) (f : MvPolynomial σ R →ₗ[R] MvPolynomial σ R),
        extCoeffMap κ (r • f) = r • extCoeffMap κ f := fun r f ↦ by
      ext ω; simp [extCoeffMap, smul_assoc, Finset.smul_sum]
    simp only [D, hsum, hsm, extCoeffMap_comp, extPDeriv]
  have hD_comm (z : ExteriorAlgebra R (κ → R)) (ω : ExteriorAlgebra A (κ → A)) :
      extCoeffMap κ D (toPolyExt R σ κ z * ω) = toPolyExt R σ κ z * extCoeffMap κ D ω := by
    rw [hD_eq]; simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      hcomm_toPoly, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (mul_smul_comm _ _ _).symm
  have hD_comm_Q (ω : ExteriorAlgebra A (κ → A)) :
      extCoeffMap κ D (Q * ω) = Q * extCoeffMap κ D ω := by
    dsimp only [Q]; simp only [Finset.sum_mul, map_sum, LinearMap.map_smul, smul_mul_assoc]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_assoc, hD_comm, hD_comm, ← mul_assoc]
  have hD_exp : extCoeffMap κ D (grassmannExp n L) = Q * grassmannExp n L := by
    rw [hD_eq]; simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      hderiv_exp, hcomm_toPoly, ← mul_assoc, Q, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [smul_mul_assoc, (commute_evenPos (hX_ev (v a)) _).eq]
  have hD_pow (k : ℕ) : ((extCoeffMap κ D) ^ k) (grassmannExp n L) = Q ^ k * grassmannExp n L := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      have hQ_comm (l : ℕ) (ω : ExteriorAlgebra A (κ → A)) :
          extCoeffMap κ D (Q ^ l * ω) = Q ^ l * extCoeffMap κ D ω := by
        induction l generalizing ω with
        | zero => simp
        | succ l ihl => rw [pow_succ, mul_assoc, ihl, hD_comm_Q, ← mul_assoc, ← pow_succ]
      rw [hQ_comm, hD_exp, ← mul_assoc, ← pow_succ]
  have hLHS : expDiffOp D N (bA.topIntegral (grassmannExp n L)) =
      bA.topIntegral (∑ k ∈ Finset.range (N + 1),
        algebraMap ℚ A (k.factorial : ℚ)⁻¹ • (Q ^ k * grassmannExp n L)) := by
    simp only [expDiffOp_def, map_sum, LinearMap.map_smul_of_tower]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← extCoeffMap_topIntegral (D ^ k), extCoeffMap_pow, hD_pow,
      ← algebraMap_smul A (algebraMap ℚ R _), ← IsScalarTower.algebraMap_apply ℚ R A]
  have hRHS : (∑ k ∈ Finset.range (N + 1),
      algebraMap ℚ A (k.factorial : ℚ)⁻¹ • (Q ^ k * grassmannExp n L)) =
      grassmannExp n (Q + L) := by
    rw [grassmannExp_add_of_mul_pow_eq_zero (n := n) (commute_evenPos hQ_ev L)
      (fun i j hij ↦ pow_even_mul_pow_even_eq_zero hQ_ev hL_ev (by omega)),
      grassmannExp_def n Q, Finset.sum_mul]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun k _ hk ↦ ?_]
    · exact Finset.sum_congr rfl fun k _ ↦ (smul_mul_assoc _ _ _).symm
    · have hk_gt : n < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk_gt
      have hQz : Q ^ (n + 1) = 0 := by
        simpa using pow_even_mul_pow_even_eq_zero hQ_ev hQ_ev (i := n + 1) (j := 0) (by omega)
      rw [pow_add, hQz, mul_zero, zero_mul, smul_zero]
  rw [hLHS, hRHS]

/-- Canonical free-point evaluation `(kBar, k, kTilde) ↦ (0, 0, I_p)` on
`Fin 3 × Fin p × Fin p`. -/
def evalAtFree {R : Type*} [CommRing R] (p : ℕ) : Fin 3 × Fin p × Fin p → R :=
  fun x ↦ if x.1 = 2 ∧ x.2.1 = x.2.2 then 1 else 0

/-- Definitional unfolding of `evalAtFree`. -/
theorem evalAtFree_def {R : Type*} [CommRing R] (p : ℕ) :
    evalAtFree (R := R) p = fun x ↦ if x.1 = 2 ∧ x.2.1 = x.2.2 then 1 else 0 := by rfl

private def evalExtHom {R σ κ : Type*} [CommRing R] (v : σ → R) :
    ExteriorAlgebra (MvPolynomial σ R) (κ → MvPolynomial σ R) →+* ExteriorAlgebra R (κ → R) :=
  let _ : Algebra (MvPolynomial σ R) (ExteriorAlgebra R (κ → R)) :=
    Algebra.compHom (ExteriorAlgebra R (κ → R)) (MvPolynomial.aeval v).toRingHom
  (ExteriorAlgebra.lift (MvPolynomial σ R)
    ⟨{ toFun := fun w ↦ ExteriorAlgebra.ι R (fun i ↦ MvPolynomial.eval v (w i))
       map_add' := fun u w ↦ by
         rw [show (fun i ↦ MvPolynomial.eval v ((u + w) i)) =
           (fun i ↦ MvPolynomial.eval v (u i)) + (fun i ↦ MvPolynomial.eval v (w i)) from
             funext fun i ↦ map_add _ _ _, map_add]
       map_smul' := fun a w ↦ by
         rw [show (fun i ↦ MvPolynomial.eval v ((a • w) i)) =
           MvPolynomial.eval v a • (fun i ↦ MvPolynomial.eval v (w i)) from
             funext fun i ↦ by simp,
           LinearMap.map_smul, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]; rfl },
     fun _ ↦ ExteriorAlgebra.ι_sq_zero _⟩).toRingHom

private lemma evalExtHom_smul {R σ κ : Type*} [CommRing R] (v : σ → R) (a : MvPolynomial σ R)
    (ω : ExteriorAlgebra (MvPolynomial σ R) (κ → MvPolynomial σ R)) :
    evalExtHom v (a • ω) = MvPolynomial.eval v a • evalExtHom v ω := by
  let _ : Algebra (MvPolynomial σ R) (ExteriorAlgebra R (κ → R)) :=
    Algebra.compHom (ExteriorAlgebra R (κ → R)) (MvPolynomial.aeval v).toRingHom
  rw [Algebra.smul_def, map_mul, Algebra.smul_def]; congr 1
  simp only [evalExtHom, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, AlgHom.commutes]; rfl

private lemma evalExtHom_toPolyExt {R σ κ : Type*} [CommRing R] (v : σ → R)
    (z : ExteriorAlgebra R (κ → R)) : evalExtHom v (toPolyExt R σ κ z) = z := by
  induction z using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← algebraMap_smul (MvPolynomial σ R) r 1,
      evalExtHom_smul, map_one, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
      ← Algebra.algebraMap_eq_smul_one]
  | ι w => simp [toPolyExt, evalExtHom]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul _ _ hx hy => rw [map_mul, map_mul, hx, hy]

private lemma evalExtHom_topIntegral {R σ κ : Type*} [CommRing R] [Fintype κ] [LinearOrder κ]
    (v : σ → R) (ω : ExteriorAlgebra (MvPolynomial σ R) (κ → MvPolynomial σ R)) :
    (Pi.basisFun R κ).topIntegral (evalExtHom v ω) =
      MvPolynomial.eval v ((Pi.basisFun (MvPolynomial σ R) κ).topIntegral ω) := by
  let bM := Pi.basisFun (MvPolynomial σ R) κ
  have hbasis (S : Finset κ) :
      evalExtHom v (bM.ExteriorAlgebra S) = (Pi.basisFun R κ).ExteriorAlgebra S := by
    rw [ExteriorAlgebra.basis_apply, ExteriorAlgebra.basis_apply]
    dsimp only [ExteriorAlgebra.ιMulti_family]
    rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
    simp only [Function.comp_apply, evalExtHom, RingHom.coe_coe, AlgHom.toRingHom_eq_coe,
      ExteriorAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1; exact funext fun j ↦ by simp [bM, Pi.basisFun_apply, Pi.single_apply]
  conv_lhs => rw [(bM.ExteriorAlgebra.sum_repr ω).symm, map_sum]
  simp [evalExtHom_smul, hbasis, Module.Basis.topIntegral_apply, Module.Basis.repr_self,
    Finsupp.single_apply, bM]

/-- **Pfaffian–Wick exponential-derivative representation**
(`eq:exponential-derivative-full-formulation`, `eq:pf-wick-contractions`, `main.tex:953, 981`)
over any commutative `ℚ`-algebra `R`. -/
theorem transPartitionFnRing_eq_diffOp_pfaffian {R : Type*} [CommRing R] [Algebra ℚ R]
    (p m : ℕ) (c : R) {n : ℕ} (hn : p * m ≤ n) :
    transPartitionFnRing p m c =
      (expDiffOp (fourFermiDiffOp p c) n
        ((-1 : MvPolynomial (Fin 3 × Fin p × Fin p) R) ^ (m * p * (p + 1) / 2) *
          (isAlternating_pfaffianSourceMat p
            (Matrix.of fun i j ↦ MvPolynomial.X (0, i, j))
            (Matrix.of fun i j ↦ MvPolynomial.X (1, i, j))
            (Matrix.of fun i j ↦ MvPolynomial.X (2, i, j))).pfaffian ^ m)).eval
        (evalAtFree p) := by
  let σ := Fin 3 × Fin p × Fin p; let κ := Fin (2 * p * m)
  let X_ff : σ → ExteriorAlgebra R (κ → R) := fun s ↦
    if s.1 = 0 then bbDot p m s.2.1 s.2.2
    else if s.1 = 1 then ffDot p m s.2.1 s.2.2 else bfDot p m s.2.1 s.2.2
  have hX : ∀ s : σ, X_ff s ∈ evenPosSubmodule R (κ → R) := fun ⟨k, i, j⟩ ↦ by
    dsimp only [X_ff]; fin_cases k
    · change (if (0 : Fin 3) = 0 then bbDot p m i j else _) ∈ evenPosSubmodule R (κ → R)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), bbDot_def]
      exact Submodule.sum_mem _ fun _ _ ↦ ι_mul_ι_mem_evenPos _ _
    · change (if (1 : Fin 3) = 0 then _ else if (1 : Fin 3) = 1 then ffDot p m i j else _) ∈
        evenPosSubmodule R (κ → R)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ffDot_def]
      exact Submodule.sum_mem _ fun _ _ ↦ ι_mul_ι_mem_evenPos _ _
    · change (if (2 : Fin 3) = 0 then _ else if (2 : Fin 3) = 1 then _ else bfDot p m i j) ∈
        evenPosSubmodule R (κ → R)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), bfDot_def]
      exact Submodule.sum_mem _ fun _ _ ↦ ι_mul_ι_mem_evenPos _ _
  let coeff : σ → R := fun s ↦ if s.1 = 2 then c else -c
  let u : σ → σ := fun ⟨k, i, j⟩ ↦
    if k = 0 then (0, i, j) else if k = 1 then (2, i, i) else (2, i, j)
  let v : σ → σ := fun ⟨k, i, j⟩ ↦
    if k = 0 then (1, i, j) else if k = 1 then (2, j, j) else (2, i, j)
  have hMain := expDiffOp_exp_bilinear X_ff hX coeff u v (n := p * m) (N := n)
    (by simp [κ, Nat.mul_assoc]) hn
  have hD : (∑ a : σ, coeff a • ((MvPolynomial.pderiv (u a)).toLinearMap ∘ₗ
      (MvPolynomial.pderiv (v a)).toLinearMap)) = fourFermiDiffOp p c := by
    rw [fourFermiDiffOp_def, Fintype.sum_prod_type, Fin.sum_univ_three]
    have h0 : (∑ x : Fin p × Fin p, coeff (0, x) •
        ((MvPolynomial.pderiv (R := R) (u (0, x))).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (R := R) (v (0, x))).toLinearMap)) =
        (-c) • ∑ i : Fin p, ∑ j : Fin p,
          (MvPolynomial.pderiv (R := R) (0, i, j)).toLinearMap ∘ₗ
            (MvPolynomial.pderiv (R := R) (1, i, j)).toLinearMap := by
      simp only [coeff, u, v, show ((0 : Fin 3) = 2) ↔ False by decide, ↓reduceIte,
        Fintype.sum_prod_type, ← Finset.smul_sum]
    have h1 : (∑ x : Fin p × Fin p, coeff (1, x) •
        ((MvPolynomial.pderiv (R := R) (u (1, x))).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (R := R) (v (1, x))).toLinearMap)) =
        (-c) • ∑ i : Fin p, ∑ j : Fin p,
          (MvPolynomial.pderiv (R := R) (2, i, i)).toLinearMap ∘ₗ
            (MvPolynomial.pderiv (R := R) (2, j, j)).toLinearMap := by
      simp only [coeff, u, v, show ((1 : Fin 3) = 2) ↔ False by decide,
        show ((1 : Fin 3) = 0) ↔ False by decide, ↓reduceIte,
        Fintype.sum_prod_type, ← Finset.smul_sum]
    have h2 : (∑ x : Fin p × Fin p, coeff (2, x) •
        ((MvPolynomial.pderiv (R := R) (u (2, x))).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (R := R) (v (2, x))).toLinearMap)) =
        -((-c) • ∑ i : Fin p, ∑ j : Fin p,
          (MvPolynomial.pderiv (R := R) (2, i, j)).toLinearMap ∘ₗ
            (MvPolynomial.pderiv (R := R) (2, i, j)).toLinearMap) := by
      simp only [coeff, u, v, show ((2 : Fin 3) = 0) ↔ False by decide,
        show ((2 : Fin 3) = 1) ↔ False by decide, ↓reduceIte,
        Fintype.sum_prod_type, ← Finset.smul_sum, neg_smul, neg_neg]
    rw [h0, h1, h2]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub]
    abel
  have htp (k : κ) : toPolyExt R σ κ (ExteriorAlgebra.ι R (Pi.single k (1 : R))) =
      ExteriorAlgebra.ι (MvPolynomial σ R) (Pi.single k (1 : MvPolynomial σ R)) := by
    simp only [toPolyExt, ExteriorAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact congrArg (ExteriorAlgebra.ι _) (funext fun j ↦ by by_cases h : j = k <;> simp [h])
  have hL : (∑ s : σ, (MvPolynomial.X s : MvPolynomial σ R) • toPolyExt R σ κ (X_ff s)) =
      transQuadAction p m (Matrix.of fun i j ↦ (MvPolynomial.X (0, i, j) : MvPolynomial σ R))
        (Matrix.of fun i j ↦ (MvPolynomial.X (1, i, j) : MvPolynomial σ R))
        (Matrix.of fun i j ↦ (MvPolynomial.X (2, i, j) : MvPolynomial σ R)) := by
    simp only [σ, Fintype.sum_prod_type, Fin.sum_univ_three, transQuadAction_def, Matrix.of_apply,
      X_ff, show ((1 : Fin 3) = 0) ↔ False by decide,
      show ((2 : Fin 3) = 0) ↔ False by decide, show ((2 : Fin 3) = 1) ↔ False by decide,
      ↓reduceIte, bbDot_def, ffDot_def, bfDot_def, map_sum, map_mul, htp,
      Finset.sum_add_distrib, add_assoc]
  have htopL : (Pi.basisFun (MvPolynomial σ R) κ).topIntegral (grassmannExp (p * m)
      (∑ s : σ, (MvPolynomial.X s : MvPolynomial σ R) • toPolyExt R σ κ (X_ff s))) =
      (-1 : MvPolynomial σ R) ^ (m * p * (p + 1) / 2) *
        (isAlternating_pfaffianSourceMat p
          (Matrix.of fun i j ↦ (MvPolynomial.X (0, i, j) : MvPolynomial σ R))
          (Matrix.of fun i j ↦ (MvPolynomial.X (1, i, j) : MvPolynomial σ R))
          (Matrix.of fun i j ↦ (MvPolynomial.X (2, i, j) : MvPolynomial σ R))).pfaffian ^ m := by
    rw [hL, ← transQuadPartitionRing_def, transQuadPartitionRing_eq_sign_mul_pfaffian_pow]
  dsimp only at hMain; rw [hD, htopL] at hMain
  rw [congrArg (MvPolynomial.eval (evalAtFree p)) hMain, ← evalExtHom_topIntegral (evalAtFree p)]
  have hexp (ω : ExteriorAlgebra (MvPolynomial σ R) (κ → MvPolynomial σ R)) :
      evalExtHom (evalAtFree p) (grassmannExp (p * m) ω) =
        grassmannExp (p * m) (evalExtHom (evalAtFree p) ω) := by
    simp only [grassmannExp_def, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show algebraMap ℚ (MvPolynomial σ R) (k.factorial : ℚ)⁻¹ =
        MvPolynomial.C (algebraMap ℚ R (k.factorial : ℚ)⁻¹) by
      rw [IsScalarTower.algebraMap_apply ℚ R (MvPolynomial σ R), MvPolynomial.algebraMap_eq],
      evalExtHom_smul, map_pow, MvPolynomial.eval_C, algebraMap_smul]
  have hsm (r : R) (z : ExteriorAlgebra (MvPolynomial σ R) (κ → MvPolynomial σ R)) :
      evalExtHom (evalAtFree p) (r • z) = r • evalExtHom (evalAtFree p) z := by
    rw [← algebraMap_smul (MvPolynomial σ R) r z, evalExtHom_smul, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval_C]
  have hQL : evalExtHom (evalAtFree p)
      (∑ a : σ, coeff a • (toPolyExt R σ κ (X_ff (u a)) * toPolyExt R σ κ (X_ff (v a))) +
        ∑ s : σ, (MvPolynomial.X s : MvPolynomial σ R) • toPolyExt R σ κ (X_ff s)) =
      transFourFermiAction p m c := by
    simp only [map_add, map_sum, evalExtHom_smul, MvPolynomial.eval_X]
    simp_rw [hsm, map_mul]; dsimp only [σ]; simp_rw [evalExtHom_toPolyExt]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, evalAtFree,
      show ((0 : Fin 3) = 2) ↔ False by decide, show ((1 : Fin 3) = 2) ↔ False by decide,
      show ((1 : Fin 3) = 0) ↔ False by decide, show ((2 : Fin 3) = 0) ↔ False by decide,
      show ((2 : Fin 3) = 1) ↔ False by decide, false_and, true_and, ↓reduceIte, zero_smul,
      Finset.sum_const_zero, ite_smul, one_smul, zero_add, coeff, u, v, X_ff, neg_smul,
      Finset.sum_neg_distrib]
    have hfree : (∑ i : Fin p, ∑ j : Fin p, if i = j then bfDot (R := R) p m i j else 0) =
        ∑ i : Fin p, bfDot p m i i := Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]; simp
    rw [hfree, transFourFermiAction_def]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub,
      ← Finset.smul_sum]
    abel
  rw [hexp, hQL, transPartitionFnRing_def]

/-- **Pfaffian–Wick exponential-derivative representation** over `ℝ`. -/
theorem transPartitionFn_eq_diffOp_pfaffian (p m : ℕ) (c : ℝ) :
    transPartitionFn p m c =
      (expDiffOp (fourFermiDiffOp p c) (p * m)
        ((-1 : MvPolynomial (Fin 3 × Fin p × Fin p) ℝ) ^ (m * p * (p + 1) / 2) *
          (isAlternating_pfaffianSourceMat p
            (Matrix.of fun i j ↦ MvPolynomial.X (0, i, j))
            (Matrix.of fun i j ↦ MvPolynomial.X (1, i, j))
            (Matrix.of fun i j ↦ MvPolynomial.X (2, i, j))).pfaffian ^ m)).eval
        (evalAtFree p) :=
  transPartitionFnRing_eq_diffOp_pfaffian p m c le_rfl

end

end ExponentialDerivative

end Papers.arxiv_2510_20398
