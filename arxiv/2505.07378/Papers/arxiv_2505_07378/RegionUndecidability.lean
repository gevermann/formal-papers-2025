module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaqiao Li, "Undecidability of Polynomial
   Inequalities in Subset Densities and Additive Energies", arXiv:2505.07378 (v1),
   https://arxiv.org/abs/2505.07378, DOI: https://doi.org/10.1016/j.tcs.2026.115911. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.EffectiveAlgebra.MvPolynomial
public import Papers.arxiv_2505_07378.BollobasRegionReduction

import PaperLib.NumberTheory.Diophantine.DPRM

/-!
# Undecidability of Region Non-Negativity and Subset Density–Energy Polynomial Inequalities

Formalization of the computability and undecidability reductions for Lemma 3
(`\label{lem:q-undecidable}`, Section 2.1), Lemma 6 (`\label{lem:und_p_on_Sk}`, Section 3.2), and
Theorem 2 (`\label{thm:density-Energy-undecidable}`, Sections 1 and 3.2) of Yaqiao Li,
*Undecidability of Polynomial Inequalities in Subset Densities and Additive Energies*
(`arXiv:2505.07378`), together with the bounded-degree computable Hatami–Norine reduction family
feeding downstream into Theorem 1. All declarations in this
module are proved unconditionally under standard Lean axioms.

Theorem 2 is established both for normalized additive energy `Finset.normAddEnergy` (`E(A) / |G|^3`,
matching the standing convention adopted in Section 3.1 of `arXiv:2505.07378`) and for unnormalized
additive energy `Finset.addEnergy` (`E(A)` as introduced in Equation (1) of Section 1).

## Main declarations

* `primrec_of_fin`, `specializeFirstNat`, `specializeFirstNat_def`, `eval_specializeFirstNat`,
  `totalDegree_specializeFirstNat_le`, `computable_specializeFirstNat`:
  primitive recursiveness of maps out of `Fin k`, parameter specialization of `Fin 1 ⊕ Fin m`
  polynomials, total-degree preservation, and computability.
* `computable_shiftedSqSubOne`, `totalDegree_shiftedSqSubOne_le`, `computable_padVars`,
  `totalDegree_padVars_le`, `computable₂_reciprocalHomogenizeWith`,
  `computable_reciprocalHomogenize`, `totalDegree_reciprocalHomogenizeWith_le`,
  `totalDegree_reciprocalHomogenize_le`, `computable_energyDerivWeight`,
  `computable_energyPenaltyConst`, `computable_energyReductionPoly`, `computable_flipUnitVars`,
  `totalDegree_flipUnitVars_le`, `computable_bollobasPenaltyConst`,
  `computable_bollobasReductionPoly`, `totalDegree_bollobasReductionPoly_le`: computability and
  explicit degree bounds for all algebraic and analytic polynomial reductions.
* `exists_arity_not_computablePred_forall_nat_nonneg`, `not_computablePred_forall_nat_nonneg`,
  `exists_arity_not_computablePred_forall_pos_nat_nonneg`: Matiyasevich undecidability of
  multivariate integer polynomial non-negativity over `ℕ^k` and `(ℕ+)^k`.
* `exists_arity_not_computablePred_forall_unitReciprocalSet_nonneg`,
  `not_computablePred_forall_unitReciprocalSet_nonneg`: Lemma 6, undecidability of multivariate
  polynomial non-negativity on `unitReciprocalSet^k`.
* `exists_arity_not_computablePred_forall_bollobasRegion_nonneg`,
  `not_computablePred_forall_bollobasRegion_nonneg`,
  `exists_bounded_bollobasReduction_not_computablePred`: Lemma 3, undecidability of multivariate
  polynomial non-negativity on `DenseGraphLimits.bollobasRegion^k`, and the uniformly
  degree-bounded computable family with Turán-knot witness extraction.
* `exists_arity_not_computablePred_forall_energyRegion_nonneg`,
  `not_computablePred_forall_energyRegion_nonneg`,
  `exists_arity_not_computablePred_forall_subsetDensity_normAddEnergy_nonneg`,
  `not_computablePred_forall_subsetDensity_normAddEnergy_nonneg`,
  `unnormalizedEnergyReductionPoly`, `unnormalizedEnergyReductionPoly_def`,
  `eval_map_unnormalizedEnergyReductionPoly`, `computable_unnormalizedEnergyReductionPoly`,
  `forall_subsetDensity_addEnergy_nonneg_iff_univ`,
  `forall_unitReciprocalSet_nonneg_iff_subsetDensity_addEnergy`,
  `exists_arity_not_computablePred_forall_subsetDensity_addEnergy_nonneg`,
  `not_computablePred_forall_subsetDensity_addEnergy_nonneg`: Theorem 2 in region, normalized
  additive-energy, and unnormalized additive-energy formulations across every universe `Type u`.

## Source correspondence

Corresponds to Sections 1, 2.1, and 3.2 of `main.tex`
(`arXiv:2505.07378`), in `namespace Papers.arxiv_2505_07378`:

* `lem:q-undecidable`: `computable_flipUnitVars`, `totalDegree_flipUnitVars_le`,
  `computable_bollobasPenaltyConst`, `computable_bollobasReductionPoly`,
  `totalDegree_bollobasReductionPoly_le`,
  `exists_arity_not_computablePred_forall_bollobasRegion_nonneg`,
  `not_computablePred_forall_bollobasRegion_nonneg`,
  `exists_bounded_bollobasReduction_not_computablePred`
* `lem:und_p_on_Sk`: `primrec_of_fin`, `specializeFirstNat`, `computable_specializeFirstNat`,
  `computable_shiftedSqSubOne`, `computable_padVars`, `computable₂_reciprocalHomogenizeWith`,
  `computable_reciprocalHomogenize`, `exists_arity_not_computablePred_forall_nat_nonneg`,
  `not_computablePred_forall_nat_nonneg`,
  `exists_arity_not_computablePred_forall_pos_nat_nonneg`,
  `exists_arity_not_computablePred_forall_unitReciprocalSet_nonneg`,
  `not_computablePred_forall_unitReciprocalSet_nonneg`
* `thm:density-Energy-undecidable`: `computable_energyDerivWeight`,
  `computable_energyPenaltyConst`, `computable_energyReductionPoly`,
  `exists_arity_not_computablePred_forall_energyRegion_nonneg`,
  `not_computablePred_forall_energyRegion_nonneg`,
  `exists_arity_not_computablePred_forall_subsetDensity_normAddEnergy_nonneg`,
  `not_computablePred_forall_subsetDensity_normAddEnergy_nonneg`,
  `unnormalizedEnergyReductionPoly`, `computable_unnormalizedEnergyReductionPoly`,
  `forall_subsetDensity_addEnergy_nonneg_iff_univ`,
  `forall_unitReciprocalSet_nonneg_iff_subsetDensity_addEnergy`,
  `exists_arity_not_computablePred_forall_subsetDensity_addEnergy_nonneg`,
  `not_computablePred_forall_subsetDensity_addEnergy_nonneg`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_07378

open scoped BigOperators MvPolynomial
open MvPolynomial

/-! ### 1. Computability and Degree Bounds of the Polynomial Reductions -/

/-- Every map out of `Fin k` into a `Primcodable` type is primitive recursive. -/
theorem primrec_of_fin {k : ℕ} {β : Type*} [Primcodable β] (g : Fin k → β) : Primrec g := by
  cases k with
  | zero =>
    refine Nat.Primrec.zero.of_eq fun n ↦ ?_
    cases h : Encodable.decode (α := Fin 0) n with
    | none => rfl
    | some i => exact i.elim0
  | succ k =>
    have hget : Primrec fun i : Fin (k + 1) ↦ (List.ofFn g)[i.1]? :=
      (Primrec.list_getElem?₁ (List.ofFn g)).comp Primrec.fin_val
    refine (Primrec.option_casesOn hget (Primrec.const (g 0)) Primrec.snd.to₂).of_eq fun i ↦ ?_
    have hi : i.1 < (List.ofFn g).length := by simp [i.2]
    rw [List.getElem?_eq_getElem hi, List.getElem_ofFn]

private lemma primrec_coeff_fin_int {k : ℕ} :
    Primrec (fun p : MvPolynomial (Fin k) ℤ ↦ p.coeff) :=
  (Primrec.of_equiv (e := equivFinsupp (Fin k) ℤ)).of_eq equivFinsupp_apply

private lemma totalDegree_finset_sum_le {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) {B : ℕ} (hf : ∀ a ∈ s, (f a).totalDegree ≤ B) :
    (∑ a ∈ s, f a).totalDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le
      (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

private lemma totalDegree_finset_prod_le {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ a ∈ s, f a).totalDegree ≤ ∑ a ∈ s, (f a).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_sub_le {σ : Type*} (a b : MvPolynomial σ ℤ) :
    (a - b).totalDegree ≤ max a.totalDegree b.totalDegree := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add a (-b)).trans (max_le_max_left _ ?_)
  simpa only [neg_one_smul] using MvPolynomial.totalDegree_smul_le (-1 : ℤ) b

private lemma totalDegree_eval₂_C_le {σ τ R : Type*} [CommSemiring R] {f : σ → MvPolynomial τ R}
    (hf : ∀ s, (f s).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (MvPolynomial.eval₂ MvPolynomial.C f P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.eval₂_eq]
  refine totalDegree_finset_sum_le P.support _ fun d hd ↦ ?_
  have hmul : (MvPolynomial.C (P.coeff d) * ∏ i ∈ d.support, f i ^ d i).totalDegree ≤
      (∏ i ∈ d.support, f i ^ d i).totalDegree := by
    have h := MvPolynomial.totalDegree_mul (MvPolynomial.C (P.coeff d))
      (∏ i ∈ d.support, f i ^ d i)
    rwa [MvPolynomial.totalDegree_C, zero_add] at h
  have hprod : (∏ i ∈ d.support, f i ^ d i).totalDegree ≤ ∑ i ∈ d.support, d i := by
    refine (totalDegree_finset_prod_le d.support _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact (MvPolynomial.totalDegree_pow (f i) (d i)).trans
      ((Nat.mul_le_mul_left (d i) (hf i)).trans_eq (Nat.mul_one _))
  exact (hmul.trans hprod).trans (MvPolynomial.le_totalDegree hd)

/-- Specializes the leading variable `Sum.inl 0` of `P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ` to
`(e : ℤ)`. -/
noncomputable def specializeFirstNat {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (e : ℕ) :
    MvPolynomial (Fin m) ℤ :=
  MvPolynomial.eval₂ MvPolynomial.C (Sum.elim (fun _ ↦ MvPolynomial.C (e : ℤ)) MvPolynomial.X) P

/-- Definitional unfolding of `specializeFirstNat`. -/
theorem specializeFirstNat_def {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (e : ℕ) :
    specializeFirstNat P e =
      MvPolynomial.eval₂ MvPolynomial.C
        (Sum.elim (fun _ ↦ MvPolynomial.C (e : ℤ)) MvPolynomial.X) P :=
  rfl

@[simp, grind =]
theorem eval_specializeFirstNat {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (e : ℕ)
    (w : Fin m → ℤ) :
    MvPolynomial.eval w (specializeFirstNat P e) =
      MvPolynomial.eval (Sum.elim ![(e : ℤ)] w) P := by
  rw [specializeFirstNat_def]
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂_C, MvPolynomial.eval_C, MvPolynomial.eval_C]
  | add p q ihp ihq => rw [MvPolynomial.eval₂_add, map_add, map_add, ihp, ihq]
  | mul_X p s ih =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, map_mul, MvPolynomial.eval_X, ih]
    congr 1
    rcases s with i | j
    · fin_cases i; simp
    · simp

/-- Specializing the first variable of `P` to `(e : ℤ)` does not increase `totalDegree`. -/
theorem totalDegree_specializeFirstNat_le {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (e : ℕ) :
    (specializeFirstNat P e).totalDegree ≤ P.totalDegree := by
  rw [specializeFirstNat_def]
  refine totalDegree_eval₂_C_le (fun s ↦ ?_) P
  rcases s with _ | j
  · dsimp only [Sum.elim_inl]
    exact (MvPolynomial.totalDegree_C (e : ℤ)).le.trans (Nat.zero_le 1)
  · simp

/-- For any fixed `P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ`, `e ↦ specializeFirstNat P e` is computable.
-/
theorem computable_specializeFirstNat {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    Computable (specializeFirstNat P) := by
  have hx : Primrec₂ fun (e : ℕ) (s : Fin 1 ⊕ Fin m) ↦
      (Sum.elim (fun _ ↦ MvPolynomial.C (e : ℤ)) MvPolynomial.X s : MvPolynomial (Fin m) ℤ) :=
    Primrec₂.mk <| (Primrec.sumCasesOn Primrec.snd
      (primrec_C.comp (Computability.primrec_int_ofNat.comp (Primrec.fst.comp Primrec.fst))).to₂
      (primrec_X.comp Primrec.snd).to₂).of_eq fun ⟨_, s⟩ ↦ by cases s <;> rfl
  exact (computable_eval₂ primrec_C.to_comp hx.to_comp (Computable.const P)).of_eq
    fun e ↦ (specializeFirstNat_def P e).symm

/-- `shiftedSqSubOne` is computable at every fixed arity `k`. -/
theorem computable_shiftedSqSubOne {k : ℕ} : Computable (shiftedSqSubOne (k := k)) := by
  have hx : Primrec₂ fun (_ : MvPolynomial (Fin k) ℤ) (i : Fin k) ↦
      (MvPolynomial.X i - 1 : MvPolynomial (Fin k) ℤ) :=
    Primrec₂.mk <| (primrec_of_fin fun i : Fin k ↦ (MvPolynomial.X i - 1 : MvPolynomial (Fin k) ℤ)
      ).comp Primrec.snd
  have haeval := computable_eval₂ primrec_C.to_comp hx.to_comp Computable.id
  refine ((haeval.pow (Computable.const 2)).sub (Computable.const 1)).of_eq fun P ↦ ?_
  rw [shiftedSqSubOne_def, MvPolynomial.aeval_def]
  rfl

/-- `shiftedSqSubOne P` has total degree at most `2 * P.totalDegree`. -/
theorem totalDegree_shiftedSqSubOne_le {k : ℕ} (P : MvPolynomial (Fin k) ℤ) :
    (shiftedSqSubOne P).totalDegree ≤ 2 * P.totalDegree := by
  rw [shiftedSqSubOne_def, MvPolynomial.aeval_def]
  have hsub1 : ∀ i : Fin k, (MvPolynomial.X i - 1 : MvPolynomial (Fin k) ℤ).totalDegree ≤ 1 :=
    fun i ↦ (totalDegree_sub_le _ _).trans
      (max_le (MvPolynomial.totalDegree_X i).le (MvPolynomial.totalDegree_one.le.trans (by omega)))
  set Q := MvPolynomial.eval₂ MvPolynomial.C (fun i : Fin k ↦ MvPolynomial.X i - 1) P
  have hQ2 : (Q ^ 2).totalDegree ≤ 2 * P.totalDegree :=
    (MvPolynomial.totalDegree_pow Q 2).trans
      (Nat.mul_le_mul_left 2 (totalDegree_eval₂_C_le hsub1 P))
  exact (totalDegree_sub_le (Q ^ 2) 1).trans
    (max_le hQ2 (MvPolynomial.totalDegree_one.le.trans (Nat.zero_le _)))

/-- Variable padding `padVars hk` is computable for any `hk : k ≤ k'`. -/
theorem computable_padVars {k k' : ℕ} (hk : k ≤ k') : Computable (padVars hk) :=
  (computable_rename (primrec_of_fin (Fin.castLE hk)).to_comp).of_eq fun P ↦ (padVars_def hk P).symm

/-- Variable padding `padVars hk` does not increase `totalDegree`. -/
theorem totalDegree_padVars_le {k k' : ℕ} (hk : k ≤ k') (P : MvPolynomial (Fin k) ℤ) :
    (padVars hk P).totalDegree ≤ P.totalDegree := by
  rw [padVars_def]
  exact MvPolynomial.totalDegree_rename_le (Fin.castLE hk) P

/-- `reciprocalHomogenizeWith` is jointly computable in `(D, q)` at fixed arity `k`. -/
theorem computable₂_reciprocalHomogenizeWith {k : ℕ} :
    Computable₂ (reciprocalHomogenizeWith (k := k)) := by
  have hsingle : Computable₂ fun (p : (ℕ × MvPolynomial (Fin k) ℤ) × (Fin k →₀ ℕ) × ℤ)
      (i : Fin k) ↦ Finsupp.single i (p.1.1 - p.2.1 i) :=
    Computable₂.mk <| Finsupp.primrec₂_single.to_comp.comp Computable.snd
      (Primrec.nat_sub.to_comp.comp
        (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Finsupp.primrec₂_apply.to_comp.comp
          (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd))
  have hexp : Computable fun p : (ℕ × MvPolynomial (Fin k) ℤ) × (Fin k →₀ ℕ) × ℤ ↦
      ((List.finRange k).map fun i ↦ Finsupp.single i (p.1.1 - p.2.1 i)).sum :=
    Computable.list_sum (Computable.list_map (Computable.const (List.finRange k)) hsingle)
  have hterm : Computable fun p : (ℕ × MvPolynomial (Fin k) ℤ) × (Fin k →₀ ℕ) × ℤ ↦
      MvPolynomial.monomial
        (((List.finRange k).map fun i ↦ Finsupp.single i (p.1.1 - p.2.1 i)).sum) p.2.2 :=
    primrec₂_monomial.to_comp.comp hexp (Computable.snd.comp Computable.snd)
  refine Computable₂.mk <| (Finsupp.computable_sum
    (fun dq : ℕ × MvPolynomial (Fin k) ℤ ↦ dq.2.coeff)
    (fun dq m c ↦ MvPolynomial.monomial
      (((List.finRange k).map fun i ↦ Finsupp.single i (dq.1 - m i)).sum) c)
    (primrec_coeff_fin_int.to_comp.comp Computable.snd) hterm).of_eq fun ⟨D, q⟩ ↦ ?_
  rw [reciprocalHomogenizeWith_def, Finsupp.sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Fin.sum_univ_def]

/-- `reciprocalHomogenize` is computable at every fixed arity `k`. -/
theorem computable_reciprocalHomogenize {k : ℕ} :
    Computable (reciprocalHomogenize (k := k)) :=
  (computable₂_reciprocalHomogenizeWith.comp primrec_totalDegree.to_comp Computable.id).of_eq
    fun q ↦ (reciprocalHomogenize_def q).symm

/-- `reciprocalHomogenizeWith D q` has total degree at most `k * D`. -/
theorem totalDegree_reciprocalHomogenizeWith_le {k : ℕ} (D : ℕ) (q : MvPolynomial (Fin k) ℤ) :
    (reciprocalHomogenizeWith D q).totalDegree ≤ k * D := by
  rw [reciprocalHomogenizeWith_def]
  refine totalDegree_finset_sum_le q.support _ fun m _ ↦ ?_
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have hsum : ∀ s : Finset (Fin k),
      ((∑ i ∈ s, Finsupp.single i (D - m i)).sum fun _ e ↦ e) = ∑ i ∈ s, (D - m i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, ih, Finset.sum_insert has]
  change ((∑ i, Finsupp.single i (D - m i)).sum fun _ e ↦ e) ≤ k * D
  rw [hsum Finset.univ]
  exact (Finset.sum_le_sum fun i _ ↦ Nat.sub_le D (m i)).trans_eq (by simp)

/-- `reciprocalHomogenize q` has total degree at most `k * q.totalDegree`. -/
theorem totalDegree_reciprocalHomogenize_le {k : ℕ} (q : MvPolynomial (Fin k) ℤ) :
    (reciprocalHomogenize q).totalDegree ≤ k * q.totalDegree := by
  rw [reciprocalHomogenize_def]
  exact totalDegree_reciprocalHomogenizeWith_le q.totalDegree q

/-- `energyDerivWeight` is computable at every fixed arity `k`. -/
theorem computable_energyDerivWeight {k : ℕ} : Computable (energyDerivWeight (k := k)) := by
  have hdeg : Computable fun m : Fin k →₀ ℕ ↦ m.sum fun _ e ↦ e :=
    Finsupp.computable_sum id (fun _ _ e ↦ e) Computable.id (Computable.snd.comp Computable.snd)
  have hd : Computable fun q : MvPolynomial (Fin k) ℤ × (Fin k →₀ ℕ) × ℤ ↦
      q.2.1.sum fun _ e ↦ e :=
    hdeg.comp (Computable.fst.comp Computable.snd)
  have hterm : Computable fun q : MvPolynomial (Fin k) ℤ × (Fin k →₀ ℕ) × ℤ ↦
      q.2.2.natAbs * (q.2.1.sum fun _ e ↦ e) * ((q.2.1.sum fun _ e ↦ e) + 1) :=
    ((Computability.primrec_int_natAbs.to_comp.comp (Computable.snd.comp Computable.snd)).mul
      hd).mul (hd.add (Computable.const 1))
  exact (Finsupp.computable_sum (fun p : MvPolynomial (Fin k) ℤ ↦ p.coeff)
    (fun _ m c ↦ c.natAbs * (m.sum fun _ e ↦ e) * ((m.sum fun _ e ↦ e) + 1))
    primrec_coeff_fin_int.to_comp hterm).of_eq fun _ ↦ rfl

/-- `energyPenaltyConst` is computable at every fixed arity `k`. -/
theorem computable_energyPenaltyConst {k : ℕ} : Computable (energyPenaltyConst (k := k)) :=
  ((Computable.const 1).add ((Computable.const 30).mul computable_energyDerivWeight)).of_eq
    fun p ↦ (energyPenaltyConst_def p).symm

/-- `energyReductionPoly` is computable at every fixed arity `k`. -/
theorem computable_energyReductionPoly {k : ℕ} : Computable (energyReductionPoly (k := k)) := by
  have hpen : Computable fun p : MvPolynomial (Fin k) ℤ ↦
      (MvPolynomial.C (energyPenaltyConst p : ℤ) : MvPolynomial (Fin k ⊕ Fin k) ℤ) :=
    primrec_C.to_comp.comp (Computable.natCast computable_energyPenaltyConst)
  exact ((computable_rename Primrec.sumInl.to_comp).add
    (hpen.mul (Computable.const
      (∑ i : Fin k, (MvPolynomial.X (Sum.inl i) ^ 3 - MvPolynomial.X (Sum.inr i)))))).of_eq
    fun p ↦ (energyReductionPoly_def p).symm

/-- `flipUnitVars` is computable at every fixed arity `k`. -/
theorem computable_flipUnitVars {k : ℕ} : Computable (flipUnitVars (k := k)) := by
  have hx : Primrec₂ fun (_ : MvPolynomial (Fin k) ℤ) (i : Fin k) ↦
      (1 - MvPolynomial.X i : MvPolynomial (Fin k) ℤ) :=
    Primrec₂.mk <| (primrec_of_fin fun i : Fin k ↦ (1 - MvPolynomial.X i : MvPolynomial (Fin k) ℤ)
      ).comp Primrec.snd
  refine (computable_eval₂ primrec_C.to_comp hx.to_comp Computable.id).of_eq fun p ↦ ?_
  rw [flipUnitVars_def, MvPolynomial.aeval_def]
  rfl

/-- `flipUnitVars p` has total degree at most `p.totalDegree`. -/
theorem totalDegree_flipUnitVars_le {k : ℕ} (p : MvPolynomial (Fin k) ℤ) :
    (flipUnitVars p).totalDegree ≤ p.totalDegree := by
  rw [flipUnitVars_def, MvPolynomial.aeval_def]
  exact totalDegree_eval₂_C_le (fun i ↦ (totalDegree_sub_le _ _).trans
    (max_le (MvPolynomial.totalDegree_one.le.trans (by omega)) (MvPolynomial.totalDegree_X i).le)) p

/-- `bollobasPenaltyConst` is computable at every fixed arity `k`. -/
theorem computable_bollobasPenaltyConst {k : ℕ} : Computable (bollobasPenaltyConst (k := k)) :=
  ((Computable.const 1).add (computable_energyDerivWeight.comp computable_flipUnitVars)).of_eq
    fun p ↦ (bollobasPenaltyConst_def p).symm

/-- `bollobasReductionPoly` is computable at every fixed arity `k`. -/
theorem computable_bollobasReductionPoly {k : ℕ} : Computable (bollobasReductionPoly (k := k)) := by
  have hpen : Computable fun p : MvPolynomial (Fin k) ℤ ↦
      (MvPolynomial.C (bollobasPenaltyConst p : ℤ) : MvPolynomial (Fin k ⊕ Fin k) ℤ) :=
    primrec_C.to_comp.comp (Computable.natCast computable_bollobasPenaltyConst)
  refine (((computable_rename Primrec.sumInl.to_comp).comp computable_flipUnitVars).add
    (hpen.mul (Computable.const (∑ i : Fin k, (MvPolynomial.X (Sum.inr i) -
      (2 * MvPolynomial.X (Sum.inl i) ^ 2 - MvPolynomial.X (Sum.inl i))))))).of_eq fun p ↦ ?_
  rw [bollobasReductionPoly_def, bollobasReductionPolyWith_def]

/-- `bollobasReductionPoly p` has total degree at most `max p.totalDegree 2`. -/
theorem totalDegree_bollobasReductionPoly_le {k : ℕ} (p : MvPolynomial (Fin k) ℤ) :
    (bollobasReductionPoly p).totalDegree ≤ max p.totalDegree 2 := by
  rw [bollobasReductionPoly_def, bollobasReductionPolyWith_def]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact ((MvPolynomial.totalDegree_rename_le Sum.inl (flipUnitVars p)).trans
      (totalDegree_flipUnitVars_le p)).trans (le_max_left _ 2)
  · refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans (le_max_right p.totalDegree 2)
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine totalDegree_finset_sum_le Finset.univ _ fun i _ ↦ ?_
    refine (totalDegree_sub_le _ _).trans
      (max_le ((MvPolynomial.totalDegree_X _).le.trans (by omega))
        ((totalDegree_sub_le _ _).trans
          (max_le ?_ ((MvPolynomial.totalDegree_X _).le.trans (by omega)))))
    have h2 : (2 : MvPolynomial (Fin k ⊕ Fin k) ℤ).totalDegree = 0 := by
      rw [show (2 : MvPolynomial (Fin k ⊕ Fin k) ℤ) = MvPolynomial.C 2 from rfl,
        MvPolynomial.totalDegree_C]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [h2, zero_add]
    exact (MvPolynomial.totalDegree_pow _ 2).trans
      (Nat.mul_le_mul_left 2 (MvPolynomial.totalDegree_X _).le)

/-! ### 2. Matiyasevich Undecidability of Polynomial Non-Negativity over `ℕ` and `ℕ+` -/

/-- Fixed-arity Matiyasevich non-negativity undecidability over `ℕ`: there exists `k₀ ≥ 6` such that
for every `k ≥ k₀`, deciding whether `q ∈ MvPolynomial (Fin k) ℤ` is nonnegative on `ℕ^k` is not a
computable predicate. -/
theorem exists_arity_not_computablePred_forall_nat_nonneg :
    ∃ k₀ : ℕ, 6 ≤ k₀ ∧ ∀ k ≥ k₀,
      ¬ ComputablePred fun q : MvPolynomial (Fin k) ℤ ↦
        ∀ n : Fin k → ℕ, 0 ≤ MvPolynomial.eval (fun i ↦ (n i : ℤ)) q := by
  obtain ⟨m, P, hP_undec⟩ := not_computablePred_exists_eval_nat_eq_zero
  refine ⟨max m 6, le_max_right m 6, fun k hk hcomp ↦ hP_undec ?_⟩
  have hm : m ≤ k := (le_max_left m 6).trans hk
  let red : ℕ → MvPolynomial (Fin k) ℤ := fun e ↦ padVars hm ((specializeFirstNat P e) ^ 2 - 1)
  have hred : Computable red :=
    (computable_padVars hm).comp
      (((computable_specializeFirstNat P).pow (Computable.const 2)).sub (Computable.const 1))
  refine ComputablePred.computable_of_manyOneReducible ⟨red, hred, fun e ↦ ?_⟩ hcomp.not
  push Not
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨n, hlt⟩ ↦ ?_⟩
  · let n : Fin k → ℕ := fun i ↦ if hi : i.1 < m then w ⟨i.1, hi⟩ else 0
    refine ⟨n, ?_⟩
    have hcast : ((fun i : Fin k ↦ (n i : ℤ)) ∘ Fin.castLE hm) = fun j : Fin m ↦ (w j : ℤ) := by
      ext j; simp [n, j.2]
    dsimp only [red]
    rw [eval_padVars, hcast, map_sub, map_pow, map_one, eval_specializeFirstNat, hw]
    norm_num
  · dsimp only [red] at hlt
    rw [eval_padVars, map_sub, map_pow, map_one, eval_specializeFirstNat] at hlt
    let w : Fin m → ℕ := fun j ↦ n (Fin.castLE hm j)
    refine ⟨w, ?_⟩
    have hcast : ((fun i : Fin k ↦ (n i : ℤ)) ∘ Fin.castLE hm) = fun j : Fin m ↦ (w j : ℤ) := rfl
    rw [hcast] at hlt
    set v : ℤ := MvPolynomial.eval (Sum.elim ![(e : ℤ)] fun j ↦ (w j : ℤ)) P
    have hv0 : v ^ 2 = 0 := by nlinarith [sq_nonneg v]
    exact sq_eq_zero_iff.mp hv0

/-- Matiyasevich undecidability of multivariate integer polynomial non-negativity over `ℕ^k`
uniformly across arities `k : ℕ`. -/
theorem not_computablePred_forall_nat_nonneg :
    ¬ ComputablePred fun s : (Σ k : ℕ, MvPolynomial (Fin k) ℤ) ↦
      ∀ n : Fin s.1 → ℕ, 0 ≤ MvPolynomial.eval (fun i ↦ (n i : ℤ)) s.2 := by
  intro hcomp
  obtain ⟨k₀, _, hundec⟩ := exists_arity_not_computablePred_forall_nat_nonneg
  exact hundec k₀ le_rfl (ComputablePred.computable_of_manyOneReducible
    ⟨fun q ↦ ⟨k₀, q⟩, computable_sigmaFin_mk k₀, fun _ ↦ Iff.rfl⟩ hcomp)

/-- Fixed-arity Matiyasevich non-negativity undecidability over positive integers `ℕ+`: there exists
`k₀ ≥ 6` such that for every `k ≥ k₀`, deciding whether `q ∈ MvPolynomial (Fin k) ℤ` is nonnegative
on `(ℕ+)^k` is not a computable predicate. -/
theorem exists_arity_not_computablePred_forall_pos_nat_nonneg :
    ∃ k₀ : ℕ, 6 ≤ k₀ ∧ ∀ k ≥ k₀,
      ¬ ComputablePred fun q : MvPolynomial (Fin k) ℤ ↦
        ∀ n : Fin k → ℕ, (∀ i, 1 ≤ n i) → 0 ≤ MvPolynomial.eval (fun i ↦ (n i : ℤ)) q := by
  obtain ⟨m, P, hP_undec⟩ := not_computablePred_exists_eval_nat_eq_zero
  refine ⟨max m 6, le_max_right m 6, fun k hk hcomp ↦ hP_undec ?_⟩
  have hm : m ≤ k := (le_max_left m 6).trans hk
  let red : ℕ → MvPolynomial (Fin k) ℤ := fun e ↦
    padVars hm (shiftedSqSubOne (specializeFirstNat P e))
  have hred : Computable red :=
    (computable_padVars hm).comp (computable_shiftedSqSubOne.comp (computable_specializeFirstNat P))
  refine ComputablePred.computable_of_manyOneReducible ⟨red, hred, fun e ↦ ?_⟩ hcomp.not
  have hspec : (∃ w : Fin m → ℕ,
      MvPolynomial.eval (Sum.elim ![(e : ℤ)] fun j ↦ (w j : ℤ)) P = 0) ↔
      (∃ w : Fin m → ℕ, MvPolynomial.eval (fun j ↦ (w j : ℤ)) (specializeFirstNat P e) = 0) :=
    exists_congr fun w ↦ by rw [eval_specializeFirstNat]
  exact hspec.trans ((exists_eval_nat_eq_zero_iff_not_forall_pos_nat_nonneg _).trans
    (not_congr (forall_pos_nat_nonneg_iff_padVars hm _)))

/-! ### 3. Undecidability of Non-Negativity on `unitReciprocalSet^k` -/

/-- Fixed-arity undecidability of polynomial non-negativity on `unitReciprocalSet^k`: there exists
`k₀ ≥ 6` such that for every `k ≥ k₀`, deciding whether `p ∈ MvPolynomial (Fin k) ℤ` is
nonnegative on `unitReciprocalSet^k` is not a computable predicate. -/
theorem exists_arity_not_computablePred_forall_unitReciprocalSet_nonneg :
    ∃ k₀ : ℕ, 6 ≤ k₀ ∧ ∀ k ≥ k₀,
      ¬ ComputablePred fun p : MvPolynomial (Fin k) ℤ ↦
        ∀ x : Fin k → ℝ, (∀ i, x i ∈ unitReciprocalSet) →
          0 ≤ MvPolynomial.eval x (p.map (Int.castRingHom ℝ)) := by
  obtain ⟨k₀, hk₀, hundec⟩ := exists_arity_not_computablePred_forall_pos_nat_nonneg
  refine ⟨k₀, hk₀, fun k hk hcomp ↦ hundec k hk ?_⟩
  exact ComputablePred.computable_of_manyOneReducible
    ⟨reciprocalHomogenize, computable_reciprocalHomogenize,
      forall_pos_nat_nonneg_iff_unitReciprocalSet⟩ hcomp

/-- Undecidability of polynomial non-negativity on `unitReciprocalSet^k` over arities `k ≥ 2`. -/
theorem not_computablePred_forall_unitReciprocalSet_nonneg :
    ¬ ComputablePred fun s : (Σ k : {k : ℕ // 2 ≤ k}, MvPolynomial (Fin k.1) ℤ) ↦
      ∀ x : Fin s.1.1 → ℝ, (∀ i, x i ∈ unitReciprocalSet) →
        0 ≤ MvPolynomial.eval x (s.2.map (Int.castRingHom ℝ)) := by
  intro hcomp
  obtain ⟨k₀, hk₀, hundec⟩ := exists_arity_not_computablePred_forall_unitReciprocalSet_nonneg
  have hk₂ : 2 ≤ k₀ := by omega
  exact hundec k₀ le_rfl (ComputablePred.computable_of_manyOneReducible
    ⟨fun p ↦ ⟨⟨k₀, hk₂⟩, p⟩, computable_sigmaFinGe_mk hk₂, fun _ ↦ Iff.rfl⟩ hcomp)

/-! ### 4. Undecidability on the Bollobás Region and Bounded-Degree Hatami–Norine Family -/

/-- Fixed-arity undecidability of polynomial non-negativity on
`DenseGraphLimits.bollobasRegion^k`: there exists `k₀ ≥ 6` such that for every `k ≥ k₀`, deciding
non-negativity of `q ∈ MvPolynomial (Fin k ⊕ Fin k) ℤ` on `bollobasRegion^k` is not a computable
predicate. -/
theorem exists_arity_not_computablePred_forall_bollobasRegion_nonneg :
    ∃ k₀ : ℕ, 6 ≤ k₀ ∧ ∀ k ≥ k₀,
      ¬ ComputablePred fun q : MvPolynomial (Fin k ⊕ Fin k) ℤ ↦
        ∀ x y : Fin k → ℝ,
          (∀ i, (x i, y i) ∈ DenseGraphLimits.bollobasRegion) →
          0 ≤ MvPolynomial.eval (Sum.elim x y) (q.map (Int.castRingHom ℝ)) := by
  obtain ⟨k₀, hk₀, hundec⟩ := exists_arity_not_computablePred_forall_unitReciprocalSet_nonneg
  refine ⟨k₀, hk₀, fun k hk hcomp ↦ hundec k hk ?_⟩
  exact ComputablePred.computable_of_manyOneReducible
    ⟨bollobasReductionPoly, computable_bollobasReductionPoly,
      forall_unitReciprocalSet_nonneg_iff_bollobasRegion⟩ hcomp

/-- Undecidability of polynomial non-negativity on `DenseGraphLimits.bollobasRegion^k` over arities
`k ≥ 6`. -/
theorem not_computablePred_forall_bollobasRegion_nonneg :
    ¬ ComputablePred fun s : (Σ k : {k : ℕ // 6 ≤ k}, MvPolynomial (Fin k.1 ⊕ Fin k.1) ℤ) ↦
      ∀ x y : Fin s.1.1 → ℝ,
        (∀ i, (x i, y i) ∈ DenseGraphLimits.bollobasRegion) →
        0 ≤ MvPolynomial.eval (Sum.elim x y) (s.2.map (Int.castRingHom ℝ)) := by
  intro hcomp
  obtain ⟨k₀, hk₀, hundec⟩ := exists_arity_not_computablePred_forall_bollobasRegion_nonneg
  exact hundec k₀ le_rfl (ComputablePred.computable_of_manyOneReducible
    ⟨fun q ↦ ⟨⟨k₀, hk₀⟩, q⟩, computable_sigmaFinSumGe_mk hk₀, fun _ ↦ Iff.rfl⟩ hcomp)

/-- Uniformly degree-bounded computable Hatami–Norine reduction family on `Fin k₀ ⊕ Fin k₀`
(`6 ≤ k₀`) with Turán-knot witness extraction and undecidable non-negativity on
`DenseGraphLimits.bollobasRegion^k₀`. -/
theorem exists_bounded_bollobasReduction_not_computablePred :
    ∃ (k₀ d₁ : ℕ) (_ : 6 ≤ k₀) (_ : 1 ≤ d₁)
      (F : ℕ → MvPolynomial (Fin k₀ ⊕ Fin k₀) ℤ),
      Computable F ∧
      (∀ e, (F e).totalDegree ≤ d₁) ∧
      (∀ e, ¬ (∀ x y : Fin k₀ → ℝ,
          (∀ i, (x i, y i) ∈ DenseGraphLimits.bollobasRegion) →
          0 ≤ MvPolynomial.eval (Sum.elim x y) ((F e).map (Int.castRingHom ℝ))) →
        ∃ n : Fin k₀ → ℕ, (∀ i, 1 ≤ n i) ∧
          MvPolynomial.eval
            (Sum.elim (fun i ↦ 1 - 1 / (n i : ℝ))
              (fun i ↦ 2 * (1 - 1 / (n i : ℝ)) ^ 2 - (1 - 1 / (n i : ℝ))))
            ((F e).map (Int.castRingHom ℝ)) < 0) ∧
      ¬ ComputablePred fun e : ℕ ↦
        ∀ x y : Fin k₀ → ℝ,
          (∀ i, (x i, y i) ∈ DenseGraphLimits.bollobasRegion) →
          0 ≤ MvPolynomial.eval (Sum.elim x y) ((F e).map (Int.castRingHom ℝ)) := by
  obtain ⟨m, P, hP_undec⟩ := not_computablePred_exists_eval_nat_eq_zero
  let k₀ : ℕ := max m 6
  have hk₀ : 6 ≤ k₀ := le_max_right m 6
  have hm : m ≤ k₀ := le_max_left m 6
  let d₁ : ℕ := max (k₀ * (2 * P.totalDegree)) 2
  have hd₁ : 1 ≤ d₁ := le_trans (by omega : 1 ≤ 2) (le_max_right _ 2)
  let pSeq : ℕ → MvPolynomial (Fin k₀) ℤ := fun e ↦
    reciprocalHomogenize (padVars hm (shiftedSqSubOne (specializeFirstNat P e)))
  let F : ℕ → MvPolynomial (Fin k₀ ⊕ Fin k₀) ℤ := fun e ↦ bollobasReductionPoly (pSeq e)
  have hcompF : Computable F :=
    computable_bollobasReductionPoly.comp
      (computable_reciprocalHomogenize.comp
        ((computable_padVars hm).comp
          (computable_shiftedSqSubOne.comp (computable_specializeFirstNat P))))
  refine ⟨k₀, d₁, hk₀, hd₁, F, hcompF, fun e ↦ ?_, fun e hnot ↦ ?_, fun hcomp ↦ hP_undec ?_⟩
  · have h1 : (shiftedSqSubOne (specializeFirstNat P e)).totalDegree ≤ 2 * P.totalDegree :=
      (totalDegree_shiftedSqSubOne_le _).trans
        (Nat.mul_le_mul_left 2 (totalDegree_specializeFirstNat_le P e))
    have h2 : (pSeq e).totalDegree ≤ k₀ * (2 * P.totalDegree) :=
      (totalDegree_reciprocalHomogenize_le _).trans
        (Nat.mul_le_mul_left k₀ ((totalDegree_padVars_le hm _).trans h1))
    exact (totalDegree_bollobasReductionPoly_le (pSeq e)).trans (max_le_max_right 2 h2)
  · obtain ⟨n, hn, _, hlt⟩ := exists_turan_knot_eval_lt_zero_bollobasReductionPoly hnot
    exact ⟨n, hn, hlt⟩
  · refine hcomp.not.of_eq fun e ↦ ?_
    have hspec : (∃ w : Fin m → ℕ,
        MvPolynomial.eval (Sum.elim ![(e : ℤ)] fun j ↦ (w j : ℤ)) P = 0) ↔
        (∃ w : Fin m → ℕ, MvPolynomial.eval (fun j ↦ (w j : ℤ)) (specializeFirstNat P e) = 0) :=
      exists_congr fun w ↦ by rw [eval_specializeFirstNat]
    exact (hspec.trans ((exists_eval_nat_eq_zero_iff_not_forall_pos_nat_nonneg _).trans
      (not_congr ((forall_pos_nat_nonneg_iff_padVars hm _).trans
        ((forall_pos_nat_nonneg_iff_unitReciprocalSet _).trans
          (forall_unitReciprocalSet_nonneg_iff_bollobasRegion (pSeq e))))))).symm

/-! ### 5. Undecidability of Subset Density and Additive Energy Polynomial Inequalities -/

/-- Fixed-arity undecidability of polynomial non-negativity on `energyRegion^k`: there exists
`k₀ ≥ 2` such that for every `k ≥ k₀`, deciding non-negativity of
`q ∈ MvPolynomial (Fin k ⊕ Fin k) ℤ` on `energyRegion^k` is not a computable predicate. -/
theorem exists_arity_not_computablePred_forall_energyRegion_nonneg :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k ≥ k₀,
      ¬ ComputablePred fun q : MvPolynomial (Fin k ⊕ Fin k) ℤ ↦
        ∀ x y : Fin k → ℝ, (∀ i, (x i, y i) ∈ energyRegion) →
          0 ≤ MvPolynomial.eval (Sum.elim x y) (q.map (Int.castRingHom ℝ)) := by
  obtain ⟨k₀, hk₀, hundec⟩ := exists_arity_not_computablePred_forall_unitReciprocalSet_nonneg
  refine ⟨k₀, by omega, fun k hk hcomp ↦ hundec k hk ?_⟩
  exact ComputablePred.computable_of_manyOneReducible
    ⟨energyReductionPoly, computable_energyReductionPoly,
      forall_unitReciprocalSet_nonneg_iff_energyRegion⟩ hcomp

/-- Undecidability of polynomial non-negativity on `energyRegion^k` over arities `k ≥ 2`. -/
theorem not_computablePred_forall_energyRegion_nonneg :
    ¬ ComputablePred
      fun s : (Σ k : {k : ℕ // 2 ≤ k}, MvPolynomial (Fin k.1 ⊕ Fin k.1) ℤ) ↦
        ∀ x y : Fin s.1.1 → ℝ, (∀ i, (x i, y i) ∈ energyRegion) →
          0 ≤ MvPolynomial.eval (Sum.elim x y) (s.2.map (Int.castRingHom ℝ)) := by
  intro hcomp
  obtain ⟨k₀, hk₀, hundec⟩ := exists_arity_not_computablePred_forall_energyRegion_nonneg
  exact hundec k₀ le_rfl (ComputablePred.computable_of_manyOneReducible
    ⟨fun q ↦ ⟨⟨k₀, hk₀⟩, q⟩, computable_sigmaFinSumGe_mk hk₀, fun _ ↦ Iff.rfl⟩ hcomp)

/-- Fixed-arity undecidability of subset-density and normalized additive-energy polynomial
inequalities across finite abelian groups in `Type u`. -/
theorem exists_arity_not_computablePred_forall_subsetDensity_normAddEnergy_nonneg.{u} :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k ≥ k₀,
      ¬ ComputablePred fun q : MvPolynomial (Fin k ⊕ Fin k) ℤ ↦
        ∀ (G : Fin k → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
          (A : ∀ i, Finset (G i)),
          0 ≤ MvPolynomial.eval
            (Sum.elim (fun i ↦ (A i).subsetDensity) (fun i ↦ (A i).normAddEnergy))
            (q.map (Int.castRingHom ℝ)) := by
  obtain ⟨k₀, hk₀, hundec⟩ := exists_arity_not_computablePred_forall_unitReciprocalSet_nonneg
  refine ⟨k₀, by omega, fun k hk hcomp ↦ hundec k hk ?_⟩
  exact ComputablePred.computable_of_manyOneReducible
    ⟨energyReductionPoly, computable_energyReductionPoly,
      forall_unitReciprocalSet_nonneg_iff_subsetDensity_normAddEnergy.{u}⟩ hcomp

/-- Undecidability of multivariate integer polynomial inequalities in subset densities
`Finset.subsetDensity` and normalized additive energies `Finset.normAddEnergy` over all finite
abelian groups in `Type u` for `k ≥ 2`. -/
theorem not_computablePred_forall_subsetDensity_normAddEnergy_nonneg.{u} :
    ¬ ComputablePred
      fun s : (Σ k : {k : ℕ // 2 ≤ k}, MvPolynomial (Fin k.1 ⊕ Fin k.1) ℤ) ↦
        ∀ (G : Fin s.1.1 → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
          (A : ∀ i, Finset (G i)),
          0 ≤ MvPolynomial.eval
            (Sum.elim (fun i ↦ (A i).subsetDensity) (fun i ↦ (A i).normAddEnergy))
            (s.2.map (Int.castRingHom ℝ)) := by
  intro hcomp
  obtain ⟨k₀, hk₀, hundec⟩ :=
    exists_arity_not_computablePred_forall_subsetDensity_normAddEnergy_nonneg.{u}
  exact hundec k₀ le_rfl (ComputablePred.computable_of_manyOneReducible
    ⟨fun q ↦ ⟨⟨k₀, hk₀⟩, q⟩, computable_sigmaFinSumGe_mk hk₀, fun _ ↦ Iff.rfl⟩ hcomp)

/-! #### Companion Unnormalized Additive-Energy Formulation (`Finset.addEnergy`) -/

/-- Penalized integer polynomial `p(x) + (1 + ∑_m |p_m|) ∑_{i=1}^k (y_i - 1) ^ 2` reducing
`unitReciprocalSet^k` non-negativity to non-negativity on `(A_i.subsetDensity, A_i.addEnergy A_i)`
over finite abelian groups. -/
noncomputable def unnormalizedEnergyReductionPoly {k : ℕ} (p : MvPolynomial (Fin k) ℤ) :
    MvPolynomial (Fin k ⊕ Fin k) ℤ :=
  p.rename Sum.inl +
    MvPolynomial.C (1 + p.coeff.sum fun _ c ↦ (c.natAbs : ℤ)) *
      ∑ i : Fin k, (MvPolynomial.X (Sum.inr i) - 1) ^ 2

/-- Definitional unfolding of `unnormalizedEnergyReductionPoly`. -/
theorem unnormalizedEnergyReductionPoly_def {k : ℕ} (p : MvPolynomial (Fin k) ℤ) :
    unnormalizedEnergyReductionPoly p =
      p.rename Sum.inl +
        MvPolynomial.C (1 + p.coeff.sum fun _ c ↦ (c.natAbs : ℤ)) *
          ∑ i : Fin k, (MvPolynomial.X (Sum.inr i) - 1) ^ 2 :=
  rfl

/-- Evaluation of `(unnormalizedEnergyReductionPoly p).map (Int.castRingHom ℝ)` on `(x, y)`. -/
@[grind =]
theorem eval_map_unnormalizedEnergyReductionPoly {k : ℕ} (p : MvPolynomial (Fin k) ℤ)
    (x y : Fin k → ℝ) :
    MvPolynomial.eval (Sum.elim x y)
        ((unnormalizedEnergyReductionPoly p).map (Int.castRingHom ℝ)) =
      MvPolynomial.eval x (p.map (Int.castRingHom ℝ)) +
        (1 + p.coeff.sum fun _ c ↦ (c.natAbs : ℝ)) * ∑ i : Fin k, (y i - 1) ^ 2 := by
  rw [unnormalizedEnergyReductionPoly_def]
  simp [MvPolynomial.eval_map, MvPolynomial.eval₂_rename, Finsupp.sum]

/-- `unnormalizedEnergyReductionPoly` is computable at every fixed arity `k`. -/
theorem computable_unnormalizedEnergyReductionPoly {k : ℕ} :
    Computable (unnormalizedEnergyReductionPoly (k := k)) := by
  have hl1 : Computable fun p : MvPolynomial (Fin k) ℤ ↦ p.coeff.sum fun _ c ↦ (c.natAbs : ℤ) :=
    Finsupp.computable_sum (fun p : MvPolynomial (Fin k) ℤ ↦ p.coeff)
      (fun _ _ c ↦ (c.natAbs : ℤ)) primrec_coeff_fin_int.to_comp
      (Computability.primrec_int_ofNat.to_comp.comp
        (Computability.primrec_int_natAbs.to_comp.comp (Computable.snd.comp Computable.snd)))
  have hpen : Computable fun p : MvPolynomial (Fin k) ℤ ↦
      (MvPolynomial.C (1 + p.coeff.sum fun _ c ↦ (c.natAbs : ℤ)) :
        MvPolynomial (Fin k ⊕ Fin k) ℤ) :=
    primrec_C.to_comp.comp ((Computable.const (1 : ℤ)).add hl1)
  exact ((computable_rename Primrec.sumInl.to_comp).add
    (hpen.mul (Computable.const (∑ i : Fin k, (MvPolynomial.X (Sum.inr i) - 1) ^ 2)))).of_eq
    fun p ↦ (unnormalizedEnergyReductionPoly_def p).symm

private abbrev transportAddCommGroupEquivAux {A B : Type*} [AddCommGroup A]
    [Zero B] [Add B] [Neg B] [Sub B] [SMul ℕ B] [SMul ℤ B] (e : A ≃ B)
    (h0 : e.symm 0 = 0) (hadd : ∀ x y : B, e.symm (x + y) = e.symm x + e.symm y)
    (hneg : ∀ x : B, e.symm (-x) = -e.symm x)
    (hsub : ∀ x y : B, e.symm (x - y) = e.symm x - e.symm y)
    (hnsmul : ∀ (x : B) (n : ℕ), e.symm (n • x) = n • e.symm x)
    (hzsmul : ∀ (x : B) (n : ℤ), e.symm (n • x) = n • e.symm x) : AddCommGroup B :=
  e.symm.injective.addCommGroup e.symm h0 hadd hneg hsub hnsmul hzsmul

private abbrev transportAddCommGroupEquiv {A : Type*} {B : Type*} [AddCommGroup A] (e : A ≃ B) :
    AddCommGroup B :=
  @transportAddCommGroupEquivAux A B _ ⟨e 0⟩ ⟨fun x y ↦ e (e.symm x + e.symm y)⟩
    ⟨fun x ↦ e (-e.symm x)⟩ ⟨fun x y ↦ e (e.symm x - e.symm y)⟩
    ⟨fun n x ↦ e (n • e.symm x)⟩ ⟨fun n x ↦ e (n • e.symm x)⟩ e
    (e.symm_apply_apply 0) (fun _ _ ↦ e.symm_apply_apply _) (fun _ ↦ e.symm_apply_apply _)
    (fun _ _ ↦ e.symm_apply_apply _) (fun _ _ ↦ e.symm_apply_apply _)
    (fun _ _ ↦ e.symm_apply_apply _)

private def transportAddEquivOfEquiv {A : Type*} {B : Type*} [AddCommGroup A] (e : A ≃ B) :
    @AddEquiv A B _ (transportAddCommGroupEquiv e).toAdd :=
  @AddEquiv.mk A B _ (transportAddCommGroupEquiv e).toAdd e fun _ _ ↦ congrArg e (by simp)

private lemma cast_addEnergy_eq_normAddEnergy_mul {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) :
    ((A.addEnergy A : ℕ) : ℝ) = A.normAddEnergy * (Fintype.card G : ℝ) ^ 3 := by
  have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.normAddEnergy_eq_addEnergy_div, div_mul_cancel₀ _ (pow_ne_zero 3 hpos.ne')]

/-- Universe invariance of finite-abelian-group unnormalized density-energy polynomial validity
across `Type u`. -/
theorem forall_subsetDensity_addEnergy_nonneg_iff_univ.{u} {k : ℕ}
    (q : MvPolynomial (Fin k ⊕ Fin k) ℤ) :
    (∀ (G : Fin k → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
      [∀ i, DecidableEq (G i)] (A : ∀ i, Finset (G i)),
      0 ≤ MvPolynomial.eval
        (Sum.elim (fun i ↦ (A i).subsetDensity) (fun i ↦ ((A i).addEnergy (A i) : ℝ)))
        (q.map (Int.castRingHom ℝ))) ↔
    (∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
      [∀ i, DecidableEq (G i)] (A : ∀ i, Finset (G i)),
      0 ≤ MvPolynomial.eval
        (Sum.elim (fun i ↦ (A i).subsetDensity) (fun i ↦ ((A i).addEnergy (A i) : ℝ)))
        (q.map (Int.castRingHom ℝ))) := by
  refine ⟨fun hu G _ _ _ A ↦ ?_, fun h0 G _ _ _ A ↦ ?_⟩
  · let G' : Fin k → Type u := fun i ↦ ULift.{u} (G i)
    let e : ∀ i, G i ≃ G' i := fun _ ↦ Equiv.ulift.symm
    let instACG : ∀ i, AddCommGroup (G' i) := fun i ↦ transportAddCommGroupEquiv (e i)
    let instFin : ∀ i, Fintype (G' i) := fun i ↦ Fintype.ofEquiv (G i) (e i)
    let instDec : ∀ i, DecidableEq (G' i) := fun i ↦ Classical.decEq (G' i)
    let ae : ∀ i, @AddEquiv (G i) (G' i) _ (instACG i).toAdd := fun i ↦
      transportAddEquivOfEquiv (e i)
    let A' : ∀ i, Finset (G' i) := fun i ↦ (A i).map (ae i).toEmbedding
    have hval := @hu G' instACG instFin instDec A'
    have hdens : (fun i ↦ @Finset.subsetDensity (G' i) (instFin i) (A' i)) =
        fun i ↦ (A i).subsetDensity := funext fun i ↦
      @Finset.subsetDensity_map_addEquiv (G i) (G' i) _ (instACG i).toAdd _ (instFin i) (ae i) (A i)
    have henergy : (fun i ↦ ((@Finset.addEnergy (G' i) (instDec i) (instACG i).toAdd
          (A' i) (A' i) : ℕ) : ℝ)) = fun i ↦ ((A i).addEnergy (A i) : ℝ) := funext fun i ↦ by
      rw [@cast_addEnergy_eq_normAddEnergy_mul (G' i) (instACG i) (instFin i) (instDec i) (A' i),
        cast_addEnergy_eq_normAddEnergy_mul (A i),
        @Finset.normAddEnergy_map_addEquiv (G i) (G' i) _ (instACG i).toAdd _ (instFin i)
          (ae i) (A i),
        @Fintype.card_congr (G i) (G' i) _ (instFin i) (e i)]
    rwa [hdens, henergy] at hval
  · let G₀ : Fin k → Type := fun i ↦ Fin (Fintype.card (G i))
    let e : ∀ i, G i ≃ G₀ i := fun i ↦ Fintype.equivFin (G i)
    let instACG : ∀ i, AddCommGroup (G₀ i) := fun i ↦ transportAddCommGroupEquiv (e i)
    let instFin : ∀ i, Fintype (G₀ i) := fun i ↦ Fintype.ofEquiv (G i) (e i)
    let instDec : ∀ i, DecidableEq (G₀ i) := fun i ↦ Classical.decEq (G₀ i)
    let ae : ∀ i, @AddEquiv (G i) (G₀ i) _ (instACG i).toAdd := fun i ↦
      transportAddEquivOfEquiv (e i)
    let A₀ : ∀ i, Finset (G₀ i) := fun i ↦ (A i).map (ae i).toEmbedding
    have hval := @h0 G₀ instACG instFin instDec A₀
    have hdens : (fun i ↦ @Finset.subsetDensity (G₀ i) (instFin i) (A₀ i)) =
        fun i ↦ (A i).subsetDensity := funext fun i ↦
      @Finset.subsetDensity_map_addEquiv (G i) (G₀ i) _ (instACG i).toAdd _ (instFin i) (ae i) (A i)
    have henergy : (fun i ↦ ((@Finset.addEnergy (G₀ i) (instDec i) (instACG i).toAdd
          (A₀ i) (A₀ i) : ℕ) : ℝ)) = fun i ↦ ((A i).addEnergy (A i) : ℝ) := funext fun i ↦ by
      rw [@cast_addEnergy_eq_normAddEnergy_mul (G₀ i) (instACG i) (instFin i) (instDec i) (A₀ i),
        cast_addEnergy_eq_normAddEnergy_mul (A i),
        @Finset.normAddEnergy_map_addEquiv (G i) (G₀ i) _ (instACG i).toAdd _ (instFin i)
          (ae i) (A i),
        @Fintype.card_congr (G i) (G₀ i) _ (instFin i) (e i)]
    rwa [hdens, henergy] at hval

private lemma abs_eval_map_le_sum_natAbs {k : ℕ} (p : MvPolynomial (Fin k) ℤ) {x : Fin k → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    |MvPolynomial.eval x (p.map (Int.castRingHom ℝ))| ≤ p.coeff.sum fun _ c ↦ (c.natAbs : ℝ) := by
  have habs_int : ∀ c : ℤ, |(c : ℝ)| = (c.natAbs : ℝ) := fun c ↦ by
    rcases Int.natAbs_eq c with h | h <;> rw [h] <;> simp
  rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq, Finsupp.sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [eq_intCast, abs_mul, habs_int,
    abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i).1 _)]
  have hprod : ∀ s : Finset (Fin k), ∏ i ∈ s, x i ^ m i ≤ 1 := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      rw [Finset.prod_insert his]
      exact (mul_le_mul (pow_le_one₀ (hx i).1 (hx i).2) ih
        (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hx j).1 _) zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul_of_nonneg_left (hprod m.support) (Nat.cast_nonneg _)).trans_eq (mul_one _)

/-- Equivalence between `p ≥ 0` on `unitReciprocalSet^k` and `unnormalizedEnergyReductionPoly p ≥ 0`
on `(A_i.subsetDensity, A_i.addEnergy A_i)` over all finite abelian groups in `Type u`. -/
theorem forall_unitReciprocalSet_nonneg_iff_subsetDensity_addEnergy.{u} {k : ℕ}
    (p : MvPolynomial (Fin k) ℤ) :
    (∀ x : Fin k → ℝ, (∀ i, x i ∈ unitReciprocalSet) →
      0 ≤ MvPolynomial.eval x (p.map (Int.castRingHom ℝ))) ↔
    (∀ (G : Fin k → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
      [∀ i, DecidableEq (G i)] (A : ∀ i, Finset (G i)),
      0 ≤ MvPolynomial.eval
        (Sum.elim (fun i ↦ (A i).subsetDensity) (fun i ↦ ((A i).addEnergy (A i) : ℝ)))
        ((unnormalizedEnergyReductionPoly p).map (Int.castRingHom ℝ))) := by
  rw [forall_subsetDensity_addEnergy_nonneg_iff_univ.{u} (unnormalizedEnergyReductionPoly p)]
  refine ⟨fun hp G _ _ _ A ↦ ?_, fun hq x hx ↦ ?_⟩
  · rw [eval_map_unnormalizedEnergyReductionPoly]
    by_cases hall : ∀ i : Fin k, (A i).addEnergy (A i) = 1
    · have hmem : ∀ i : Fin k, (A i).subsetDensity ∈ unitReciprocalSet := fun i ↦ by
        have hle1 : (A i).card ≤ 1 := by
          have hsq : (A i).card ^ 2 ≤ 1 := Finset.le_addEnergy_self.trans_eq (hall i)
          nlinarith
        have hne0 : (A i).card ≠ 0 := fun h0 ↦ by
          have hemp : A i = ∅ := Finset.card_eq_zero.mp h0
          have he0 : ((A i).addEnergy (A i) : ℝ) = 0 := by
            rw [hemp, cast_addEnergy_eq_normAddEnergy_mul, Finset.normAddEnergy_empty, zero_mul]
          rw [hall i, Nat.cast_one] at he0
          exact one_ne_zero he0
        have hc1 : (A i).card = 1 := by omega
        rw [Finset.subsetDensity_def, hc1, Nat.cast_one]
        exact one_div_natCast_mem_unitReciprocalSet Fintype.card_pos
      have hsum0 : ∑ i : Fin k, (((A i).addEnergy (A i) : ℝ) - 1) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hall i, Nat.cast_one, sub_self, zero_pow two_ne_zero]
      rw [hsum0, mul_zero, add_zero]
      exact hp _ hmem
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hsq1 : (1 : ℝ) ≤ (((A i₀).addEnergy (A i₀) : ℝ) - 1) ^ 2 := by
        set m : ℕ := (A i₀).addEnergy (A i₀)
        rcases eq_or_ne m 0 with hm0 | hm0
        · rw [hm0]; norm_num
        · have hm2 : 2 ≤ m := by omega
          have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
          nlinarith
      have hsum1 : (1 : ℝ) ≤ ∑ i : Fin k, (((A i).addEnergy (A i) : ℝ) - 1) ^ 2 :=
        hsq1.trans (Finset.single_le_sum
          (f := fun i : Fin k ↦ (((A i).addEnergy (A i) : ℝ) - 1) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
      have habs := abs_eval_map_le_sum_natAbs p fun i ↦
        ⟨(A i).subsetDensity_nonneg, (A i).subsetDensity_le_one⟩
      have hl1_nonneg : 0 ≤ p.coeff.sum fun _ c ↦ (c.natAbs : ℝ) :=
        (abs_nonneg _).trans habs
      have hev_ge := neg_le_of_abs_le habs
      nlinarith
  · choose n hn hxeq using hx
    let G : Fin k → Type := fun i ↦ ZMod (n i)
    let instNZ : ∀ i, NeZero (n i) := fun i ↦ ⟨by have := hn i; omega⟩
    let instFin : ∀ i, Fintype (G i) := fun i ↦ @ZMod.fintype (n i) (instNZ i)
    let instDec : ∀ i, DecidableEq (G i) := fun _ ↦ inferInstance
    let A : ∀ i, Finset (G i) := fun _ ↦ {0}
    have hval := @hq G (fun _ ↦ inferInstance) instFin instDec A
    have hdens : (fun i ↦ @Finset.subsetDensity (G i) (instFin i) (A i)) = x := funext fun i ↦ by
      rw [hxeq i]; exact @Finset.subsetDensity_singleton_zero_zmod (n i) (instNZ i)
    have henergy : (fun i ↦ ((@Finset.addEnergy (G i) (instDec i) _ (A i) (A i) : ℕ) : ℝ)) =
        fun _ ↦ (1 : ℝ) := funext fun i ↦ by
      rw [@cast_addEnergy_eq_normAddEnergy_mul (G i) _ (instFin i) (instDec i) (A i)]
      have hne0 : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn i; omega)
      have hcard : @Fintype.card (G i) (instFin i) = n i := @ZMod.card (n i) (instFin i)
      have hnorm : @Finset.normAddEnergy (G i) _ (instFin i) (A i) = (1 / (n i : ℝ)) ^ 3 :=
        @Finset.normAddEnergy_singleton_zero_zmod (n i) (instNZ i)
      rw [hnorm, hcard, one_div_pow, one_div_mul_cancel (pow_ne_zero 3 hne0)]
    rw [hdens, henergy, eval_map_unnormalizedEnergyReductionPoly] at hval
    simpa using hval

/-- Fixed-arity undecidability of subset-density and unnormalized additive-energy polynomial
inequalities across finite abelian groups in `Type u`. -/
theorem exists_arity_not_computablePred_forall_subsetDensity_addEnergy_nonneg.{u} :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k ≥ k₀,
      ¬ ComputablePred fun q : MvPolynomial (Fin k ⊕ Fin k) ℤ ↦
        ∀ (G : Fin k → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
          [∀ i, DecidableEq (G i)] (A : ∀ i, Finset (G i)),
          0 ≤ MvPolynomial.eval
            (Sum.elim (fun i ↦ (A i).subsetDensity) (fun i ↦ ((A i).addEnergy (A i) : ℝ)))
            (q.map (Int.castRingHom ℝ)) := by
  obtain ⟨k₀, hk₀, hundec⟩ := exists_arity_not_computablePred_forall_unitReciprocalSet_nonneg
  refine ⟨k₀, by omega, fun k hk hcomp ↦ hundec k hk ?_⟩
  exact ComputablePred.computable_of_manyOneReducible
    ⟨unnormalizedEnergyReductionPoly, computable_unnormalizedEnergyReductionPoly,
      forall_unitReciprocalSet_nonneg_iff_subsetDensity_addEnergy.{u}⟩ hcomp

/-- Undecidability of multivariate integer polynomial inequalities in subset densities
`Finset.subsetDensity` and unnormalized additive energies `Finset.addEnergy` over all finite abelian
groups in `Type u` for `k ≥ 2`. -/
theorem not_computablePred_forall_subsetDensity_addEnergy_nonneg.{u} :
    ¬ ComputablePred
      fun s : (Σ k : {k : ℕ // 2 ≤ k}, MvPolynomial (Fin k.1 ⊕ Fin k.1) ℤ) ↦
        ∀ (G : Fin s.1.1 → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
          [∀ i, DecidableEq (G i)] (A : ∀ i, Finset (G i)),
          0 ≤ MvPolynomial.eval
            (Sum.elim (fun i ↦ (A i).subsetDensity) (fun i ↦ ((A i).addEnergy (A i) : ℝ)))
            (s.2.map (Int.castRingHom ℝ)) := by
  intro hcomp
  obtain ⟨k₀, hk₀, hundec⟩ :=
    exists_arity_not_computablePred_forall_subsetDensity_addEnergy_nonneg.{u}
  exact hundec k₀ le_rfl (ComputablePred.computable_of_manyOneReducible
    ⟨fun q ↦ ⟨⟨k₀, hk₀⟩, q⟩, computable_sigmaFinSumGe_mk hk₀, fun _ ↦ Iff.rfl⟩ hcomp)

end Papers.arxiv_2505_07378

end
