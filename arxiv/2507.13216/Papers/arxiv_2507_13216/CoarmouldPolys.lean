module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fauvet, Frédéric Menous, David
   Sauzin, "Explicit linearization of multi-dimensional germs and vector fields through Ecalle's
   tree expansions", arXiv:2507.13216, https://arxiv.org/abs/2507.13216v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13216.DeltaOperators
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import all Papers.arxiv_2507_13216.Defs
import all Papers.arxiv_2507_13216.TreeDefs

/-!
# Polynomial Representation `lemDFbetaiF` and Majorant Monotonicity

This module proves that Ecalle's coarmould $D_F(a)$ admits a polynomial expansion
$D_F(a) = \sum_i \beta_{i, F}(a) z^{\|F\|} \delta_i$ (`lemDFbetaiF`, `eqDFbeiF`), where each
$\beta_{i, F}$ is a multivariate polynomial with non-negative rational coefficients in the
Taylor coefficients $(a_{j, n})$, and deduces coefficientwise majorant monotonicity and
non-negativity for nonnegative nonlinearities.

## Main declarations

- `betaPoly`, `treeBetaPoly`: the multivariate polynomials $\beta_{i, F}$ and $\beta_{T, j}$.
- `betaPoly_coeff_nonneg`: non-negativity of every rational coefficient of `betaPoly F i`.
- `coarmould_eq_sum_betaPoly`: the expansion
  `D_F(a) = ∑ i, eval₂ _ _ (betaPoly F i) • zShiftDeltaOp F.weight i`.
- `coarmould_coeff_norm_le_of_majorant`: majorant monotonicity of `coarmould a F (X j)`.
- `coarmould_monomial_nonneg`, `exists_pos_coeff_of_coarmould_ne_zero`: non-negativity and strict
  positivity for nonnegative/majorant nonlinear parts, used in `th:cutvanish`.

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2025_07_17.tex`.

- §3.3: `betaPoly`, `treeBetaPoly`,
  `betaPoly_coeff_nonneg`, `coarmould_eq_sum_betaPoly`.
- §4.1 (`L3401`): `coarmould_coeff_norm_le_of_majorant`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_13216

public section

open scoped MvPowerSeries.WithPiTopology

mutual
  /-- Non-negative rational coefficient polynomial `β_{i, F}(a)` in `lemDFbetaiF`. -/
  noncomputable def betaPoly {ν : ℕ} (F : NForest ν) :
      (Fin F.sortedTrees.length → Fin ν) → MvPolynomial (Fin ν × NIndex ν) ℚ :=
    fun i ↦
      by classical
      exact if ∀ (r : Fin F.sortedTrees.length) (k : Fin ν),
          0 ≤ (F.sortedTrees[r].weight + basisVec ν (i r)) k then
        ((F.multFactor : ℚ)⁻¹) •
          ∏ r : Fin F.sortedTrees.length, treeBetaPoly F.sortedTrees[r] (i r)
      else 0
  termination_by 2 * F.size + 1
  decreasing_by
    have hle : F.sortedTrees[r].size ≤ F.size :=
      NForest.size_mem_le (F.mem_sortedTrees_iff.mp (List.getElem_mem r.isLt))
    omega

  /-- Tree-level coefficient polynomial `β_{T, j}(a)` for `D_T(a)(z_j)`. -/
  noncomputable def treeBetaPoly {ν : ℕ} (T : NTree ν) (j : Fin ν) :
      MvPolynomial (Fin ν × NIndex ν) ℚ :=
    by classical
    exact if T.rootLabel.isShiftNonneg j then
      MvPolynomial.X (j, T.rootLabel) *
        ∑ i' : Fin T.children.sortedTrees.length → Fin ν,
          if ∀ k : Fin ν, 0 ≤ T.children.weight k + (pderivCount i' k : ℤ) then
            (gammaCoeff i' (T.rootLabel.shiftNat j) : ℚ) • betaPoly T.children i'
          else 0
    else 0
  termination_by 2 * T.size
  decreasing_by
    have hlt := NForest.size_children_lt T
    omega
end

private lemma mvPoly_coeff_nonneg_smul {σ : Type*} {c : ℚ} (hc : 0 ≤ c)
    {p : MvPolynomial σ ℚ} (hp : ∀ m, 0 ≤ p.coeff m) (m : σ →₀ ℕ) :
    0 ≤ (c • p).coeff m := by
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  exact mul_nonneg hc (hp m)

private lemma mvPoly_coeff_nonneg_mul {σ : Type*} {p q : MvPolynomial σ ℚ}
    (hp : ∀ m, 0 ≤ p.coeff m) (hq : ∀ m, 0 ≤ q.coeff m)
    (m : σ →₀ ℕ) : 0 ≤ (p * q).coeff m := by
  classical
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hq x.2)

private lemma mvPoly_coeff_nonneg_prod {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℚ) (hf : ∀ x ∈ s, ∀ m, 0 ≤ (f x).coeff m) :
    ∀ m, 0 ≤ (∏ x ∈ s, f x).coeff m := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro m
    simp only [Finset.prod_empty, MvPolynomial.coeff_one]
    split_ifs <;> norm_num
  | @insert a s has ih =>
    intro m
    rw [Finset.prod_insert has]
    exact mvPoly_coeff_nonneg_mul (hf a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)) m

private lemma betaPoly_and_tree_coeff_nonneg {ν : ℕ} :
    ∀ k : ℕ,
      (∀ F : NForest ν, F.size ≤ k →
        ∀ i m, 0 ≤ (betaPoly F i).coeff m) ∧
      (∀ T : NTree ν, T.size ≤ k →
        ∀ j m, 0 ≤ (treeBetaPoly T j).coeff m) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have htree : ∀ T : NTree ν, T.size ≤ k →
        ∀ j m, 0 ≤ (treeBetaPoly T j).coeff m := by
      intro T hT j m
      rw [treeBetaPoly]
      split_ifs with hnn
      · refine mvPoly_coeff_nonneg_mul (fun d ↦ ?_) (fun d ↦ ?_) m
        · classical
          rw [MvPolynomial.coeff_X]
          split_ifs <;> norm_num
        · rw [MvPolynomial.coeff_sum]
          refine Finset.sum_nonneg fun i' _ ↦ ?_
          split_ifs
          · exact mvPoly_coeff_nonneg_smul (Nat.cast_nonneg _)
              ((ih T.children.size (lt_of_lt_of_le (NForest.size_children_lt T) hT)).1
                T.children le_rfl i') d
          · simp
      · simp
    refine ⟨?_, htree⟩
    intro F hF i m
    rw [betaPoly]
    split_ifs
    · refine mvPoly_coeff_nonneg_smul (inv_nonneg.mpr (Nat.cast_nonneg _))
        (mvPoly_coeff_nonneg_prod Finset.univ _ fun r _ d ↦ ?_) m
      exact htree F.sortedTrees[r]
        ((NForest.size_mem_le (F.mem_sortedTrees_iff.mp (List.getElem_mem r.isLt))).trans hF)
        (i r) d
    · simp

/-- Every polynomial `betaPoly F i` has non-negative rational coefficients (`lemDFbetaiF`). -/
theorem betaPoly_coeff_nonneg {ν : ℕ} (F : NForest ν) (i : Fin F.sortedTrees.length → Fin ν)
    (m : (Fin ν × NIndex ν) →₀ ℕ) : 0 ≤ (betaPoly F i).coeff m :=
  (betaPoly_and_tree_coeff_nonneg F.size).1 F le_rfl i m

private lemma coarmould_and_tree_eq_sum_betaPoly {ν : ℕ} (a : NonlinPart ν) :
    ∀ k : ℕ,
      (∀ F : NForest ν, F.size ≤ k →
        NForest.coarmould a F =
          ∑ i : Fin F.sortedTrees.length → Fin ν,
            MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2) (betaPoly F i) •
              zShiftDeltaOp F.weight i) ∧
      (∀ T : NTree ν, T.size ≤ k → ∀ j : Fin ν,
        NForest.coarmouldTree a T (MvPowerSeries.X j) =
          if _ : ∀ r : Fin ν, 0 ≤ (T.weight + basisVec ν j) r then
            MvPowerSeries.monomial
              (Finsupp.equivFunOnFinite.symm fun r ↦ ((T.weight + basisVec ν j) r).toNat)
              (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2)
                (treeBetaPoly T j))
          else 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have htree : ∀ T : NTree ν, T.size ≤ k → ∀ j : Fin ν,
        NForest.coarmouldTree a T (MvPowerSeries.X j) =
          if _ : ∀ r : Fin ν, 0 ≤ (T.weight + basisVec ν j) r then
            MvPowerSeries.monomial
              (Finsupp.equivFunOnFinite.symm fun r ↦ ((T.weight + basisVec ν j) r).toNat)
              (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2)
                (treeBetaPoly T j))
          else 0 := by
      intro T hT j
      rw [NForest.coarmouldTree_eq, LinearMap.sum_apply]
      have hsing : ∀ r : Fin ν,
          ((Algebra.lsmul ℂ ℂ (FormalSeries ν) (NForest.coarmould a T.children
            (a.aCoeff r T.rootLabel • MvPowerSeries.monomial (T.rootLabel.shiftNat r) 1))) ∘ₗ
            (MvPowerSeries.pderiv r).toLinearMap) (MvPowerSeries.X j) =
            if r = j then
              a.aCoeff j T.rootLabel • NForest.coarmould a T.children
                (MvPowerSeries.monomial (T.rootLabel.shiftNat j) 1)
            else 0 := by
        intro r
        classical
        simp only [LinearMap.comp_apply, Algebra.lsmul_apply, smul_eq_mul, Derivation.coeFn_coe,
          MvPowerSeries.pderiv_X, Pi.single_apply]
        by_cases hrj : r = j
        · subst hrj
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl),
            ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, map_smul]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hrj h.symm),
            ite_eq_right_of_eq_false _ _ (eq_false hrj), mul_zero]
      simp only [hsing, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [treeBetaPoly]
      by_cases hnn : T.rootLabel.isShiftNonneg j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hnn)]
        have hC := (ih T.children.size (lt_of_lt_of_le (NForest.size_children_lt T) hT)).1
          T.children le_rfl
        rw [hC, LinearMap.sum_apply, Finset.smul_sum]
        have hwT : T.weight = (T.rootLabel : Fin ν → ℤ) + T.children.weight := by
          conv_lhs => rw [← T.attach_rootLabel_children]
          rw [NForest.weight_attach]
        have hterm : ∀ i' : Fin T.children.sortedTrees.length → Fin ν,
            a.aCoeff j T.rootLabel •
                (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2)
                    (betaPoly T.children i') •
                  zShiftDeltaOp T.children.weight i')
                  (MvPowerSeries.monomial (T.rootLabel.shiftNat j) 1) =
              if _ : ∀ r : Fin ν, 0 ≤ T.children.weight r + (pderivCount i' r : ℤ) then
                if _ : ∀ r : Fin ν, 0 ≤ (T.weight + basisVec ν j) r then
                  MvPowerSeries.monomial
                    (Finsupp.equivFunOnFinite.symm fun r ↦ ((T.weight + basisVec ν j) r).toNat)
                    (a.aCoeff j T.rootLabel *
                      (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2)
                          (betaPoly T.children i') *
                        (gammaCoeff i' (T.rootLabel.shiftNat j) : ℂ)))
                else 0
              else 0 := by
          intro i'
          by_cases h' : ∀ r : Fin ν, 0 ≤ T.children.weight r + (pderivCount i' r : ℤ)
          · rw [dite_eq_left h', LinearMap.smul_apply, zShiftDeltaOp_monomial h', smul_smul,
              smul_smul]
            by_cases hwpos : ∀ r : Fin ν, 0 ≤ (T.weight + basisVec ν j) r
            · rw [dite_eq_left hwpos, ← LinearMap.map_smul, smul_eq_mul, mul_one]
              have hsh : isShiftExponentNonneg (T.rootLabel.shiftNat j) T.children.weight := by
                intro r
                have hr := hwpos r
                rw [hwT] at hr
                rw [NIndex.shiftNat_apply_of_nonneg hnn r]
                simp only [Pi.add_apply] at hr ⊢
                omega
              have hexp :
                  shiftExponent (T.rootLabel.shiftNat j) T.children.weight =
                    Finsupp.equivFunOnFinite.symm fun r ↦ ((T.weight + basisVec ν j) r).toNat := by
                ext r
                apply Nat.cast_injective (R := ℤ)
                rw [shiftExponent_apply_of_nonneg hsh r, NIndex.shiftNat_apply_of_nonneg hnn r,
                  Finsupp.coe_equivFunOnFinite_symm, Int.toNat_of_nonneg (hwpos r), hwT]
                simp only [Pi.add_apply]
                ring
              rw [hexp]
              exact congrArg (MvPowerSeries.monomial _) (by ring)
            · rw [dite_eq_right hwpos]
              have hex : ∃ r : Fin ν, (T.rootLabel.shiftNat j) r < pderivCount i' r := by
                push Not at hwpos
                rcases hwpos with ⟨r, hr⟩
                refine ⟨r, ?_⟩
                have hr' := h' r
                have hsh := NIndex.shiftNat_apply_of_nonneg hnn r
                rw [hwT] at hr
                simp only [Pi.add_apply] at hr
                omega
              rcases hex with ⟨r₀, hr₀⟩
              have hg0 : gammaCoeff i' (T.rootLabel.shiftNat j) = 0 :=
                gammaCoeff_eq_zero_of_lt hr₀
              simp [hg0]
          · rw [dite_eq_right h', LinearMap.smul_apply, zShiftDeltaOp_eq_zero_of_not_nonneg h',
              LinearMap.zero_apply, smul_zero, smul_zero]
        simp_rw [hterm]
        by_cases hwpos : ∀ r : Fin ν, 0 ≤ (T.weight + basisVec ν j) r
        · rw [dite_eq_left hwpos]
          simp_rw [dite_eq_left hwpos]
          have hmv :
              MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2)
                (MvPolynomial.X (j, T.rootLabel) *
                  ∑ i' : Fin T.children.sortedTrees.length → Fin ν,
                    if ∀ k : Fin ν, 0 ≤ T.children.weight k + (pderivCount i' k : ℤ) then
                      (gammaCoeff i' (T.rootLabel.shiftNat j) : ℚ) • betaPoly T.children i'
                    else 0) =
                ∑ i' : Fin T.children.sortedTrees.length → Fin ν,
                  if ∀ k : Fin ν, 0 ≤ T.children.weight k + (pderivCount i' k : ℤ) then
                    a.aCoeff j T.rootLabel *
                      (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2)
                          (betaPoly T.children i') *
                        (gammaCoeff i' (T.rootLabel.shiftNat j) : ℂ))
                  else 0 := by
            simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_sum,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            split_ifs
            · simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
                eq_ratCast, Rat.cast_natCast]
              ring
            · simp [MvPolynomial.eval₂_zero]
          have hmon_ite : ∀ i' : Fin T.children.sortedTrees.length → Fin ν,
              (if _ : ∀ r : Fin ν, 0 ≤ T.children.weight r + (pderivCount i' r : ℤ) then
                MvPowerSeries.monomial
                  (Finsupp.equivFunOnFinite.symm fun r ↦ ((T.weight + basisVec ν j) r).toNat)
                  (a.aCoeff j T.rootLabel *
                    (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2)
                        (betaPoly T.children i') *
                      (gammaCoeff i' (T.rootLabel.shiftNat j) : ℂ)))
              else 0) =
                MvPowerSeries.monomial
                  (Finsupp.equivFunOnFinite.symm fun r ↦ ((T.weight + basisVec ν j) r).toNat)
                  (if ∀ k : Fin ν, 0 ≤ T.children.weight k + (pderivCount i' k : ℤ) then
                    a.aCoeff j T.rootLabel *
                      (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2)
                          (betaPoly T.children i') *
                        (gammaCoeff i' (T.rootLabel.shiftNat j) : ℂ))
                  else 0) := by
            intro i'
            split_ifs <;> simp
          simp_rw [hmon_ite]
          rw [← map_sum, hmv]
        · rw [dite_eq_right hwpos]
          refine Finset.sum_eq_zero fun i' _ ↦ ?_
          split_ifs <;> rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hnn),
          NonlinPart.aCoeff_eq_zero_of_not_nonneg _ _ _ hnn, zero_smul]
        split_ifs <;> simp [MvPolynomial.eval₂_zero]
    refine ⟨?_, htree⟩
    intro F hF
    rw [NForest.coarmould_def, orderedForestOp_eq_sum_iterPderiv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [betaPoly]
    have hwF_eq : ∀ s : Fin ν,
        ∑ r : Fin F.sortedTrees.length, F.sortedTrees[r].weight s = F.weight s := by
      intro s
      rw [← sum_map_weight_sortedTrees F]
      have hlist : ∀ (l : List (NTree ν)),
          ∑ r : Fin l.length, l[r].weight s = (l.map NTree.weight).sum s := by
        intro l
        induction l with
        | nil => simp
        | cons T rest ihr =>
          change ∑ r : Fin (rest.length + 1), (T :: rest)[r].weight s =
            (List.map NTree.weight (T :: rest)).sum s
          rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
          change T.weight s + ∑ r : Fin rest.length, rest[r].weight s =
            T.weight s + (rest.map NTree.weight).sum s
          rw [ihr]
      exact hlist F.sortedTrees
    have hbF_eq : ∀ s : Fin ν,
        ∑ r : Fin F.sortedTrees.length, basisVec ν (i r) s = (pderivCount i s : ℤ) := by
      intro s
      simp only [basisVec_apply, pderivCount_eq, Finset.sum_boole]
      congr 1
      refine congrArg Finset.card ?_
      ext r
      simp [eq_comm]
    have hprod :
        ∏ r : Fin F.sortedTrees.length,
            NForest.coarmouldTree a F.sortedTrees[r] (MvPowerSeries.X (i r)) =
          if _ : ∀ (r : Fin F.sortedTrees.length) (s : Fin ν),
              0 ≤ (F.sortedTrees[r].weight + basisVec ν (i r)) s then
            MvPowerSeries.monomial
              (Finsupp.equivFunOnFinite.symm fun s ↦ (F.weight s + (pderivCount i s : ℤ)).toNat)
              (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2)
                (∏ r : Fin F.sortedTrees.length, treeBetaPoly F.sortedTrees[r] (i r)))
          else 0 := by
      have hfac : ∀ r : Fin F.sortedTrees.length,
          NForest.coarmouldTree a F.sortedTrees[r] (MvPowerSeries.X (i r)) =
            if _ : ∀ s : Fin ν, 0 ≤ (F.sortedTrees[r].weight + basisVec ν (i r)) s then
              MvPowerSeries.monomial
                (Finsupp.equivFunOnFinite.symm fun s ↦
                  ((F.sortedTrees[r].weight + basisVec ν (i r)) s).toNat)
                (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2)
                  (treeBetaPoly F.sortedTrees[r] (i r)))
            else 0 := fun r ↦ htree F.sortedTrees[r]
        ((NForest.size_mem_le (F.mem_sortedTrees_iff.mp (List.getElem_mem r.isLt))).trans hF) (i r)
      simp_rw [hfac]
      by_cases hall : ∀ (r : Fin F.sortedTrees.length) (s : Fin ν),
          0 ≤ (F.sortedTrees[r].weight + basisVec ν (i r)) s
      · rw [dite_eq_left hall]
        have h1 : ∀ r : Fin F.sortedTrees.length,
            (if _ : ∀ s : Fin ν, 0 ≤ (F.sortedTrees[r].weight + basisVec ν (i r)) s then
              MvPowerSeries.monomial
                (Finsupp.equivFunOnFinite.symm fun s ↦
                  ((F.sortedTrees[r].weight + basisVec ν (i r)) s).toNat)
                (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2)
                  (treeBetaPoly F.sortedTrees[r] (i r)))
            else 0) =
              (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2)
                (treeBetaPoly F.sortedTrees[r] (i r))) •
                MvPowerSeries.monomial
                  (Finsupp.equivFunOnFinite.symm fun s ↦
                    ((F.sortedTrees[r].weight + basisVec ν (i r)) s).toNat) 1 := by
          intro r
          rw [dite_eq_left (hall r), ← LinearMap.map_smul, smul_eq_mul, mul_one]
        have hprod_smul : ∀ (S : Finset (Fin F.sortedTrees.length))
            (c : Fin F.sortedTrees.length → ℂ) (f : Fin F.sortedTrees.length → FormalSeries ν),
            (∏ r ∈ S, c r • f r) = (∏ r ∈ S, c r) • ∏ r ∈ S, f r := by
          intro S c f
          classical
          induction S using Finset.induction with
          | empty => simp
          | @insert a S ha ihS =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ihS,
              smul_mul_smul_comm]
        simp_rw [h1]
        rw [hprod_smul, ← MvPolynomial.eval₂_prod]
        have hmon :
            (∏ r : Fin F.sortedTrees.length,
                MvPowerSeries.monomial
                  (Finsupp.equivFunOnFinite.symm fun s ↦
                    ((F.sortedTrees[r].weight + basisVec ν (i r)) s).toNat) (1 : ℂ)) =
              MvPowerSeries.monomial
                (Finsupp.equivFunOnFinite.symm fun s ↦
                  (F.weight s + (pderivCount i s : ℤ)).toNat) 1 := by
          have hfin : ∀ (S : Finset (Fin F.sortedTrees.length))
              (f : Fin F.sortedTrees.length → (Fin ν →₀ ℕ)),
              (∏ r ∈ S, MvPowerSeries.monomial (f r) (1 : ℂ)) =
                MvPowerSeries.monomial (∑ r ∈ S, f r) 1 := by
            intro S f
            induction S using Finset.induction with
            | empty => simp
            | @insert a S ha ihS =>
              rw [Finset.prod_insert ha, ihS, MvPowerSeries.monomial_mul_monomial, mul_one,
                Finset.sum_insert ha]
          rw [hfin]
          refine congrArg (fun d ↦ MvPowerSeries.monomial d (1 : ℂ)) ?_
          ext s
          apply Nat.cast_injective (R := ℤ)
          simp only [Finset.sum_apply', Finsupp.coe_equivFunOnFinite_symm, Nat.cast_sum]
          have hsum_nn : ∀ r : Fin F.sortedTrees.length,
              (((F.sortedTrees[r].weight + basisVec ν (i r)) s).toNat : ℤ) =
                F.sortedTrees[r].weight s + basisVec ν (i r) s := fun r ↦
            Int.toNat_of_nonneg (hall r s)
          simp_rw [hsum_nn, Finset.sum_add_distrib, hwF_eq s, hbF_eq s]
          have hnnF : 0 ≤ F.weight s + (pderivCount i s : ℤ) := by
            rw [← hwF_eq s, ← hbF_eq s, ← Finset.sum_add_distrib]
            exact Finset.sum_nonneg fun r _ ↦ hall r s
          rw [Int.toNat_of_nonneg hnnF]
        rw [hmon, ← LinearMap.map_smul, smul_eq_mul, mul_one]
      · rw [dite_eq_right hall]
        push Not at hall
        rcases hall with ⟨r₀, hr₀⟩
        have hr₀' : ¬ ∀ s : Fin ν, 0 ≤ (F.sortedTrees[r₀].weight + basisVec ν (i r₀)) s :=
          fun h ↦ let ⟨s, hs⟩ := hr₀; absurd (h s) (not_le.mpr hs)
        exact Finset.prod_eq_zero (Finset.mem_univ r₀) (dite_eq_right hr₀')
    rw [hprod]
    by_cases hall : ∀ (r : Fin F.sortedTrees.length) (s : Fin ν),
        0 ≤ (F.sortedTrees[r].weight + basisVec ν (i r)) s
    · rw [dite_eq_left hall, ite_eq_left_of_eq_true _ _ (eq_true hall)]
      have hnnF : ∀ s : Fin ν, 0 ≤ F.weight s + (pderivCount i s : ℤ) := by
        intro s
        rw [← hwF_eq s, ← hbF_eq s, ← Finset.sum_add_distrib]
        exact Finset.sum_nonneg fun r _ ↦ hall r s
      rw [zShiftDeltaOp_eq_of_nonneg hnnF]
      have hmon_smul :
          MvPowerSeries.monomial
              (Finsupp.equivFunOnFinite.symm fun s ↦ (F.weight s + (pderivCount i s : ℤ)).toNat)
              (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2)
                (∏ r : Fin F.sortedTrees.length, treeBetaPoly F.sortedTrees[r] (i r))) =
            (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2)
              (∏ r : Fin F.sortedTrees.length, treeBetaPoly F.sortedTrees[r] (i r))) •
              MvPowerSeries.monomial
                (Finsupp.equivFunOnFinite.symm fun s ↦ (F.weight s + (pderivCount i s : ℤ)).toNat)
                (1 : ℂ) := by
        rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
      have hsc_eq :
          MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2)
              (((F.multFactor : ℚ)⁻¹) •
                ∏ r : Fin F.sortedTrees.length, treeBetaPoly F.sortedTrees[r] (i r)) =
            ((F.multFactor : ℂ)⁻¹) *
              MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2)
                (∏ r : Fin F.sortedTrees.length, treeBetaPoly F.sortedTrees[r] (i r)) := by
        simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
          eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
      ext1 φ
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, Algebra.lsmul_apply, smul_eq_mul]
      rw [hmon_smul, hsc_eq, smul_mul_assoc, smul_smul]
    · rw [dite_eq_right hall, ite_eq_right_of_eq_false _ _ (eq_false hall), map_zero,
        LinearMap.zero_comp, smul_zero, MvPolynomial.eval₂_zero, zero_smul]

/-- Polynomial expansion `D_F(a) = ∑_i β_{i,F}(a) z^{‖F‖} δ_i` (`lemDFbetaiF`, `eqDFbeiF`). -/
theorem coarmould_eq_sum_betaPoly {ν : ℕ} (a : NonlinPart ν) (F : NForest ν) :
    NForest.coarmould a F =
      ∑ i : Fin F.sortedTrees.length → Fin ν,
        MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2) (betaPoly F i) •
          zShiftDeltaOp F.weight i :=
  (coarmould_and_tree_eq_sum_betaPoly a F.size).1 F le_rfl

private lemma norm_eval₂_le_of_coeff_nonneg {σ : Type*} {a b : σ → ℂ}
    (hab : ∀ x, ‖a x‖ ≤ (b x).re ∧ (b x).im = 0)
    (p : MvPolynomial σ ℚ) (hp : ∀ m, 0 ≤ p.coeff m) :
    ‖MvPolynomial.eval₂ (algebraMap ℚ ℂ) a p‖ ≤ (MvPolynomial.eval₂ (algebraMap ℚ ℂ) b p).re ∧
      (MvPolynomial.eval₂ (algebraMap ℚ ℂ) b p).im = 0 := by
  classical
  have hsum : p = ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m) := p.as_sum
  have hterm : ∀ m ∈ p.support,
      ‖MvPolynomial.eval₂ (algebraMap ℚ ℂ) a (MvPolynomial.monomial m (p.coeff m))‖ ≤
        (MvPolynomial.eval₂ (algebraMap ℚ ℂ) b (MvPolynomial.monomial m (p.coeff m))).re ∧
        (MvPolynomial.eval₂ (algebraMap ℚ ℂ) b (MvPolynomial.monomial m (p.coeff m))).im = 0 := by
    intro m _
    simp only [MvPolynomial.eval₂_monomial, eq_ratCast, Complex.norm_mul, Complex.norm_ratCast]
    have hcm : 0 ≤ (p.coeff m : ℝ) := by exact_mod_cast hp m
    have hprod : ∏ x ∈ m.support, ‖a x‖ ^ m x ≤ (m.prod fun x k ↦ b x ^ k).re ∧
        (m.prod fun x k ↦ b x ^ k).im = 0 := by
      rw [Finsupp.prod]
      induction m.support using Finset.induction with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        have hbx : 0 ≤ (b x).re := le_trans (norm_nonneg _) (hab x).1
        have hbx_eq : b x = ((b x).re : ℂ) := Complex.ext rfl (hab x).2
        have hpow_eq : b x ^ m x = (((b x).re ^ m x : ℝ) : ℂ) := by
          conv_lhs => rw [hbx_eq, ← Complex.ofReal_pow]
        have hpow : ‖a x‖ ^ m x ≤ (b x ^ m x).re ∧ (b x ^ m x).im = 0 := by
          rw [hpow_eq, Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨pow_le_pow_left₀ (norm_nonneg _) (hab x).1 (m x), rfl⟩
        have hmul_im : (b x ^ m x * ∏ y ∈ s, b y ^ m y).im = 0 := by
          rw [Complex.mul_im, hpow.2, ih.2, mul_zero, zero_mul, add_zero]
        have hmul_re : (b x ^ m x * ∏ y ∈ s, b y ^ m y).re =
            (b x ^ m x).re * (∏ y ∈ s, b y ^ m y).re := by
          rw [Complex.mul_re, hpow.2, ih.2, mul_zero, sub_zero]
        refine ⟨?_, hmul_im⟩
        rw [hmul_re]
        exact mul_le_mul hpow.1 ih.1 (by positivity)
          (by rw [hpow_eq, Complex.ofReal_re]; exact pow_nonneg hbx _)
    have hq_re : (((p.coeff m : ℚ) : ℂ) * m.prod fun x k ↦ b x ^ k).re =
        (p.coeff m : ℝ) * (m.prod fun x k ↦ b x ^ k).re := by
      rw [Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, zero_mul, sub_zero]
    have hq_im : (((p.coeff m : ℚ) : ℂ) * m.prod fun x k ↦ b x ^ k).im = 0 := by
      rw [Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, hprod.2, mul_zero, zero_mul,
        add_zero]
    refine ⟨?_, hq_im⟩
    rw [hq_re, abs_of_nonneg hcm]
    simpa [Finsupp.prod, norm_prod, norm_pow] using mul_le_mul_of_nonneg_left hprod.1 hcm
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [MvPolynomial.eval₂_sum, Complex.re_sum, Complex.im_sum]
  refine ⟨le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m hm ↦ (hterm m hm).1), ?_⟩
  exact Finset.sum_eq_zero fun m hm ↦ (hterm m hm).2

/-- Coefficientwise majorant monotonicity for `coarmould a F (X j)` (`lemDFbetaiF`, `L2253`). -/
theorem coarmould_coeff_norm_le_of_majorant {ν : ℕ} {a b : NonlinPart ν}
    (hab : ∀ (i : Fin ν) (n : NIndex ν),
      ‖a.aCoeff i n‖ ≤ (b.aCoeff i n).re ∧ (b.aCoeff i n).im = 0)
    (F : NForest ν) (j : Fin ν) (e : Fin ν →₀ ℕ) :
    ‖MvPowerSeries.coeff e (NForest.coarmould a F (MvPowerSeries.X j))‖ ≤
      (MvPowerSeries.coeff e (NForest.coarmould b F (MvPowerSeries.X j))).re ∧
      (MvPowerSeries.coeff e (NForest.coarmould b F (MvPowerSeries.X j))).im = 0 := by
  classical
  rw [coarmould_eq_sum_betaPoly a F, coarmould_eq_sum_betaPoly b F]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul,
    Complex.re_sum, Complex.im_sum]
  have hX : (MvPowerSeries.X j : FormalSeries ν) = MvPowerSeries.monomial (Finsupp.single j 1) 1 :=
    MvPowerSeries.X_def j
  have hterm : ∀ i : Fin F.sortedTrees.length → Fin ν,
      ‖MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2) (betaPoly F i) *
          MvPowerSeries.coeff e (zShiftDeltaOp F.weight i (MvPowerSeries.X j))‖ ≤
        (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ b.aCoeff p.1 p.2) (betaPoly F i) *
          MvPowerSeries.coeff e (zShiftDeltaOp F.weight i (MvPowerSeries.X j))).re ∧
        (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ b.aCoeff p.1 p.2) (betaPoly F i) *
          MvPowerSeries.coeff e (zShiftDeltaOp F.weight i (MvPowerSeries.X j))).im = 0 := by
    intro i
    have hev := norm_eval₂_le_of_coeff_nonneg (fun p ↦ hab p.1 p.2) (betaPoly F i)
      (betaPoly_coeff_nonneg F i)
    by_cases hw : ∀ k : Fin ν, 0 ≤ F.weight k + (pderivCount i k : ℤ)
    · rw [hX, zShiftDeltaOp_monomial hw, map_smul, smul_eq_mul, MvPowerSeries.coeff_monomial]
      split_ifs with he
      · rw [mul_one, Complex.norm_mul, Complex.norm_natCast]
        have hre : (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ b.aCoeff p.1 p.2) (betaPoly F i) *
            (gammaCoeff i (Finsupp.single j 1) : ℂ)).re =
            (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ b.aCoeff p.1 p.2) (betaPoly F i)).re *
              (gammaCoeff i (Finsupp.single j 1) : ℝ) := by
          rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
        have him : (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ b.aCoeff p.1 p.2) (betaPoly F i) *
            (gammaCoeff i (Finsupp.single j 1) : ℂ)).im = 0 := by
          rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, hev.2, mul_zero, zero_mul,
            add_zero]
        exact ⟨by rw [hre]; exact mul_le_mul_of_nonneg_right hev.1 (Nat.cast_nonneg _), him⟩
      · simp
    · rw [zShiftDeltaOp_eq_zero_of_not_nonneg hw, LinearMap.zero_apply, map_zero, mul_zero,
        mul_zero]
      simp
  refine ⟨le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ ↦ (hterm i).1), ?_⟩
  exact Finset.sum_eq_zero fun i _ ↦ (hterm i).2

/-- When `b` has real non-negative coefficients, every `coarmould b F (monomial m 1)` has real
non-negative coefficients. -/
theorem coarmould_monomial_nonneg {ν : ℕ} {b : NonlinPart ν}
    (hb : ∀ (i : Fin ν) (n : NIndex ν), 0 ≤ (b.aCoeff i n).re ∧ (b.aCoeff i n).im = 0)
    (F : NForest ν) (m e : Fin ν →₀ ℕ) :
    0 ≤ (MvPowerSeries.coeff e (NForest.coarmould b F (MvPowerSeries.monomial m 1))).re ∧
      (MvPowerSeries.coeff e (NForest.coarmould b F (MvPowerSeries.monomial m 1))).im = 0 := by
  classical
  rw [coarmould_eq_sum_betaPoly b F]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul,
    Complex.re_sum, Complex.im_sum]
  have hterm : ∀ i : Fin F.sortedTrees.length → Fin ν,
      0 ≤ (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ b.aCoeff p.1 p.2) (betaPoly F i) *
          MvPowerSeries.coeff e (zShiftDeltaOp F.weight i (MvPowerSeries.monomial m 1))).re ∧
        (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ b.aCoeff p.1 p.2) (betaPoly F i) *
          MvPowerSeries.coeff e
            (zShiftDeltaOp F.weight i (MvPowerSeries.monomial m 1))).im = 0 := by
    intro i
    have hev := norm_eval₂_le_of_coeff_nonneg (a := fun _ ↦ 0)
      (fun p ↦ ⟨by simpa using (hb p.1 p.2).1, (hb p.1 p.2).2⟩)
      (betaPoly F i) (betaPoly_coeff_nonneg F i)
    have hnn : 0 ≤ (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ b.aCoeff p.1 p.2)
        (betaPoly F i)).re := le_trans (norm_nonneg _) hev.1
    by_cases hw : ∀ k : Fin ν, 0 ≤ F.weight k + (pderivCount i k : ℤ)
    · rw [zShiftDeltaOp_monomial hw, map_smul, smul_eq_mul, MvPowerSeries.coeff_monomial]
      split_ifs with he
      · rw [mul_one, Complex.mul_re, Complex.mul_im, hev.2]
        simp only [Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul, sub_zero]
        exact ⟨mul_nonneg hnn (Nat.cast_nonneg _), zero_add 0⟩
      · simp
    · rw [zShiftDeltaOp_eq_zero_of_not_nonneg hw, LinearMap.zero_apply, map_zero, mul_zero]
      simp
  exact ⟨Finset.sum_nonneg fun i _ ↦ (hterm i).1,
    Finset.sum_eq_zero fun i _ ↦ (hterm i).2⟩

/-- If `coarmould a F ≠ 0` and `b` dominates `a` coefficientwise, then for some monomial `z^m`,
the `(m + ‖F‖)`-coefficient of `coarmould b F (z^m)` has strictly positive real part. -/
theorem exists_pos_coeff_of_coarmould_ne_zero {ν : ℕ} {a b : NonlinPart ν} {F : NForest ν}
    (hab : ∀ (i : Fin ν) (n : NIndex ν),
      ‖a.aCoeff i n‖ ≤ (b.aCoeff i n).re ∧ (b.aCoeff i n).im = 0)
    (hne : NForest.coarmould a F ≠ 0) :
    ∃ m : Fin ν →₀ ℕ,
      0 < (MvPowerSeries.coeff (shiftExponent m F.weight)
        (NForest.coarmould b F (MvPowerSeries.monomial m 1))).re := by
  classical
  have hm_ex : ∃ m : Fin ν →₀ ℕ, NForest.coarmould a F (MvPowerSeries.monomial m 1) ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hne (formalOp_ext_monomial (coarmould_continuous a F) continuous_zero
      fun m ↦ by simpa using hzero m)
  rcases hm_ex with ⟨m, hm⟩
  rw [coarmould_eq_sum_betaPoly a F, LinearMap.sum_apply] at hm
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hpoly0 : MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ a.aCoeff p.1 p.2)
      (betaPoly F i₀) ≠ 0 := fun h ↦ hi₀ (by simp [h])
  have hdel0 : zShiftDeltaOp F.weight i₀ (MvPowerSeries.monomial m 1) ≠ 0 :=
    fun h ↦ hi₀ (by simp [h])
  have hw₀ : ∀ k : Fin ν, 0 ≤ F.weight k + (pderivCount i₀ k : ℤ) := by
    by_contra hno
    exact hdel0 (by rw [zShiftDeltaOp_eq_zero_of_not_nonneg hno, LinearMap.zero_apply])
  have hgam0 : gammaCoeff i₀ m ≠ 0 := by
    intro h
    apply hdel0
    rw [zShiftDeltaOp_monomial hw₀, h, Nat.cast_zero, zero_smul]
  have hev₀ := norm_eval₂_le_of_coeff_nonneg (fun p ↦ hab p.1 p.2) (betaPoly F i₀)
    (betaPoly_coeff_nonneg F i₀)
  have hpos_eval : 0 < (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ b.aCoeff p.1 p.2)
      (betaPoly F i₀)).re :=
    lt_of_lt_of_le (norm_pos_iff.mpr hpoly0) hev₀.1
  have hb_nn : ∀ (i : Fin ν) (n : NIndex ν), 0 ≤ (b.aCoeff i n).re ∧ (b.aCoeff i n).im = 0 :=
    fun i n ↦ ⟨le_trans (norm_nonneg _) (hab i n).1, (hab i n).2⟩
  refine ⟨m, ?_⟩
  rw [coarmould_eq_sum_betaPoly b F]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul,
    Complex.re_sum]
  have hnonneg : ∀ i : Fin F.sortedTrees.length → Fin ν,
      0 ≤ (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ b.aCoeff p.1 p.2) (betaPoly F i) *
          MvPowerSeries.coeff (shiftExponent m F.weight)
            (zShiftDeltaOp F.weight i (MvPowerSeries.monomial m 1))).re := by
    intro i
    have hev := norm_eval₂_le_of_coeff_nonneg (a := fun _ ↦ 0)
      (fun p ↦ ⟨by simpa using (hb_nn p.1 p.2).1, (hb_nn p.1 p.2).2⟩)
      (betaPoly F i) (betaPoly_coeff_nonneg F i)
    have hnn : 0 ≤ (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ b.aCoeff p.1 p.2)
        (betaPoly F i)).re := le_trans (norm_nonneg _) hev.1
    by_cases hw : ∀ k : Fin ν, 0 ≤ F.weight k + (pderivCount i k : ℤ)
    · rw [zShiftDeltaOp_monomial hw, map_smul, smul_eq_mul, MvPowerSeries.coeff_monomial,
        ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, Complex.mul_re, hev.2]
      simp only [Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
      exact mul_nonneg hnn (Nat.cast_nonneg _)
    · rw [zShiftDeltaOp_eq_zero_of_not_nonneg hw, LinearMap.zero_apply, map_zero, mul_zero]
      simp
  have hpos_term :
      0 < (MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun p ↦ b.aCoeff p.1 p.2) (betaPoly F i₀) *
          MvPowerSeries.coeff (shiftExponent m F.weight)
            (zShiftDeltaOp F.weight i₀ (MvPowerSeries.monomial m 1))).re := by
    rw [zShiftDeltaOp_monomial hw₀, map_smul, smul_eq_mul, MvPowerSeries.coeff_monomial,
      ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, Complex.mul_re, hev₀.2]
    simp only [Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
    exact mul_pos hpos_eval (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hgam0))
  exact lt_of_lt_of_le hpos_term
    (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ i₀))

end

end Papers.arxiv_2507_13216
