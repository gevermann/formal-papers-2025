module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Segal, "On some relatively free pro-p
   groups", arXiv:2505.04816, https://arxiv.org/abs/2505.04816. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04816.GroupAlgebraNotes

/-!
# Iwasawa Power-Series Coordinates and Rank-2 Intersection Lemma

This module constructs the multivariate power-series coordinate isomorphisms
$\mathbb{Z}_p[[\mathbb{Z}_p^n]] \simeq \mathbb{Z}_p[[X_1, \dots, X_n]]$,
$R = \mathbb{Z}_p[[X]] \simeq \mathbb{Z}_p[[\xi_1, \xi_2]]$, and
$\mathbb{Z}_p[[X \times X]] \simeq \mathbb{Z}_p[[\eta_1, \eta_2, \xi_1, \xi_2]]$, and proves
Lemma `\ref{RsmeetDelta}` ($R(1 - \gamma) \cap (R\tau + R\zeta) = (R\tau + R\zeta)(1 - \gamma)$)
from Subsection 3.2 of Dan Segal's
*On some relatively free pro-$p$ groups* (`arXiv:2505.04816`).

## Main declarations

* `Papers.arxiv_2505_04816.mvIwasawaAlgEquiv`,
  `Papers.arxiv_2505_04816.iwasawaTwoMvPowerSeriesEquiv`,
  `Papers.arxiv_2505_04816.iwasawaTwoProdMvPowerSeriesEquiv`: Iwasawa power-series coordinate
  algebra isomorphisms.
* `Papers.arxiv_2505_04816.tauElem`, `Papers.arxiv_2505_04816.skewSym_inter_tau_add_zeta`,
  `Papers.arxiv_2505_04816.mem_skewSym_inter_tau_add_zeta_iff`,
  `Papers.arxiv_2505_04816.completedGroupAlgebra_skewSym_inter_tau_add_zeta`: rank-2 intersection
  identity $R(1 - \gamma) \cap (R\tau + R\zeta) = (R\tau + R\zeta)(1 - \gamma)$ (Lemma
  `\ref{RsmeetDelta}`).

## Source correspondence

* `main.tex` (`arXiv:2505.04816`, Subsection 3.1 lines 424–494 and
  Subsection 3.2 `\label{finalsec}` lines 823–860):
  - Iwasawa power-series coordinates `iwasawaTwoMvPowerSeriesEquiv`,
    `iwasawaTwoProdMvPowerSeriesEquiv`.
  - Lemma `\ref{RsmeetDelta}`: `skewSym_inter_tau_add_zeta`,
    `mem_skewSym_inter_tau_add_zeta_iff`, `completedGroupAlgebra_skewSym_inter_tau_add_zeta`.

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti
open scoped MvPowerSeries.WithPiTopology

namespace Papers.arxiv_2505_04816

/-! ### 4. Power-Series Coordinates on Iwasawa Algebras -/

scoped instance instCompactSpaceMultiplicative (α : Type*) [TopologicalSpace α]
    [CompactSpace α] : CompactSpace (Multiplicative α) := inferInstanceAs (CompactSpace α)

scoped instance instIsLinearTopologyCompletedGroupAlgebra (p n : ℕ) [Fact p.Prime] :
    IsLinearTopology
      (completedGroupAlgebra ℤ_[p] (Multiplicative (Fin n → ℤ_[p])))
      (completedGroupAlgebra ℤ_[p] (Multiplicative (Fin n → ℤ_[p]))) :=
  TauCeti.NonarchimedeanAddGroup.isLinearTopology _ _

/-- Evaluation data for `X i ↦ ofAdd (Pi.single i 1) - 1` in `ℤ_p[[ℤ_p^n]]`. -/
theorem evalCoordHasEval (p n : ℕ) [Fact p.Prime] :
    MvPowerSeries.HasEval (fun i : Fin n ↦
      completedGroupAlgebra.of ℤ_[p] (Multiplicative (Fin n → ℤ_[p]))
        (Multiplicative.ofAdd (Pi.single i 1)) - 1) where
  hpow i := completedGroupAlgebra.isTopologicallyNilpotent_of_sub_one
    (isProP_multiplicative_pi_padicInt p (Fin n)) (Multiplicative.ofAdd (Pi.single i 1))
  tendsto_zero := by rw [Filter.cofinite_eq_bot]; exact Filter.tendsto_bot

/-- Evaluation `ℤ_p`-algebra homomorphism `MvPowerSeries (Fin n) ℤ_[p] →ₐ[ℤ_[p]] ℤ_p[[ℤ_p^n]]`
sending `X i` to `ofAdd (Pi.single i 1) - 1`. -/
noncomputable def mvEvalCoord (p n : ℕ) [Fact p.Prime] :
    MvPowerSeries (Fin n) ℤ_[p] →ₐ[ℤ_[p]]
      completedGroupAlgebra ℤ_[p] (Multiplicative (Fin n → ℤ_[p])) :=
  MvPowerSeries.aeval (evalCoordHasEval p n)

@[simp]
theorem mvEvalCoord_X (p n : ℕ) [Fact p.Prime] (i : Fin n) :
    mvEvalCoord p n (MvPowerSeries.X i) =
      completedGroupAlgebra.of ℤ_[p] (Multiplicative (Fin n → ℤ_[p]))
        (Multiplicative.ofAdd (Pi.single i 1)) - 1 := by
  rw [mvEvalCoord, MvPowerSeries.coe_aeval, MvPowerSeries.eval₂_X]

/-- Surjectivity of the multivariate power-series evaluation `mvEvalCoord p n`. -/
theorem mvEvalCoord_surjective (p n : ℕ) [Fact p.Prime] :
    Function.Surjective (mvEvalCoord p n) := by
  let Gn := Multiplicative (Fin n → ℤ_[p])
  have : CompactSpace (MvPowerSeries (Fin n) ℤ_[p]) :=
    inferInstanceAs (CompactSpace ((Fin n →₀ ℕ) → ℤ_[p]))
  have hclosed : IsClosed ((mvEvalCoord p n).range : Set (completedGroupAlgebra ℤ_[p] Gn)) := by
    rw [AlgHom.coe_range]
    exact (isCompact_range
      (MvPowerSeries.continuous_aeval (R := ℤ_[p]) (evalCoordHasEval p n))).isClosed
  have hgen : ∀ i : Fin n,
      completedGroupAlgebra.of ℤ_[p] Gn (Multiplicative.ofAdd (Pi.single i 1)) ∈
        (mvEvalCoord p n).range := fun i ↦
    (AlgHom.mem_range (mvEvalCoord p n)).mpr ⟨1 + MvPowerSeries.X i, by simp [Gn, mvEvalCoord_X]⟩
  have hgen_inv : ∀ i : Fin n,
      completedGroupAlgebra.of ℤ_[p] Gn (Multiplicative.ofAdd (Pi.single i 1))⁻¹ ∈
        (mvEvalCoord p n).range := fun i ↦ by
    obtain ⟨u, hu⟩ := MvPowerSeries.isUnit_iff_constantCoeff.mpr
      (by simp : IsUnit (MvPowerSeries.constantCoeff
        (1 + MvPowerSeries.X i : MvPowerSeries (Fin n) ℤ_[p])))
    refine (AlgHom.mem_range (mvEvalCoord p n)).mpr ⟨(↑u⁻¹ : MvPowerSeries (Fin n) ℤ_[p]),
      left_inv_eq_right_inv
        (a := completedGroupAlgebra.of ℤ_[p] Gn (Multiplicative.ofAdd (Pi.single i 1))) ?_ ?_⟩
    · have h1 : mvEvalCoord p n (1 + MvPowerSeries.X i) =
          completedGroupAlgebra.of ℤ_[p] Gn (Multiplicative.ofAdd (Pi.single i 1)) := by
        simp [Gn, mvEvalCoord_X]
      rw [← h1, ← hu, ← map_mul, Units.inv_mul, map_one]
    · rw [← map_mul, mul_inv_cancel, map_one]
  let S_gen : Set Gn := Set.range fun i : Fin n ↦ Multiplicative.ofAdd (Pi.single i 1)
  have hsub : (Subgroup.closure S_gen : Set Gn) ⊆
      completedGroupAlgebra.of ℤ_[p] Gn ⁻¹' (mvEvalCoord p n).range := fun g hg ↦
    (Subgroup.closure_induction
      (p := fun g _ ↦ completedGroupAlgebra.of ℤ_[p] Gn g ∈ (mvEvalCoord p n).range ∧
        completedGroupAlgebra.of ℤ_[p] Gn g⁻¹ ∈ (mvEvalCoord p n).range)
      (by rintro g ⟨i, rfl⟩; exact ⟨hgen i, hgen_inv i⟩)
      (by rw [inv_one, map_one]; exact ⟨one_mem _, one_mem _⟩)
      (by rintro g h _ _ ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
          rw [map_mul, mul_inv_rev, map_mul]; exact ⟨mul_mem hg1 hh1, mul_mem hh2 hg2⟩)
      (by rintro g _ ⟨hg1, hg2⟩; rw [inv_inv]; exact ⟨hg2, hg1⟩) hg).1
  have hall : ∀ g : Gn, completedGroupAlgebra.of ℤ_[p] Gn g ∈ (mvEvalCoord p n).range := fun g ↦
    closure_minimal hsub (hclosed.preimage (completedGroupAlgebra.continuous_of ℤ_[p] Gn))
      (by rw [← Subgroup.topologicalClosure_coe, topologicallyGenerates_ofAdd_single_padicInt]
          exact Set.mem_univ g)
  have hspan : (Submodule.span ℤ_[p] (Set.range (completedGroupAlgebra.of ℤ_[p] Gn)) :
      Set (completedGroupAlgebra ℤ_[p] Gn)) ⊆ (mvEvalCoord p n).range :=
    Submodule.span_le (p := Subalgebra.toSubmodule (mvEvalCoord p n).range).mpr
      (Set.range_subset_iff.mpr hall)
  intro x
  have hx : x ∈ ((mvEvalCoord p n).range : Set (completedGroupAlgebra ℤ_[p] Gn)) := by
    rw [← hclosed.closure_eq]
    exact closure_mono hspan
      ((completedGroupAlgebra.dense_span_range_of ℤ_[p] Gn).closure_eq ▸ Set.mem_univ x)
  exact hx

private noncomputable def modPowHom (p n N : ℕ) [Fact p.Prime] :
    Multiplicative (Fin n → ℤ_[p]) →ₜ* Multiplicative (Fin n → ZMod (p ^ N)) where
  toFun g := Multiplicative.ofAdd fun i ↦ PadicInt.toZModPow N (g.toAdd i)
  map_one' := by ext i; simp
  map_mul' a b := by ext i; simp only [toAdd_ofAdd, toAdd_mul, Pi.add_apply, map_add]
  continuous_toFun := continuous_of_discreteTopology.comp (continuous_ofAdd.comp
    (continuous_pi fun i ↦ (PadicInt.continuous_toZModPow N).comp
      ((continuous_apply i).comp continuous_toAdd)))

private noncomputable def modPowAlgHom (p n N : ℕ) [Fact p.Prime] :
    completedGroupAlgebra ℤ_[p] (Multiplicative (Fin n → ℤ_[p])) →ₐ[ℤ_[p]]
      MonoidAlgebra ℤ_[p] (Multiplicative (Fin n → ZMod (p ^ N))) :=
  (MonoidAlgebra.mapDomainAlgHom ℤ_[p] ℤ_[p] QuotientGroup.quotientBot.toMonoidHom).comp
    ((completedGroupAlgebra.proj ℤ_[p] (Multiplicative (Fin n → ZMod (p ^ N))) ⊥).comp
      (completedGroupAlgebra.map ℤ_[p] (modPowHom p n N).toMonoidHom
        (map_continuous (modPowHom p n N))))

private lemma modPowAlgHom_of (p n N : ℕ) [Fact p.Prime] (g : Multiplicative (Fin n → ℤ_[p])) :
    modPowAlgHom p n N (completedGroupAlgebra.of ℤ_[p] (Multiplicative (Fin n → ℤ_[p])) g) =
      MonoidAlgebra.of ℤ_[p] _ (modPowHom p n N g) := by
  dsimp only [modPowAlgHom, AlgHom.coe_comp, Function.comp_apply]
  rw [completedGroupAlgebra.map_of, completedGroupAlgebra.proj_of,
    MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]; rfl

private lemma modPowAlgHom_coeff_continuous (p n N : ℕ) [Fact p.Prime]
    (g : Multiplicative (Fin n → ZMod (p ^ N))) :
    Continuous fun x : completedGroupAlgebra ℤ_[p] (Multiplicative (Fin n → ℤ_[p])) ↦
      (modPowAlgHom p n N x).coeff g := by
  have heq : (fun x : completedGroupAlgebra ℤ_[p] (Multiplicative (Fin n → ℤ_[p])) ↦
      (modPowAlgHom p n N x).coeff g) =
      fun x ↦ (completedGroupAlgebra.proj ℤ_[p] (Multiplicative (Fin n → ZMod (p ^ N))) ⊥
        (completedGroupAlgebra.map ℤ_[p] (modPowHom p n N).toMonoidHom
          (map_continuous (modPowHom p n N)) x)).coeff
        (QuotientGroup.quotientBot.symm g) := by
    funext x; dsimp only [modPowAlgHom, AlgHom.coe_comp, Function.comp_apply]
    rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.coeff_mapDomain]
    exact Finsupp.mapDomain_equiv_apply (f := QuotientGroup.quotientBot.toEquiv) _ g
  rw [heq]
  exact (completedGroupAlgebra.continuous_coeff_proj ℤ_[p] _ ⊥ _).comp
    (completedGroupAlgebra.continuous_map ℤ_[p] (modPowHom p n N).toMonoidHom
      (map_continuous (modPowHom p n N)))

private lemma dvd_coeff_of_mvEvalCoord_eq_zero (p n : ℕ) [Fact p.Prime]
    {ψ : MvPowerSeries (Fin n) ℤ_[p]} (hψ : mvEvalCoord p n ψ = 0) (d : Fin n →₀ ℕ) :
    (p : ℤ_[p]) ∣ MvPowerSeries.coeff d ψ := by
  classical
  let Gn := Multiplicative (Fin n → ℤ_[p])
  let Gm := Multiplicative (Fin n → ZMod (p ^ (Finset.univ.sup d + 1)))
  let N : ℕ := Finset.univ.sup d + 1
  have hpN : ∀ i : Fin n, d i < p ^ N := fun i ↦
    Nat.lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i))
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.le_of_lt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)))
  let x_mod (i : Fin n) : MonoidAlgebra ℤ_[p] Gm :=
    MonoidAlgebra.of ℤ_[p] Gm (Multiplicative.ofAdd (Pi.single i (1 : ZMod (p ^ N)))) - 1
  have hpow_dvd : ∀ i : Fin n, (p : MonoidAlgebra ℤ_[p] Gm) ∣ x_mod i ^ (p ^ N) := fun i ↦ by
    refine (Fact.out : p.Prime).dvd_sub_one_pow_of_pow_eq_one ?_
    have hpi : (p ^ N : ℕ) • (Pi.single i (1 : ZMod (p ^ N)) : Fin n → ZMod (p ^ N)) = 0 := by
      ext j; simp [Pi.single_apply]
    rw [← map_pow, ← ofAdd_nsmul, hpi, ofAdd_zero, map_one]
  let box : Finset (Fin n →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.range (p ^ N)).image
      (fun f ↦ Finsupp.equivFunOnFinite.symm f)
  have hbox_iff : ∀ e : Fin n →₀ ℕ, e ∈ box ↔ ∀ i : Fin n, e i < p ^ N := fun e ↦ by
    simp only [box, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun ⟨f, hf, hfe⟩ i ↦ by simpa [← hfe] using hf i,
      fun he ↦ ⟨fun i ↦ e i, he, by ext i; simp⟩⟩
  let ψ_trunc : MvPolynomial (Fin n) ℤ_[p] :=
    ∑ e ∈ box, MvPolynomial.monomial e (MvPowerSeries.coeff e ψ)
  let ψ_rem : MvPowerSeries (Fin n) ℤ_[p] := ψ - (ψ_trunc : MvPowerSeries (Fin n) ℤ_[p])
  have heval_trunc :
      modPowAlgHom p n N (mvEvalCoord p n (ψ_trunc : MvPowerSeries (Fin n) ℤ_[p])) =
        MvPolynomial.aeval x_mod ψ_trunc := by
    have hcoe_sum : ((ψ_trunc : MvPolynomial (Fin n) ℤ_[p]) : MvPowerSeries (Fin n) ℤ_[p]) =
        ∑ e ∈ box, (MvPolynomial.monomial e (MvPowerSeries.coeff e ψ) :
          MvPowerSeries (Fin n) ℤ_[p]) := by
      ext e; simp [ψ_trunc, MvPolynomial.coeff_coe, MvPowerSeries.coeff_monomial,
        Finset.sum_ite_eq']
    rw [hcoe_sum]; dsimp only [ψ_trunc]; rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hm : (MvPowerSeries.monomial e (MvPowerSeries.coeff e ψ) : MvPowerSeries (Fin n) ℤ_[p]) =
        MvPowerSeries.C (MvPowerSeries.coeff e ψ) * e.prod fun i k ↦ MvPowerSeries.X i ^ k :=
      MvPowerSeries.ext fun m ↦ by
        simp only [MvPowerSeries.coeff_C_mul, ← MvPowerSeries.monomial_one_eq,
          MvPowerSeries.coeff_monomial, mul_ite, mul_one, mul_zero]
    have hcoe : (↑(MvPolynomial.monomial e (MvPowerSeries.coeff e ψ)) :
        MvPowerSeries (Fin n) ℤ_[p]) = MvPowerSeries.monomial e (MvPowerSeries.coeff e ψ) :=
      MvPolynomial.coe_monomial e (MvPowerSeries.coeff e ψ)
    have hC : modPowAlgHom p n N (mvEvalCoord p n (MvPowerSeries.C (MvPowerSeries.coeff e ψ))) =
        algebraMap ℤ_[p] (MonoidAlgebra ℤ_[p] Gm) (MvPowerSeries.coeff e ψ) := by
      change modPowAlgHom p n N (mvEvalCoord p n (algebraMap ℤ_[p] _ (MvPowerSeries.coeff e ψ))) = _
      rw [AlgHom.commutes, AlgHom.commutes]
    rw [hcoe, MvPolynomial.aeval_monomial, hm, map_mul, map_mul, hC,
      map_finsuppProd, map_finsuppProd]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [map_pow, map_pow, mvEvalCoord_X, map_sub, map_one, modPowAlgHom_of]
    have hmod_i : modPowHom p n N (Multiplicative.ofAdd (Pi.single i (1 : ℤ_[p]))) =
        Multiplicative.ofAdd (Pi.single i (1 : ZMod (p ^ N))) := by
      ext j; simp [modPowHom, Pi.single_apply]
    rw [hmod_i]
  have hrem_dvd : ∃ z : MonoidAlgebra ℤ_[p] Gm,
      modPowAlgHom p n N (mvEvalCoord p n ψ_rem) = (p : ℤ_[p]) • z := by
    have hcoeff_dvd : ∀ g : Gm,
        (p : ℤ_[p]) ∣ (modPowAlgHom p n N (mvEvalCoord p n ψ_rem)).coeff g := fun g ↦ by
      have hset : (Ideal.span {(p : ℤ_[p])} : Set ℤ_[p]) =
          Set.range (fun x : ℤ_[p] ↦ (p : ℤ_[p]) * x) := by
        ext x; simp [Ideal.mem_span_singleton, dvd_def, eq_comm]
      have hcl : IsClosed (Ideal.span {(p : ℤ_[p])} : Set ℤ_[p]) := by
        rw [hset]
        exact (isCompact_range
          (continuous_const.mul (continuous_id : Continuous (id : ℤ_[p] → ℤ_[p])))).isClosed
      let evalCoeff : completedGroupAlgebra ℤ_[p] Gn →ₗ[ℤ_[p]] ℤ_[p] :=
        { toFun w := (modPowAlgHom p n N w).coeff g
          map_add' x y := by rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply]
          map_smul' c x := by rw [map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply]; rfl }
      have hsum := (MvPowerSeries.hasSum_aeval (evalCoordHasEval p n) ψ_rem).map
        evalCoeff (modPowAlgHom_coeff_continuous p n N g)
      have hmem : evalCoeff (mvEvalCoord p n ψ_rem) ∈ (Ideal.span {(p : ℤ_[p])} : Set ℤ_[p]) := by
        refine hcl.mem_of_tendsto (show Filter.Tendsto _ Filter.atTop (nhds _) from hsum)
          (Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun e _ ↦ ?_)
        by_cases he : e ∈ box
        · have hrc : MvPowerSeries.coeff e ψ_rem = 0 := by
            simp [ψ_rem, ψ_trunc, MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial,
              Finset.sum_ite_eq', he]
          simp [hrc]
        · rw [hbox_iff, not_forall] at he; obtain ⟨i, hi⟩ := he; rw [not_lt] at hi
          have hterm : modPowAlgHom p n N (MvPowerSeries.coeff e ψ_rem •
              e.prod fun j k ↦ (completedGroupAlgebra.of ℤ_[p] Gn
                (Multiplicative.ofAdd (Pi.single j 1)) - 1) ^ k) =
              MvPowerSeries.coeff e ψ_rem • e.prod fun j k ↦ x_mod j ^ k := by
            rw [map_smul]; congr 1
            simp only [Gn, map_finsuppProd, map_pow, map_sub, map_one, modPowAlgHom_of]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hmod_j : modPowHom p n N (Multiplicative.ofAdd (Pi.single j (1 : ℤ_[p]))) =
                Multiplicative.ofAdd (Pi.single j (1 : ZMod (p ^ N))) := by
              ext l; simp [modPowHom, Pi.single_apply]
            dsimp only [x_mod]; rw [hmod_j]
          change (modPowAlgHom p n N (MvPowerSeries.coeff e ψ_rem •
              e.prod fun j k ↦ (completedGroupAlgebra.of ℤ_[p] Gn
                (Multiplicative.ofAdd (Pi.single j 1)) - 1) ^ k)).coeff g ∈
            Ideal.span {(p : ℤ_[p])}
          rw [hterm, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
            Ideal.mem_span_singleton]
          refine dvd_mul_of_dvd_right ?_ _
          obtain ⟨q, hq⟩ := hpow_dvd i
          have hi_mem : i ∈ e.support := Finsupp.mem_support_iff.mpr
            (Nat.ne_of_gt (lt_of_lt_of_le (pow_pos (Fact.out : p.Prime).pos N) hi))
          have hpow_i : x_mod i ^ e i = (↑p * q) * x_mod i ^ (e i - p ^ N) := by
            rw [← hq, ← pow_add, Nat.add_sub_cancel' hi]
          have hpsmul : (↑p : MonoidAlgebra ℤ_[p] Gm) * q = (p : ℤ_[p]) • q := by
            ext a; simp [Algebra.smul_def]
          rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hi_mem, hpow_i, hpsmul,
            smul_mul_assoc, smul_mul_assoc,
            MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
          exact dvd_mul_right _ _
      exact Ideal.mem_span_singleton.mp hmem
    choose c hc using hcoeff_dvd
    refine ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm c), ?_⟩
    refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g ↦ ?_)
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, hc g]; rfl
  obtain ⟨z, hz⟩ := hrem_dvd
  have hsum_eq : MvPolynomial.aeval x_mod ψ_trunc = (p : ℤ_[p]) • (-z) := by
    have h0 := congrArg (modPowAlgHom p n N) hψ
    have hsplit : ψ = (ψ_trunc : MvPowerSeries (Fin n) ℤ_[p]) + ψ_rem := by simp [ψ_rem]
    rw [hsplit, map_add, map_add, heval_trunc, hz, map_zero] at h0
    rw [smul_neg]; exact eq_neg_of_add_eq_zero_left h0
  by_contra hnot_dvd
  let bad : Finset (Fin n →₀ ℕ) := box.filter fun e ↦ ¬ ((p : ℤ_[p]) ∣ MvPowerSeries.coeff e ψ)
  have hbad_ne : bad.Nonempty := ⟨d, Finset.mem_filter.mpr ⟨(hbox_iff d).mpr hpN, hnot_dvd⟩⟩
  obtain ⟨e₀, he₀_mem, he₀_max⟩ := bad.exists_max_image (fun e ↦ ∑ i : Fin n, e i) hbad_ne
  have he₀_box : e₀ ∈ box := (Finset.mem_filter.mp he₀_mem).1
  have he₀_ndvd : ¬ ((p : ℤ_[p]) ∣ MvPowerSeries.coeff e₀ ψ) := (Finset.mem_filter.mp he₀_mem).2
  let g₀ : Gm := Multiplicative.ofAdd fun i : Fin n ↦ (e₀ i : ZMod (p ^ N))
  have hbasis_coeff : ∀ e ∈ box, ∑ i : Fin n, e i ≤ ∑ i : Fin n, e₀ i →
      (e.prod fun i k ↦ x_mod i ^ k).coeff g₀ = if e = e₀ then 1 else 0 := by
    intro e he hdeg
    have he_lt := (hbox_iff e).mp he
    have he₀_lt := (hbox_iff e₀).mp he₀_box
    have hprod_expand : (e.prod fun i k ↦ x_mod i ^ k) =
        ∏ i : Fin n, (MonoidAlgebra.of ℤ_[p] Gm
          (Multiplicative.ofAdd (Pi.single i (1 : ZMod (p ^ N)))) - 1) ^ e i := by
      dsimp only [x_mod]; rw [Finsupp.prod]
      refine Finset.prod_subset (Finset.subset_univ e.support) fun i _ hi ↦ ?_
      simp only [Finsupp.mem_support_iff, ne_eq, not_not] at hi; simp [hi]
    have hterm_expand : ∀ i : Fin n,
        (MonoidAlgebra.of ℤ_[p] Gm
          (Multiplicative.ofAdd (Pi.single i (1 : ZMod (p ^ N)))) - 1) ^ e i =
          ∑ m : {m // m ∈ Finset.range (e i + 1)},
            (((e i).choose m.1 : ℤ_[p]) * (-1 : ℤ_[p]) ^ (e i - m.1)) •
              MonoidAlgebra.of ℤ_[p] Gm
                ((Multiplicative.ofAdd (Pi.single i (1 : ZMod (p ^ N)))) ^ m.1) := fun i ↦ by
      rw [sub_eq_add_neg, add_pow, ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← map_pow, ← neg_one_smul ℤ_[p] (1 : MonoidAlgebra ℤ_[p] Gm), smul_pow, one_pow,
        mul_smul_comm, mul_one, smul_mul_assoc,
        mul_comm _ (((e i).choose m.1 : ℕ) : MonoidAlgebra ℤ_[p] Gm), ← nsmul_eq_mul,
        ← Nat.cast_smul_eq_nsmul (R := ℤ_[p]), smul_smul, mul_comm ((-1 : ℤ_[p]) ^ (e i - m.1))]
    rw [hprod_expand]; simp_rw [hterm_expand]
    rw [Finset.prod_univ_sum, MonoidAlgebra.coeff_sum]
    have hsingle_term : ∀ f : ∀ i : Fin n, {m // m ∈ Finset.range (e i + 1)},
        (∏ i : Fin n, (((e i).choose (f i).1 : ℤ_[p]) * (-1 : ℤ_[p]) ^ (e i - (f i).1)) •
          MonoidAlgebra.of ℤ_[p] Gm
            ((Multiplicative.ofAdd (Pi.single i (1 : ZMod (p ^ N)))) ^ (f i).1)).coeff g₀ =
        if (fun i ↦ (f i).1) = fun i ↦ e₀ i then
          ∏ i : Fin n, (((e i).choose (e₀ i) : ℤ_[p]) * (-1 : ℤ_[p]) ^ (e i - e₀ i))
        else 0 := fun f ↦ by
      rw [Finset.prod_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
        ← map_prod, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      have hgrp :
          (∏ i : Fin n, (Multiplicative.ofAdd (Pi.single i (1 : ZMod (p ^ N)))) ^ (f i).1) = g₀ ↔
            (fun i ↦ (f i).1) = fun i ↦ e₀ i := by
        have hprod_g :
            (∏ i : Fin n, (Multiplicative.ofAdd (Pi.single i (1 : ZMod (p ^ N)))) ^ (f i).1) =
              Multiplicative.ofAdd fun i : Fin n ↦ ((f i).1 : ZMod (p ^ N)) := by
          simp only [← ofAdd_nsmul, ← ofAdd_sum]
          congr 2; ext i; simp [Finset.sum_apply, Pi.single_apply]
        rw [hprod_g]; simp only [g₀, EmbeddingLike.apply_eq_iff_eq, funext_iff]
        refine forall_congr' fun i ↦ ?_
        have hfi_lt : (f i).1 < p ^ N :=
          lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp (f i).2)) (he_lt i)
        have : NeZero (p ^ N) := ⟨pow_ne_zero N (Fact.out : p.Prime).ne_zero⟩
        rw [ZMod.natCast_eq_natCast_iff']
        simp [Nat.mod_eq_of_lt hfi_lt, Nat.mod_eq_of_lt (he₀_lt i)]
      by_cases hf_eq : (fun i ↦ (f i).1) = fun i ↦ e₀ i
      · rw [ite_eq_left (hgrp.mpr hf_eq), ite_eq_left hf_eq]
        have hf_val : ∀ i, (f i).1 = e₀ i := congrFun hf_eq; simp [hf_val]
      · rw [ite_eq_right (mt hgrp.mp hf_eq), ite_eq_right hf_eq, mul_zero]
    rw [Finsupp.finsetSum_apply, Finset.sum_congr rfl fun f _ ↦ hsingle_term f]
    split_ifs with he_eq
    · subst he_eq
      let f₀ : ∀ i : Fin n, {m // m ∈ Finset.range (e i + 1)} :=
        fun i ↦ ⟨e i, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
      rw [Finset.sum_eq_single f₀]
      · dsimp only [f₀]; simp
      · intro f _ hne
        have hne' : (fun i ↦ (f i).1) ≠ fun i ↦ (f₀ i).1 := fun h ↦
          hne (funext fun i ↦ Subtype.ext (congrFun h i))
        simp [f₀, hne']
      · intro hmem; exact absurd (Finset.mem_univ f₀) hmem
    · rw [Finset.sum_eq_zero]; intro f _
      split_ifs with hf_eq
      · exfalso; apply he_eq
        have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), e₀ i ≤ e i := fun i _ ↦ by
          rw [← congrFun hf_eq i]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (f i).2)
        have heq_i := (Finset.sum_eq_sum_iff_of_le hle).mp
          (le_antisymm (Finset.sum_le_sum hle) hdeg)
        ext i; exact (heq_i i (Finset.mem_univ i)).symm
      · rfl
  have hcoeff_g₀ := congrArg (fun w : MonoidAlgebra ℤ_[p] Gm ↦ w.coeff g₀) hsum_eq
  simp only [ψ_trunc, map_sum, MvPolynomial.aeval_monomial, ← Algebra.smul_def,
    MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul] at hcoeff_g₀
  rw [← Finset.add_sum_erase box _ he₀_box, hbasis_coeff e₀ he₀_box le_rfl,
    ite_eq_left rfl, mul_one] at hcoeff_g₀
  have hdvd_rest : (p : ℤ_[p]) ∣
      ∑ e ∈ box.erase e₀, MvPowerSeries.coeff e ψ * (e.prod fun i k ↦ x_mod i ^ k).coeff g₀ := by
    refine Finset.dvd_sum fun e he_er ↦ ?_
    obtain ⟨hne, he_box⟩ := Finset.mem_erase.mp he_er
    by_cases he_bad : e ∈ bad
    · rw [hbasis_coeff e he_box (he₀_max e he_bad), ite_eq_right hne, mul_zero]; exact dvd_zero _
    · simp only [bad, Finset.mem_filter, he_box, true_and, not_not] at he_bad
      exact dvd_mul_of_dvd_left he_bad _
  have hdvd_rhs : (p : ℤ_[p]) ∣ (p : ℤ_[p]) * (-z).coeff g₀ := dvd_mul_right _ _
  rw [← hcoeff_g₀] at hdvd_rhs; exact he₀_ndvd ((dvd_add_left hdvd_rest).mp hdvd_rhs)

/-- Injectivity of the multivariate power-series evaluation `mvEvalCoord p n`. -/
theorem mvEvalCoord_injective (p n : ℕ) [Fact p.Prime] : Function.Injective (mvEvalCoord p n) := by
  refine (injective_iff_map_eq_zero (mvEvalCoord p n)).mpr fun ψ hψ ↦ ?_
  have key : ∀ k : ℕ, ∀ ψ : MvPowerSeries (Fin n) ℤ_[p], mvEvalCoord p n ψ = 0 →
      ∀ d : Fin n →₀ ℕ, (p : ℤ_[p]) ^ k ∣ MvPowerSeries.coeff d ψ := by
    intro k; induction k with
    | zero => exact fun _ _ _ ↦ one_dvd _
    | succ k ih =>
      intro ψ hψ d
      choose χ hχ using fun e ↦ dvd_coeff_of_mvEvalCoord_eq_zero p n hψ e
      let χ_ps : MvPowerSeries (Fin n) ℤ_[p] := χ
      have hψχ : ψ = (p : ℤ_[p]) • χ_ps := MvPowerSeries.ext fun e ↦ hχ e
      have hχ0 : mvEvalCoord p n χ_ps = 0 := by
        rw [hψχ, map_smul] at hψ
        exact (smul_eq_zero.mp hψ).resolve_left (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      rw [hψχ, pow_succ']; exact mul_dvd_mul_left _ (ih χ_ps hχ0 d)
  refine MvPowerSeries.ext fun d ↦ ?_
  have hmem : MvPowerSeries.coeff d ψ ∈ ⨅ k : ℕ, Ideal.span {(p : ℤ_[p])} ^ k := by
    rw [Ideal.mem_iInf]; intro k
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact key k ψ hψ d
  have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (I := Ideal.span {(p : ℤ_[p])})
    (Ideal.span_singleton_ne_top (mem_nonunits_iff.mp PadicInt.p_nonunit))
  rwa [hbot, Ideal.mem_bot] at hmem

/-- Power-series coordinate isomorphism `ℤ_p[[ℤ_p^n]] ≃ₐ[ℤ_[p]] MvPowerSeries (Fin n) ℤ_[p]`. -/
noncomputable def mvIwasawaAlgEquiv (p n : ℕ) [Fact p.Prime] :
    completedGroupAlgebra ℤ_[p] (Multiplicative (Fin n → ℤ_[p])) ≃ₐ[ℤ_[p]]
      MvPowerSeries (Fin n) ℤ_[p] :=
  (AlgEquiv.ofBijective (mvEvalCoord p n)
    ⟨mvEvalCoord_injective p n, mvEvalCoord_surjective p n⟩).symm

private lemma continuous_mvIwasawaAlgEquiv_symm (p n : ℕ) [Fact p.Prime] :
    Continuous (mvIwasawaAlgEquiv p n).symm :=
  MvPowerSeries.continuous_aeval (R := ℤ_[p]) (evalCoordHasEval p n)

@[simp]
theorem mvIwasawaAlgEquiv_symm_X (p n : ℕ) [Fact p.Prime] (i : Fin n) :
    (mvIwasawaAlgEquiv p n).symm (MvPowerSeries.X i) =
      completedGroupAlgebra.of ℤ_[p] (Multiplicative (Fin n → ℤ_[p]))
        (Multiplicative.ofAdd (Pi.single i 1)) - 1 := mvEvalCoord_X p n i

@[simp]
theorem mvIwasawaAlgEquiv_of_single (p n : ℕ) [Fact p.Prime] (i : Fin n) :
    mvIwasawaAlgEquiv p n
      (completedGroupAlgebra.of ℤ_[p] (Multiplicative (Fin n → ℤ_[p]))
        (Multiplicative.ofAdd (Pi.single i 1))) = 1 + MvPowerSeries.X i := by
  have h : (mvIwasawaAlgEquiv p n).symm (1 + MvPowerSeries.X i) =
      completedGroupAlgebra.of ℤ_[p] (Multiplicative (Fin n → ℤ_[p]))
        (Multiplicative.ofAdd (Pi.single i 1)) := by
    rw [map_add, map_one, mvIwasawaAlgEquiv_symm_X, add_sub_cancel]
  rw [← h, AlgEquiv.apply_symm_apply]

/-- Canonical topological group isomorphism `AbelianQuot p ≃ₜ* Multiplicative (Fin 2 → ℤ_[p])`. -/
noncomputable def abelianQuotTopEquiv (p : ℕ) [Fact p.Prime] :
    AbelianQuot p ≃ₜ* Multiplicative (Fin 2 → ℤ_[p]) := freeProP.abelianizationEquiv p (Fin 2)

private lemma abelianQuotTopEquiv_genX (p : ℕ) [Fact p.Prime] :
    abelianQuotTopEquiv p (genX p : AbelianQuot p) = Multiplicative.ofAdd (Pi.single 0 1) := by
  change freeProP.abelianizationEquiv p (Fin 2)
      ((freeProP.of 0 : freeProPTwo p) : TopologicalAbelianization (freeProP p (Fin 2))) = _
  rw [freeProP.abelianizationEquiv_mk, freeProP.exponentSum_of]

private lemma abelianQuotTopEquiv_genY (p : ℕ) [Fact p.Prime] :
    abelianQuotTopEquiv p (genY p : AbelianQuot p) = Multiplicative.ofAdd (Pi.single 1 1) := by
  change freeProP.abelianizationEquiv p (Fin 2)
      ((freeProP.of 1 : freeProPTwo p) : TopologicalAbelianization (freeProP p (Fin 2))) = _
  rw [freeProP.abelianizationEquiv_mk, freeProP.exponentSum_of]

/-- Power-series coordinate isomorphism `IwasawaAlgebraTwo p ≃ₐ[ℤ_[p]] MvPowerSeries (Fin 2) ℤ_[p]`
identifying `ℤ_p[[X]]` with `ℤ_p[[ξ₁, ξ₂]]`. -/
noncomputable def iwasawaTwoMvPowerSeriesEquiv (p : ℕ) [Fact p.Prime] :
    IwasawaAlgebraTwo p ≃ₐ[ℤ_[p]] MvPowerSeries (Fin 2) ℤ_[p] :=
  (completedGroupAlgebra.domCongr ℤ_[p] (abelianQuotTopEquiv p)).trans (mvIwasawaAlgEquiv p 2)

theorem iwasawaTwoMvPowerSeriesEquiv_def (p : ℕ) [Fact p.Prime] :
    iwasawaTwoMvPowerSeriesEquiv p =
      (completedGroupAlgebra.domCongr ℤ_[p] (abelianQuotTopEquiv p)).trans
        (mvIwasawaAlgEquiv p 2) := rfl

@[simp]
theorem iwasawaTwoMvPowerSeriesEquiv_genX (p : ℕ) [Fact p.Prime] :
    iwasawaTwoMvPowerSeriesEquiv p
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (genX p : AbelianQuot p)) =
      1 + MvPowerSeries.X 0 := by
  rw [iwasawaTwoMvPowerSeriesEquiv, AlgEquiv.trans_apply, completedGroupAlgebra.domCongr_of,
    abelianQuotTopEquiv_genX, mvIwasawaAlgEquiv_of_single]

@[simp]
theorem iwasawaTwoMvPowerSeriesEquiv_genY (p : ℕ) [Fact p.Prime] :
    iwasawaTwoMvPowerSeriesEquiv p
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (genY p : AbelianQuot p)) =
      1 + MvPowerSeries.X 1 := by
  rw [iwasawaTwoMvPowerSeriesEquiv, AlgEquiv.trans_apply, completedGroupAlgebra.domCongr_of,
    abelianQuotTopEquiv_genY, mvIwasawaAlgEquiv_of_single]

/-- Canonical topological group isomorphism
`AbelianQuot p × AbelianQuot p ≃ₜ* Multiplicative (Fin 4 → ℤ_[p])`. -/
noncomputable def abelianQuotProdTopEquiv (p : ℕ) [Fact p.Prime] :
    AbelianQuot p × AbelianQuot p ≃ₜ* Multiplicative (Fin 4 → ℤ_[p]) where
  toFun q := Multiplicative.ofAdd
    (Sum.elim (abelianQuotTopEquiv p q.1).toAdd (abelianQuotTopEquiv p q.2).toAdd ∘
      (finSumFinEquiv (m := 2) (n := 2)).symm)
  invFun v :=
    ((abelianQuotTopEquiv p).symm (Multiplicative.ofAdd fun i : Fin 2 ↦
        v.toAdd (finSumFinEquiv (m := 2) (n := 2) (Sum.inl i))),
     (abelianQuotTopEquiv p).symm (Multiplicative.ofAdd fun i : Fin 2 ↦
        v.toAdd (finSumFinEquiv (m := 2) (n := 2) (Sum.inr i))))
  left_inv q := by
    ext
    · apply (abelianQuotTopEquiv p).injective; rw [ContinuousMulEquiv.apply_symm_apply]; ext i; simp
    · apply (abelianQuotTopEquiv p).injective; rw [ContinuousMulEquiv.apply_symm_apply]; ext i; simp
  right_inv v := by
    ext j; obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective j
    rcases s with i | i <;> simp
  map_mul' a b := by
    ext j; obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective j
    rcases s with i | i <;> simp
  continuous_toFun := continuous_ofAdd.comp (continuous_pi fun j ↦ by
    obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective j
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rcases s with i | i
    · exact (continuous_apply i).comp
        (continuous_toAdd.comp ((abelianQuotTopEquiv p).continuous_toFun.comp continuous_fst))
    · exact (continuous_apply i).comp
        (continuous_toAdd.comp ((abelianQuotTopEquiv p).continuous_toFun.comp continuous_snd)))
  continuous_invFun :=
    ((abelianQuotTopEquiv p).continuous_invFun.comp (continuous_ofAdd.comp
      (continuous_pi fun i : Fin 2 ↦
        (continuous_apply (finSumFinEquiv (m := 2) (n := 2) (Sum.inl i))).comp
          (continuous_toAdd (X := Fin 4 → ℤ_[p]))))).prodMk
    ((abelianQuotTopEquiv p).continuous_invFun.comp (continuous_ofAdd.comp
      (continuous_pi fun i : Fin 2 ↦
        (continuous_apply (finSumFinEquiv (m := 2) (n := 2) (Sum.inr i))).comp
          (continuous_toAdd (X := Fin 4 → ℤ_[p])))))

/-- Power-series coordinate isomorphism
`completedGroupAlgebra ℤ_[p] (AbelianQuot p × AbelianQuot p) ≃ₐ[ℤ_[p]] SSeries p 2`
identifying `ℤ_p[[X × X]]` with `ℤ_p[[η₁, η₂, ξ₁, ξ₂]]`. -/
noncomputable def iwasawaTwoProdMvPowerSeriesEquiv (p : ℕ) [Fact p.Prime] :
    completedGroupAlgebra ℤ_[p] (AbelianQuot p × AbelianQuot p) ≃ₐ[ℤ_[p]] SSeries p 2 :=
  (completedGroupAlgebra.domCongr ℤ_[p] (abelianQuotProdTopEquiv p)).trans (mvIwasawaAlgEquiv p 4)

theorem iwasawaTwoProdMvPowerSeriesEquiv_def (p : ℕ) [Fact p.Prime] :
    iwasawaTwoProdMvPowerSeriesEquiv p =
      (completedGroupAlgebra.domCongr ℤ_[p] (abelianQuotProdTopEquiv p)).trans
        (mvIwasawaAlgEquiv p 4) := rfl

@[simp]
theorem iwasawaTwoProdMvPowerSeriesEquiv_genX_fst (p : ℕ) [Fact p.Prime] :
    iwasawaTwoProdMvPowerSeriesEquiv p
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p)
        ((genX p : AbelianQuot p), 1)) = 1 + MvPowerSeries.X 0 := by
  have h : abelianQuotProdTopEquiv p ((genX p : AbelianQuot p), 1) =
      Multiplicative.ofAdd (Pi.single 0 1) := by
    refine Multiplicative.toAdd.injective (funext fun j ↦ ?_)
    change Sum.elim (abelianQuotTopEquiv p (genX p : AbelianQuot p)).toAdd
      (abelianQuotTopEquiv p 1).toAdd ((finSumFinEquiv (m := 2) (n := 2)).symm j) =
      Pi.single (M := fun _ : Fin 4 ↦ ℤ_[p]) 0 1 j
    rw [abelianQuotTopEquiv_genX, map_one, toAdd_ofAdd, toAdd_one]
    fin_cases j <;> rfl
  rw [iwasawaTwoProdMvPowerSeriesEquiv, AlgEquiv.trans_apply, completedGroupAlgebra.domCongr_of,
    h, mvIwasawaAlgEquiv_of_single]

@[simp]
theorem iwasawaTwoProdMvPowerSeriesEquiv_genY_fst (p : ℕ) [Fact p.Prime] :
    iwasawaTwoProdMvPowerSeriesEquiv p
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p)
        ((genY p : AbelianQuot p), 1)) = 1 + MvPowerSeries.X 1 := by
  have h : abelianQuotProdTopEquiv p ((genY p : AbelianQuot p), 1) =
      Multiplicative.ofAdd (Pi.single 1 1) := by
    refine Multiplicative.toAdd.injective (funext fun j ↦ ?_)
    change Sum.elim (abelianQuotTopEquiv p (genY p : AbelianQuot p)).toAdd
      (abelianQuotTopEquiv p 1).toAdd ((finSumFinEquiv (m := 2) (n := 2)).symm j) =
      Pi.single (M := fun _ : Fin 4 ↦ ℤ_[p]) 1 1 j
    rw [abelianQuotTopEquiv_genY, map_one, toAdd_ofAdd, toAdd_one]
    fin_cases j <;> rfl
  rw [iwasawaTwoProdMvPowerSeriesEquiv, AlgEquiv.trans_apply, completedGroupAlgebra.domCongr_of,
    h, mvIwasawaAlgEquiv_of_single]

@[simp]
theorem iwasawaTwoProdMvPowerSeriesEquiv_genX_snd (p : ℕ) [Fact p.Prime] :
    iwasawaTwoProdMvPowerSeriesEquiv p
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p)
        (1, (genX p : AbelianQuot p))) = 1 + MvPowerSeries.X 2 := by
  have h : abelianQuotProdTopEquiv p (1, (genX p : AbelianQuot p)) =
      Multiplicative.ofAdd (Pi.single 2 1) := by
    refine Multiplicative.toAdd.injective (funext fun j ↦ ?_)
    change Sum.elim (abelianQuotTopEquiv p 1).toAdd
      (abelianQuotTopEquiv p (genX p : AbelianQuot p)).toAdd
      ((finSumFinEquiv (m := 2) (n := 2)).symm j) =
      Pi.single (M := fun _ : Fin 4 ↦ ℤ_[p]) 2 1 j
    rw [abelianQuotTopEquiv_genX, map_one, toAdd_ofAdd, toAdd_one]
    fin_cases j <;> rfl
  rw [iwasawaTwoProdMvPowerSeriesEquiv, AlgEquiv.trans_apply, completedGroupAlgebra.domCongr_of,
    h, mvIwasawaAlgEquiv_of_single]

@[simp]
theorem iwasawaTwoProdMvPowerSeriesEquiv_genY_snd (p : ℕ) [Fact p.Prime] :
    iwasawaTwoProdMvPowerSeriesEquiv p
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p)
        (1, (genY p : AbelianQuot p))) = 1 + MvPowerSeries.X 3 := by
  have h : abelianQuotProdTopEquiv p (1, (genY p : AbelianQuot p)) =
      Multiplicative.ofAdd (Pi.single 3 1) := by
    refine Multiplicative.toAdd.injective (funext fun j ↦ ?_)
    change Sum.elim (abelianQuotTopEquiv p 1).toAdd
      (abelianQuotTopEquiv p (genY p : AbelianQuot p)).toAdd
      ((finSumFinEquiv (m := 2) (n := 2)).symm j) =
      Pi.single (M := fun _ : Fin 4 ↦ ℤ_[p]) 3 1 j
    rw [abelianQuotTopEquiv_genY, map_one, toAdd_ofAdd, toAdd_one]
    fin_cases j <;> rfl
  rw [iwasawaTwoProdMvPowerSeriesEquiv, AlgEquiv.trans_apply, completedGroupAlgebra.domCongr_of,
    h, mvIwasawaAlgEquiv_of_single]

/-! ### 5. Rank-2 Intersection
$R(1 - \gamma) \cap (R\tau + R\zeta) = (R\tau + R\zeta)(1 - \gamma)$ -/

/-- The transposition `0 ↔ 1` on `Fin 2`. -/
def sigmaTwo : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem sigmaTwo_involutive (j : Fin 2) : sigmaTwo (sigmaTwo j) = j := Equiv.swap_apply_self 0 1 j

/-- The element `τ = y₁ y₂ - 1 = η₁ + η₂ + η₁ η₂` in `SSeries p 2` (`Fin 4`). -/
noncomputable def tauElem (p : ℕ) [Fact p.Prime] : SSeries p 2 :=
  MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1

theorem tauElem_def (p : ℕ) [Fact p.Prime] :
    tauElem p = MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1 := rfl

private def blockSwap : Equiv.Perm (Fin 4) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin 2) (Fin 2))).trans finSumFinEquiv

private lemma blockSwap_involutive (i : Fin 4) : blockSwap (blockSwap i) = i := by
  fin_cases i <;> decide

private lemma blockSwap_comm_gammaSwap (i : Fin 4) :
    blockSwap (gammaSwap sigmaTwo i) = gammaSwap sigmaTwo (blockSwap i) := by
  fin_cases i <;> decide

private lemma renameEquiv_apply_eq {R : Type*} [CommRing R] {σ τ : Type*}
    (e : σ ≃ τ) (f : MvPowerSeries σ R) :
    MvPowerSeries.renameEquiv R e f = MvPowerSeries.rename e f := rfl

private noncomputable def blockSwapEquiv (p : ℕ) [Fact p.Prime] :
    SSeries p 2 ≃ₐ[ℤ_[p]] SSeries p 2 :=
  MvPowerSeries.renameEquiv ℤ_[p] blockSwap

private lemma blockSwapEquiv_tauElem (p : ℕ) [Fact p.Prime] :
    blockSwapEquiv p (tauElem p) = zetaElem p 2 := by
  have h0 : blockSwap 0 = 2 := by decide
  have h1 : blockSwap 1 = 3 := by decide
  dsimp only [blockSwapEquiv, tauElem]
  rw [zetaElem_def, varXi1_def, varXi2_def, map_add, map_add, map_mul,
    renameEquiv_apply_eq, renameEquiv_apply_eq,
    MvPowerSeries.rename_X, MvPowerSeries.rename_X, h0, h1]; rfl

private lemma blockSwapEquiv_skew (p : ℕ) [Fact p.Prime] (f : SSeries p 2) :
    blockSwapEquiv p (skew sigmaTwo f) = skew sigmaTwo (blockSwapEquiv p f) := by
  simp only [blockSwapEquiv, skew_def, gammaAlgEquiv_def, map_sub,
    renameEquiv_apply_eq, MvPowerSeries.rename_rename,
    show blockSwap ∘ gammaSwap sigmaTwo = gammaSwap sigmaTwo ∘ blockSwap from
      funext blockSwap_comm_gammaSwap]

/-- Symmetric companion to `skewSym_inter_zeta` for `τ = η₁ + η₂ + η₁ η₂` in `SSeries p 2`. -/
theorem skewSym_inter_tau {p : ℕ} [Fact p.Prime] {a b : SSeries p 2}
    (h : skew sigmaTwo a = b * tauElem p) : ∃ c : SSeries p 2, b = skew sigmaTwo c := by
  have h1 := congrArg (blockSwapEquiv p) h
  rw [blockSwapEquiv_skew, map_mul, blockSwapEquiv_tauElem] at h1
  obtain ⟨c0, hc0⟩ := skewSym_inter_zeta sigmaTwo_involutive h1
  have h2 := congrArg (blockSwapEquiv p) hc0
  rw [blockSwapEquiv_skew] at h2
  simp only [blockSwapEquiv, renameEquiv_apply_eq] at h2 ⊢
  rw [rename_involutive_apply blockSwap_involutive] at h2
  exact ⟨MvPowerSeries.renameEquiv ℤ_[p] blockSwap c0, h2⟩

private noncomputable def quotTauFam (p : ℕ) [Fact p.Prime] : Fin 4 → SSeries p 1
  | 0 => MvPowerSeries.X (0 : Fin 3)
  | 1 => -MvPowerSeries.X (0 : Fin 3) * invOneAddVar (0 : Fin 3)
  | 2 => MvPowerSeries.X (1 : Fin 3)
  | 3 => MvPowerSeries.X (2 : Fin 3)

private lemma constCoeff_quotTauFam (p : ℕ) [Fact p.Prime] (i : Fin 4) :
    MvPowerSeries.constantCoeff (quotTauFam p i) = 0 := by
  fin_cases i <;> simp [quotTauFam, map_mul, map_neg, MvPowerSeries.constantCoeff_X]

private lemma hasSubst_quotTauFam (p : ℕ) [Fact p.Prime] : MvPowerSeries.HasSubst (quotTauFam p) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (constCoeff_quotTauFam p)

private noncomputable def quotTauHom (p : ℕ) [Fact p.Prime] : SSeries p 2 →ₐ[ℤ_[p]] SSeries p 1 :=
  MvPowerSeries.substAlgHom (hasSubst_quotTauFam p)

private lemma quotTauHom_tauElem (p : ℕ) [Fact p.Prime] : quotTauHom p (tauElem p) = 0 := by
  simp only [quotTauHom, tauElem, map_add, map_mul, MvPowerSeries.substAlgHom_X, quotTauFam]
  have hfact : MvPowerSeries.X (0 : Fin 3) +
      -MvPowerSeries.X (0 : Fin 3) * invOneAddVar (0 : Fin 3) +
      MvPowerSeries.X (0 : Fin 3) * (-MvPowerSeries.X (0 : Fin 3) * invOneAddVar (0 : Fin 3)) =
      MvPowerSeries.X (0 : Fin 3) -
        (((1 : SSeries p 1) + MvPowerSeries.X (0 : Fin 3)) * invOneAddVar (0 : Fin 3)) *
          MvPowerSeries.X (0 : Fin 3) := by ring
  rw [hfact, one_add_X_mul_invOneAddVar]; ring

private lemma quotTauHom_zetaElem (p : ℕ) [Fact p.Prime] :
    quotTauHom p (zetaElem p 2) = zetaElem p 1 := by
  simp only [quotTauHom, zetaElem_def, varXi1_def, varXi2_def,
    map_add, map_mul, MvPowerSeries.substAlgHom_X, quotTauFam]; rfl

private noncomputable def liftTauHom (p : ℕ) [Fact p.Prime] : SSeries p 1 →ₐ[ℤ_[p]] SSeries p 2 :=
  MvPowerSeries.rename (R := ℤ_[p]) (![0, 2, 3] : Fin 3 → Fin 4)

private lemma quotTauHom_comp_liftTauHom (p : ℕ) [Fact p.Prime] (f : SSeries p 1) :
    quotTauHom p (liftTauHom p f) = f := by
  have hr : MvPowerSeries.HasSubst
      ((MvPowerSeries.X (R := ℤ_[p]) : Fin 4 → SSeries p 2) ∘ (![0, 2, 3] : Fin 3 → Fin 4)) :=
    MvPowerSeries.HasSubst.X_comp _
  simp only [quotTauHom, liftTauHom, MvPowerSeries.substAlgHom_apply, MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply hr (hasSubst_quotTauFam p)]
  have hfam : (fun s : Fin 3 ↦ MvPowerSeries.subst (quotTauFam p)
      (((MvPowerSeries.X (R := ℤ_[p]) : Fin 4 → SSeries p 2) ∘ (![0, 2, 3] : Fin 3 → Fin 4)) s)) =
      MvPowerSeries.X := by
    funext s; fin_cases s <;>
      simp [Function.comp_apply, MvPowerSeries.subst_X (R := ℤ_[p]) (hasSubst_quotTauFam p),
        quotTauFam]
  rw [hfam, MvPowerSeries.subst_self, id_eq]

private lemma ker_quotTauHom_eq_span (p : ℕ) [Fact p.Prime] :
    RingHom.ker (quotTauHom p) = Ideal.span {tauElem p} := by
  let emb : Fin 3 ↪ Fin 4 := ⟨![0, 2, 3], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  let φ01 := coordChangeEquiv (R := ℤ_[p]) (0 : Fin 4) (1 : Fin 4) (by decide)
  let killFam : Fin 4 → SSeries p 1
    | 0 => MvPowerSeries.X 0 | 1 => 0 | 2 => MvPowerSeries.X 1 | 3 => MvPowerSeries.X 2
  have hkillFam : MvPowerSeries.HasSubst killFam :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
      fin_cases i <;> simp [killFam, MvPowerSeries.constantCoeff_X]
  let killHom : SSeries p 2 →ₐ[ℤ_[p]] SSeries p 1 := MvPowerSeries.substAlgHom hkillFam
  have hcomp : (quotTauHom p).comp φ01.toAlgHom = killHom := by
    apply AlgHom.ext fun f ↦ ?_
    have hfwd : MvPowerSeries.HasSubst (fun j : Fin 4 ↦
        if j = 1 then MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1
        else (MvPowerSeries.X j : SSeries p 2)) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
        split_ifs <;> simp [map_add, map_mul, MvPowerSeries.constantCoeff_X]
    simp only [quotTauHom, killHom, φ01, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
      Function.comp_apply, coordChangeEquiv_def, MvPowerSeries.substAlgHom_apply,
      MvPowerSeries.subst_comp_subst_apply hfwd (hasSubst_quotTauFam p)]
    congr 1; funext i; fin_cases i
    · simp [MvPowerSeries.subst_X (R := ℤ_[p]) (hasSubst_quotTauFam p), quotTauFam, killFam]
    · simp only [Fin.reduceFinMk, ↓reduceIte, MvPowerSeries.subst_add (hasSubst_quotTauFam p),
        MvPowerSeries.subst_mul (hasSubst_quotTauFam p),
        MvPowerSeries.subst_X (R := ℤ_[p]) (hasSubst_quotTauFam p), quotTauFam, killFam]
      have hfact : MvPowerSeries.X (0 : Fin 3) +
          -MvPowerSeries.X (0 : Fin 3) * invOneAddVar (0 : Fin 3) +
          MvPowerSeries.X (0 : Fin 3) * (-MvPowerSeries.X (0 : Fin 3) * invOneAddVar (0 : Fin 3)) =
          MvPowerSeries.X (0 : Fin 3) -
            (((1 : SSeries p 1) + MvPowerSeries.X (0 : Fin 3)) * invOneAddVar (0 : Fin 3)) *
              MvPowerSeries.X (0 : Fin 3) := by ring
      rw [hfact, one_add_X_mul_invOneAddVar]; ring
    · simp [MvPowerSeries.subst_X (R := ℤ_[p]) (hasSubst_quotTauFam p), quotTauFam, killFam]
    · simp [MvPowerSeries.subst_X (R := ℤ_[p]) (hasSubst_quotTauFam p), quotTauFam, killFam]
  ext f; rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change quotTauHom p f = 0 ↔ tauElem p ∣ f
  have hphi_tau : φ01 (MvPowerSeries.X 1) = tauElem p := by simp [φ01, tauElem]
  have hdiv_iff : tauElem p ∣ f ↔ MvPowerSeries.X (1 : Fin 4) ∣ φ01.symm f := by
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨φ01.symm g, by rw [hg, ← hphi_tau]; simp⟩, fun ⟨g, hg⟩ ↦ ?_⟩
    have hg' := congrArg φ01 hg
    simp only [map_mul, hphi_tau, AlgEquiv.apply_symm_apply] at hg'; exact ⟨φ01 g, hg'⟩
  rw [hdiv_iff]
  have hf : quotTauHom p f = ((quotTauHom p).comp φ01.toAlgHom) (φ01.symm f) := by simp
  rw [hf, hcomp]
  have hkill_emb : ∀ k : Fin 3, killFam (emb k) = MvPowerSeries.X k := fun k ↦ by
    fin_cases k <;> rfl
  have hemb_ne1 : ∀ k : Fin 3, emb k ≠ 1 := fun k ↦ by fin_cases k <;> decide
  constructor
  · intro hk
    refine ⟨divVar 1 (φ01.symm f), ?_⟩
    have hsplit := divVar_mul_X_add_zeroVarHom (1 : Fin 4) (φ01.symm f)
    have hz : zeroVarHom (1 : Fin 4) (φ01.symm f) = 0 := by
      refine MvPowerSeries.ext fun d ↦ ?_; rw [coeff_zeroVarHom]; split_ifs with hd1
      · let proj (x : Fin 4 →₀ ℕ) : Fin 3 →₀ ℕ :=
          Finsupp.onFinset Finset.univ (fun k ↦ x (emb k)) (fun _ _ ↦ Finset.mem_univ _)
        have hemb_proj : ∀ x : Fin 4 →₀ ℕ, x 1 = 0 → Finsupp.embDomain emb (proj x) = x := by
          intro x hx1; refine Finsupp.ext fun j ↦ ?_; fin_cases j
          · exact Finsupp.embDomain_apply_self emb (proj x) 0
          · change Finsupp.embDomain emb (proj x) 1 = x 1
            rw [hx1]; exact Finsupp.embDomain_of_notMem_range emb (proj x) 1
              (by rintro ⟨k, hk1⟩; exact hemb_ne1 k hk1)
          · exact Finsupp.embDomain_apply_self emb (proj x) 1
          · exact Finsupp.embDomain_apply_self emb (proj x) 2
        have hcd := MvPowerSeries.ext_iff.mp hk (proj d)
        rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst hkillFam,
          MvPowerSeries.coeff_zero] at hcd
        have hterm : ∀ e : Fin 4 →₀ ℕ,
            MvPowerSeries.coeff (proj d) (e.prod fun s n ↦ killFam s ^ n) =
              if e = d then 1 else 0 := fun e ↦ by
          by_cases he1 : e 1 = 0
          · rw [(hemb_proj e he1).symm, Finsupp.prod_embDomain]; simp_rw [hkill_emb]
            rw [← MvPowerSeries.monomial_one_eq, MvPowerSeries.coeff_monomial]
            by_cases h : proj d = proj e
            · rw [ite_eq_left h, ite_eq_left (by rw [← h, hemb_proj d hd1])]
            · rw [ite_eq_right h, ite_eq_right (fun h2 ↦
                h (Finsupp.embDomain_inj.mp (h2.trans (hemb_proj d hd1).symm)).symm)]
          · have hzero : (e.prod fun s n ↦ killFam s ^ n) = 0 :=
              Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr he1)
                (by simp [killFam, zero_pow he1])
            rw [hzero, map_zero, ite_eq_right]; rintro rfl; exact he1 hd1
        simp_rw [hterm] at hcd; rw [finsum_eq_single _ d] at hcd
        · simpa using hcd
        · intro e he; simp [he]
      · rfl
    rw [hz, add_zero, mul_comm] at hsplit; exact hsplit.symm
  · rintro ⟨g, hg⟩
    rw [hg, map_mul]
    have hk1 : killHom (MvPowerSeries.X 1) = 0 := by
      rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X (R := ℤ_[p]) hkillFam]
    rw [hk1, zero_mul]

private noncomputable def gammaHInvFam (R : Type*) [CommRing R] : Fin 3 → MvPowerSeries (Fin 3) R
  | 0 => -MvPowerSeries.X 0 * invOneAddVar 0
  | 1 => MvPowerSeries.X 2
  | 2 => MvPowerSeries.X 1

private lemma constCoeff_gammaHInvFam (R : Type*) [CommRing R] (i : Fin 3) :
    MvPowerSeries.constantCoeff (gammaHInvFam R i) = 0 := by
  fin_cases i <;> simp [gammaHInvFam, map_mul, map_neg, MvPowerSeries.constantCoeff_X]

private lemma hasSubst_gammaHInvFam (R : Type*) [CommRing R] :
    MvPowerSeries.HasSubst (gammaHInvFam R) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (constCoeff_gammaHInvFam R)

private noncomputable def gammaHInvEquivGen (R : Type*) [CommRing R] :
    MvPowerSeries (Fin 3) R ≃ₐ[R] MvPowerSeries (Fin 3) R :=
  let hfam := hasSubst_gammaHInvFam R
  let subHom : MvPowerSeries (Fin 3) R →ₐ[R] MvPowerSeries (Fin 3) R :=
    MvPowerSeries.substAlgHom hfam
  have hinv : ∀ f : MvPowerSeries (Fin 3) R, subHom (subHom f) = f := fun f ↦ by
    simp only [subHom, MvPowerSeries.substAlgHom_apply,
      MvPowerSeries.subst_comp_subst_apply hfam hfam]
    have hff : (fun s : Fin 3 ↦ MvPowerSeries.subst (gammaHInvFam R) (gammaHInvFam R s)) =
        MvPowerSeries.X := by
      funext s; fin_cases s
      · dsimp only [Fin.zero_eta, gammaHInvFam]
        rw [← MvPowerSeries.substAlgHom_apply hfam]
        change subHom (-MvPowerSeries.X 0 * invOneAddVar 0) = MvPowerSeries.X 0
        rw [map_mul, map_neg, show subHom (MvPowerSeries.X 0) = gammaHInvFam R 0 from
          MvPowerSeries.substAlgHom_X hfam 0]
        have h1 := congrArg subHom (one_add_X_mul_invOneAddVar (A := R) (0 : Fin 3))
        rw [map_mul, map_add, map_one, show subHom (MvPowerSeries.X 0) = gammaHInvFam R 0 from
          MvPowerSeries.substAlgHom_X hfam 0] at h1
        simp only [gammaHInvFam] at h1
        have h1g : ((1 : MvPowerSeries (Fin 3) R) + MvPowerSeries.X 0) *
            ((1 : MvPowerSeries (Fin 3) R) + -MvPowerSeries.X 0 * invOneAddVar 0) = 1 := by
          have hfact : ((1 : MvPowerSeries (Fin 3) R) + MvPowerSeries.X 0) *
              ((1 : MvPowerSeries (Fin 3) R) + -MvPowerSeries.X 0 * invOneAddVar 0) =
              ((1 : MvPowerSeries (Fin 3) R) + MvPowerSeries.X 0) -
                (((1 : MvPowerSeries (Fin 3) R) + MvPowerSeries.X 0) * invOneAddVar 0) *
                  MvPowerSeries.X 0 := by ring
          rw [hfact, one_add_X_mul_invOneAddVar]; ring
        have hsubst_inv : subHom (invOneAddVar (0 : Fin 3)) =
            (1 : MvPowerSeries (Fin 3) R) + MvPowerSeries.X 0 := by
          calc subHom (invOneAddVar (0 : Fin 3))
              = (((1 : MvPowerSeries (Fin 3) R) + MvPowerSeries.X 0) *
                  ((1 : MvPowerSeries (Fin 3) R) + -MvPowerSeries.X 0 * invOneAddVar 0)) *
                  subHom (invOneAddVar (0 : Fin 3)) := by rw [h1g, one_mul]
            _ = ((1 : MvPowerSeries (Fin 3) R) + MvPowerSeries.X 0) *
                  (((1 : MvPowerSeries (Fin 3) R) + -MvPowerSeries.X 0 * invOneAddVar 0) *
                    subHom (invOneAddVar (0 : Fin 3))) := by rw [mul_assoc]
            _ = (1 : MvPowerSeries (Fin 3) R) + MvPowerSeries.X 0 := by rw [h1, mul_one]
        rw [hsubst_inv, gammaHInvFam]
        have hprod : -(-MvPowerSeries.X 0 * invOneAddVar 0) *
            ((1 : MvPowerSeries (Fin 3) R) + MvPowerSeries.X 0) =
            (invOneAddVar 0 * ((1 : MvPowerSeries (Fin 3) R) + MvPowerSeries.X 0)) *
              MvPowerSeries.X 0 := by ring
        rw [hprod, invOneAddVar_mul_one_add_X, one_mul]
      · change MvPowerSeries.subst (gammaHInvFam R) (MvPowerSeries.X 2) = MvPowerSeries.X 1
        rw [MvPowerSeries.subst_X (R := R) hfam]; rfl
      · change MvPowerSeries.subst (gammaHInvFam R) (MvPowerSeries.X 1) = MvPowerSeries.X 2
        rw [MvPowerSeries.subst_X (R := R) hfam]; rfl
    rw [hff, MvPowerSeries.subst_self, id_eq]
  AlgEquiv.ofAlgHom subHom subHom
    (AlgHom.ext fun f ↦ by simp [hinv]) (AlgHom.ext fun f ↦ by simp [hinv])

private lemma gammaHInvEquivGen_X {R : Type*} [CommRing R] (i : Fin 3) :
    gammaHInvEquivGen R (MvPowerSeries.X i) = gammaHInvFam R i := by
  dsimp only [gammaHInvEquivGen]
  rw [AlgEquiv.ofAlgHom_apply, MvPowerSeries.substAlgHom_X]

private lemma gammaHInvEquivGen_involutive {R : Type*} [CommRing R] (f : MvPowerSeries (Fin 3) R) :
    gammaHInvEquivGen R (gammaHInvEquivGen R f) = f := by
  have hsymm : (gammaHInvEquivGen R).symm = gammaHInvEquivGen R := rfl
  conv_lhs => rw [← hsymm]; exact AlgEquiv.symm_apply_apply _ _

private lemma toQSeries_gammaHInvEquivGen (p : ℕ) [Fact p.Prime] (x : SSeries p 1) :
    toQSeries p 1 (gammaHInvEquivGen ℤ_[p] x) = gammaHInvEquivGen ℚ_[p] (toQSeries p 1 x) := by
  have hinvQ : MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
      (invOneAddVar (A := ℤ_[p]) (0 : Fin 3)) = invOneAddVar (A := ℚ_[p]) (0 : Fin 3) := by
    have h1 := congrArg (MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p]))
      (one_add_X_mul_invOneAddVar (A := ℤ_[p]) (0 : Fin 3))
    rw [map_mul, map_add, map_one, MvPowerSeries.map_X] at h1
    calc MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (invOneAddVar (0 : Fin 3))
        = (invOneAddVar (0 : Fin 3) * ((1 : QSeries p 1) + MvPowerSeries.X 0)) *
            MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (invOneAddVar (0 : Fin 3)) := by
          rw [invOneAddVar_mul_one_add_X, one_mul]
      _ = invOneAddVar (0 : Fin 3) * (((1 : QSeries p 1) + MvPowerSeries.X 0) *
            MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (invOneAddVar (0 : Fin 3))) := by
          rw [mul_assoc]
      _ = invOneAddVar (0 : Fin 3) := by rw [h1, mul_one]
  simp only [toQSeries_def, gammaHInvEquivGen, AlgEquiv.ofAlgHom_apply,
    MvPowerSeries.substAlgHom_apply]
  rw [MvPowerSeries.map_subst (hasSubst_gammaHInvFam ℤ_[p]) x]
  congr 1; funext i; fin_cases i
  · simp [gammaHInvFam, map_mul, map_neg, MvPowerSeries.map_X, hinvQ]
  · simp [gammaHInvFam, MvPowerSeries.map_X]
  · simp [gammaHInvFam, MvPowerSeries.map_X]

private lemma quotTauHom_gammaAlgEquiv (p : ℕ) [Fact p.Prime] (f : SSeries p 2) :
    quotTauHom p (gammaAlgEquiv sigmaTwo f) = gammaHInvEquivGen ℤ_[p] (quotTauHom p f) := by
  let lhs : SSeries p 2 →ₐ[ℤ_[p]] SSeries p 1 :=
    (quotTauHom p).comp (gammaAlgEquiv sigmaTwo).toAlgHom
  let rhs : SSeries p 2 →ₐ[ℤ_[p]] SSeries p 1 :=
    (gammaHInvEquivGen ℤ_[p]).toAlgHom.comp (quotTauHom p)
  have hlhs : Continuous ⇑lhs :=
    (continuous_substAlgHom_of_constantCoeff_zero
      (hasSubst_quotTauFam p) (constCoeff_quotTauFam p)).comp (continuous_renameEquiv_fin _)
  have hrhs : Continuous ⇑rhs :=
    (continuous_substAlgHom_of_constantCoeff_zero
      (hasSubst_gammaHInvFam ℤ_[p]) (constCoeff_gammaHInvFam ℤ_[p])).comp
      (continuous_substAlgHom_of_constantCoeff_zero
        (hasSubst_quotTauFam p) (constCoeff_quotTauFam p))
  refine DFunLike.congr_fun (algHom_ext_of_continuous_X hlhs hrhs fun i ↦ ?_) f
  have hsubX := MvPowerSeries.subst_X (R := ℤ_[p]) (hasSubst_quotTauFam p)
  fin_cases i
  · have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
    rw [h0]; simp only [lhs, rhs, quotTauHom, gammaAlgEquiv_def, AlgHom.coe_comp,
      AlgEquiv.coe_toAlgHom, Function.comp_apply, renameEquiv_apply_eq, MvPowerSeries.rename_X,
      show gammaSwap sigmaTwo 0 = 1 by decide, MvPowerSeries.substAlgHom_apply, hsubX,
      quotTauFam, gammaHInvEquivGen_X 0, gammaHInvFam]
  · have h1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
    rw [h1]; simp only [lhs, rhs, quotTauHom, gammaAlgEquiv_def, AlgHom.coe_comp,
      AlgEquiv.coe_toAlgHom, Function.comp_apply, renameEquiv_apply_eq, MvPowerSeries.rename_X,
      show gammaSwap sigmaTwo 1 = 0 by decide, MvPowerSeries.substAlgHom_apply, hsubX, quotTauFam]
    have hX0 := gammaHInvEquivGen_X (R := ℤ_[p]) 0
    simp only [gammaHInvFam] at hX0
    rw [← hX0, gammaHInvEquivGen_involutive]
  · have h2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
    rw [h2]; simp only [lhs, rhs, quotTauHom, gammaAlgEquiv_def, AlgHom.coe_comp,
      AlgEquiv.coe_toAlgHom, Function.comp_apply, renameEquiv_apply_eq, MvPowerSeries.rename_X,
      show gammaSwap sigmaTwo 2 = 3 by decide, MvPowerSeries.substAlgHom_apply, hsubX,
      quotTauFam, gammaHInvEquivGen_X 1, gammaHInvFam]
  · have h3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
    rw [h3]; simp only [lhs, rhs, quotTauHom, gammaAlgEquiv_def, AlgHom.coe_comp,
      AlgEquiv.coe_toAlgHom, Function.comp_apply, renameEquiv_apply_eq, MvPowerSeries.rename_X,
      show gammaSwap sigmaTwo 3 = 2 by decide, MvPowerSeries.substAlgHom_apply, hsubX,
      quotTauFam, gammaHInvEquivGen_X 2, gammaHInvFam]

private lemma psi_gammaHInv (p : ℕ) [Fact p.Prime] (a : SSeries p 1) :
    psi p 1 (gammaHInvEquivGen ℤ_[p] a) = gammaHInvEquivGen ℚ_[p] (psi p 1 a) := by
  have h1 : ∀ x : SSeries p 1,
      gammaHInvEquivGen ℤ_[p] (psi1 p 1 x) = psi2 p 1 (gammaHInvEquivGen ℤ_[p] x) := fun x ↦ by
    let tau0 : SSeries p 1 →ₐ[ℤ_[p]] SSeries p 1 :=
      (MvPowerSeries.renameEquiv ℤ_[p] (swapLastPerm 1)).toAlgHom.comp
        (gammaHInvEquivGen ℤ_[p]).toAlgHom
    have hswap0 : swapLastPerm 1 0 = 0 := by decide
    have hswap1 : swapLastPerm 1 1 = 2 := by decide
    have hswap2 : swapLastPerm 1 2 = 1 := by decide
    have htau0_X0 : tau0 (MvPowerSeries.X 0) = -MvPowerSeries.X 0 * invOneAddVar 0 := by
      simp [tau0, gammaHInvEquivGen_X 0, gammaHInvFam, MvPowerSeries.rename_X, hswap0,
        invOneAddVar_fixed_of_map_X (i := (0 : Fin 3)) (MvPowerSeries.rename (swapLastPerm 1))
          (by simp [MvPowerSeries.rename_X, hswap0])]
    have htau0_X1 : tau0 (MvPowerSeries.X 1) = MvPowerSeries.X 1 := by
      simp [tau0, gammaHInvEquivGen_X 1, gammaHInvFam, MvPowerSeries.rename_X, hswap2]
    have htau0_X2 : tau0 (MvPowerSeries.X 2) = MvPowerSeries.X 2 := by
      simp [tau0, gammaHInvEquivGen_X 2, gammaHInvFam, MvPowerSeries.rename_X, hswap1]
    have hcont_tau0 : Continuous ⇑tau0 := (continuous_renameEquiv_fin _).comp
      (continuous_substAlgHom_of_constantCoeff_zero
        (hasSubst_gammaHInvFam ℤ_[p]) (constCoeff_gammaHInvFam ℤ_[p]))
    have htau0_psi1 : tau0 (psi1 p 1 x) = psi1 p 1 (tau0 x) := by
      refine endom_comm_psi1_of_fix tau0 hcont_tau0 htau0_X1 htau0_X2 (fun i hi ↦ ?_) x
      have h0_ne : (0 : Fin 3) ≠ idxX2 1 := by decide
      fin_cases i
      · have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
        rw [h0, htau0_X0]
        refine ⟨by rw [map_mul, map_neg, coordChangeEquiv_X_of_ne _ _ _ h0_ne];
                    exact congrArg (-MvPowerSeries.X (0 : Fin 3) * ·)
                      (invOneAddVar_fixed_of_map_X (R := ℤ_[p]) (i := (0 : Fin 3))
                        (coordChangeEquiv (R := ℤ_[p]) (idxX1 1) (idxX2 1)
                          (idxX1_ne_idxX2 1)).toAlgHom
                        (coordChangeEquiv_X_of_ne _ _ _ h0_ne)),
          by rw [map_mul, map_neg, coordChangeEquiv_symm_X_of_ne _ _ _ h0_ne];
             exact congrArg (-MvPowerSeries.X (0 : Fin 3) * ·)
               (invOneAddVar_fixed_of_map_X (R := ℤ_[p]) (i := (0 : Fin 3))
                 (coordChangeEquiv (R := ℤ_[p]) (idxX1 1) (idxX2 1)
                   (idxX1_ne_idxX2 1)).symm.toAlgHom
                 (coordChangeEquiv_symm_X_of_ne _ _ _ h0_ne)),
          by rw [map_mul, map_neg, zeroVarHom_X_of_ne h0_ne];
             exact congrArg (-MvPowerSeries.X (0 : Fin 3) * ·)
               (invOneAddVar_fixed_of_map_X (R := ℤ_[p]) (i := (0 : Fin 3))
                 (zeroVarHom (R := ℤ_[p]) (idxX2 1)) (zeroVarHom_X_of_ne h0_ne))⟩
      · have h1' : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
        have h1_ne : (1 : Fin 3) ≠ idxX2 1 := by decide
        have h1_eq : (1 : Fin 3) = idxX1 1 := rfl
        rw [h1', htau0_X1]
        exact ⟨coordChangeEquiv_X_of_ne _ _ _ h1_ne, coordChangeEquiv_symm_X_of_ne _ _ _ h1_ne,
          zeroVarHom_X_of_ne h1_ne⟩
      · exact absurd rfl hi
    have hgoal := congrArg (MvPowerSeries.renameEquiv ℤ_[p] (swapLastPerm 1)) htau0_psi1
    simp only [psi2_def, tau0, LinearMap.coe_comp, LinearEquiv.coe_coe,
      AlgEquiv.toLinearEquiv_apply, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
      renameEquiv_swapLastPerm_involutive] at hgoal ⊢; exact hgoal
  have h2 : ∀ x : SSeries p 1,
      gammaHInvEquivGen ℤ_[p] (psi2 p 1 x) = psi1 p 1 (gammaHInvEquivGen ℤ_[p] x) := fun x ↦ by
    have h := congrArg (gammaHInvEquivGen ℤ_[p]) (h1 (gammaHInvEquivGen ℤ_[p] x))
    rw [gammaHInvEquivGen_involutive, gammaHInvEquivGen_involutive] at h; exact h.symm
  change (2 : ℚ_[p])⁻¹ • (toQSeries p 1 (psi1 p 1 (gammaHInvEquivGen ℤ_[p] a)) +
    toQSeries p 1 (psi2 p 1 (gammaHInvEquivGen ℤ_[p] a))) =
    gammaHInvEquivGen ℚ_[p]
      ((2 : ℚ_[p])⁻¹ • (toQSeries p 1 (psi1 p 1 a) + toQSeries p 1 (psi2 p 1 a)))
  simp only [map_smul, map_add, ← toQSeries_gammaHInvEquivGen, h1, h2, add_comm]

private lemma exists_skew_gammaHInv (p : ℕ) [Fact p.Prime] {b : SSeries p 1}
    (hb : gammaHInvEquivGen ℤ_[p] b = -b) :
    ∃ c : SSeries p 1, b = c - gammaHInvEquivGen ℤ_[p] c := by
  classical
  let invΓ₁ : Multiplicative (Fin 3 → ℤ_[p]) ≃ₜ* Multiplicative (Fin 3 → ℤ_[p]) :=
    { toFun g := Multiplicative.ofAdd ![-g.toAdd 0, g.toAdd 2, g.toAdd 1]
      invFun g := Multiplicative.ofAdd ![-g.toAdd 0, g.toAdd 2, g.toAdd 1]
      left_inv g := by
        refine Multiplicative.toAdd.injective (funext fun i ↦ ?_); fin_cases i <;> simp
      right_inv g := by
        refine Multiplicative.toAdd.injective (funext fun i ↦ ?_); fin_cases i <;> simp
      map_mul' a b := by
        refine Multiplicative.toAdd.injective (funext fun i ↦ ?_)
        simp only [toAdd_ofAdd, toAdd_mul, Pi.add_apply]; fin_cases i <;> simp; ring
      continuous_toFun := continuous_ofAdd.comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact ((continuous_apply 0).comp continuous_toAdd).neg
        · exact (continuous_apply 2).comp continuous_toAdd
        · exact (continuous_apply 1).comp continuous_toAdd)
      continuous_invFun := continuous_ofAdd.comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact ((continuous_apply 0).comp continuous_toAdd).neg
        · exact (continuous_apply 2).comp continuous_toAdd
        · exact (continuous_apply 1).comp continuous_toAdd) }
  let g_alg : SSeries p 1 ≃ₐ[ℤ_[p]] SSeries p 1 :=
    (mvIwasawaAlgEquiv p 3).symm.trans
      ((completedGroupAlgebra.domCongr ℤ_[p] invΓ₁).trans (mvIwasawaAlgEquiv p 3))
  have hg_eq : g_alg = gammaHInvEquivGen ℤ_[p] := by
    apply AlgEquiv.ext fun f ↦ ?_
    have hc1 : Continuous (mvIwasawaAlgEquiv p 3).symm := continuous_mvIwasawaAlgEquiv_symm p 3
    have hc2 : Continuous (mvIwasawaAlgEquiv p 3) := by
      have : CompactSpace (SSeries p 1) := inferInstanceAs (CompactSpace ((Fin 3 →₀ ℕ) → ℤ_[p]))
      exact (Continuous.homeoOfEquivCompactToT2 (f := (mvIwasawaAlgEquiv p 3).symm.toEquiv)
        hc1).symm.continuous
    have hc3 : Continuous (completedGroupAlgebra.domCongr ℤ_[p] invΓ₁) := by
      rw [completedGroupAlgebra.coe_domCongr]
      exact completedGroupAlgebra.continuous_map ℤ_[p]
        (invΓ₁ : Multiplicative (Fin 3 → ℤ_[p]) →* Multiplicative (Fin 3 → ℤ_[p]))
        (map_continuous invΓ₁)
    refine DFunLike.congr_fun (algHom_ext_of_continuous_X
      (g₁ := g_alg.toAlgHom) (g₂ := (gammaHInvEquivGen ℤ_[p]).toAlgHom)
      (hc2.comp (hc3.comp hc1))
      (continuous_substAlgHom_of_constantCoeff_zero
        (hasSubst_gammaHInvFam ℤ_[p]) (constCoeff_gammaHInvFam ℤ_[p])) fun i ↦ ?_) f
    fin_cases i
    · have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
      dsimp only; rw [h0]
      have hinv0 : invΓ₁ (Multiplicative.ofAdd (Pi.single 0 1)) =
          (Multiplicative.ofAdd (Pi.single 0 1))⁻¹ := by
        refine Multiplicative.toAdd.injective (funext fun j ↦ ?_); fin_cases j <;> simp [invΓ₁]
      have hmul0 : ((1 : SSeries p 1) + MvPowerSeries.X (0 : Fin 3)) *
          mvIwasawaAlgEquiv p 3 (completedGroupAlgebra.of ℤ_[p] (Multiplicative (Fin 3 → ℤ_[p]))
            (Multiplicative.ofAdd (Pi.single 0 1))⁻¹) = 1 := by
        rw [← mvIwasawaAlgEquiv_of_single p 3 0, ← map_mul, ← map_mul, mul_inv_cancel,
          map_one, map_one]
      have heq_inv0 : mvIwasawaAlgEquiv p 3
          (completedGroupAlgebra.of ℤ_[p] (Multiplicative (Fin 3 → ℤ_[p]))
            (Multiplicative.ofAdd (Pi.single 0 1))⁻¹) = invOneAddVar (0 : Fin 3) := by
        calc mvIwasawaAlgEquiv p 3
              (completedGroupAlgebra.of ℤ_[p] (Multiplicative (Fin 3 → ℤ_[p]))
                (Multiplicative.ofAdd (Pi.single 0 1))⁻¹)
            = (invOneAddVar (0 : Fin 3) * ((1 : SSeries p 1) + MvPowerSeries.X 0)) *
                mvIwasawaAlgEquiv p 3
                  (completedGroupAlgebra.of ℤ_[p] (Multiplicative (Fin 3 → ℤ_[p]))
                    (Multiplicative.ofAdd (Pi.single 0 1))⁻¹) := by
              rw [invOneAddVar_mul_one_add_X, one_mul]
          _ = invOneAddVar (0 : Fin 3) * (((1 : SSeries p 1) + MvPowerSeries.X 0) *
                mvIwasawaAlgEquiv p 3
                  (completedGroupAlgebra.of ℤ_[p] (Multiplicative (Fin 3 → ℤ_[p]))
                    (Multiplicative.ofAdd (Pi.single 0 1))⁻¹)) := by rw [mul_assoc]
          _ = invOneAddVar (0 : Fin 3) := by rw [hmul0, mul_one]
      have hlhs0 : g_alg (MvPowerSeries.X 0) = -1 + invOneAddVar (0 : Fin 3) := by
        simp only [g_alg, AlgEquiv.trans_apply, mvIwasawaAlgEquiv_symm_X, map_sub, map_one,
          completedGroupAlgebra.domCongr_of, hinv0, heq_inv0]; ring
      simp only [AlgEquiv.coe_toAlgHom, hlhs0]; rw [gammaHInvEquivGen_X]
      simp only [gammaHInvFam]
      linear_combination one_add_X_mul_invOneAddVar (A := ℤ_[p]) (0 : Fin 3)
    · have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
      dsimp only; rw [h1]
      have hinv1 : invΓ₁ (Multiplicative.ofAdd (Pi.single 1 1)) =
          Multiplicative.ofAdd (Pi.single 2 1) := by
        refine Multiplicative.toAdd.injective (funext fun j ↦ ?_); fin_cases j <;> simp [invΓ₁]
      simp [g_alg, hinv1, gammaHInvEquivGen_X, gammaHInvFam]
    · have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
      dsimp only; rw [h2]
      have hinv2 : invΓ₁ (Multiplicative.ofAdd (Pi.single 2 1)) =
          Multiplicative.ofAdd (Pi.single 1 1) := by
        refine Multiplicative.toAdd.injective (funext fun j ↦ ?_); fin_cases j <;> simp [invΓ₁]
      simp [g_alg, hinv2, gammaHInvEquivGen_X, gammaHInvFam]
  let b' : completedGroupAlgebra ℤ_[p] (Multiplicative (Fin 3 → ℤ_[p])) :=
    (mvIwasawaAlgEquiv p 3).symm b
  have hb' : completedGroupAlgebra.domCongr ℤ_[p] invΓ₁ b' = -b' := by
    have h1 := congrArg (mvIwasawaAlgEquiv p 3).symm hb
    rw [← hg_eq] at h1; simpa [g_alg, b'] using h1
  let C : OpenNormalSubgroup (Multiplicative (Fin 3 → ℤ_[p])) →
      Set (completedGroupAlgebra ℤ_[p] (Multiplicative (Fin 3 → ℤ_[p]))) := fun U ↦
    {c | completedGroupAlgebra.proj ℤ_[p] _ U (c - completedGroupAlgebra.domCongr ℤ_[p] invΓ₁ c) =
      completedGroupAlgebra.proj ℤ_[p] _ U b'}
  have hclosed : ∀ U, IsClosed (C U) := fun U ↦ by
    have hcont_c : Continuous
        (fun c : completedGroupAlgebra ℤ_[p] (Multiplicative (Fin 3 → ℤ_[p])) ↦
          c - completedGroupAlgebra.domCongr ℤ_[p] invΓ₁ c) := by
      rw [completedGroupAlgebra.coe_domCongr]
      exact continuous_id.sub (completedGroupAlgebra.continuous_map ℤ_[p]
        (invΓ₁ : Multiplicative (Fin 3 → ℤ_[p]) →* Multiplicative (Fin 3 → ℤ_[p]))
        (map_continuous invΓ₁))
    have heq : C U = ⋂ g, {c | (completedGroupAlgebra.proj ℤ_[p] _ U
        (c - completedGroupAlgebra.domCongr ℤ_[p] invΓ₁ c)).coeff g =
        (completedGroupAlgebra.proj ℤ_[p] _ U b').coeff g} := by
      ext c
      simp only [C, Set.mem_iInter, ← MonoidAlgebra.coeff_inj, Finsupp.ext_iff]; exact Iff.rfl
    rw [heq]
    exact isClosed_iInter fun g ↦
      isClosed_eq ((completedGroupAlgebra.continuous_coeff_proj ℤ_[p] _ U g).comp hcont_c)
        continuous_const
  have hne : ∀ U, (C U).Nonempty := fun U ↦ by
    let W := U ⊓ U.comap
      (invΓ₁ : Multiplicative (Fin 3 → ℤ_[p]) →* Multiplicative (Fin 3 → ℤ_[p]))
      (map_continuous invΓ₁)
    have hW_inv : W.toSubgroup ≤ W.toSubgroup.comap
        (invΓ₁ : Multiplicative (Fin 3 → ℤ_[p]) →* Multiplicative (Fin 3 → ℤ_[p])) :=
      fun x hx ↦ by
        rw [OpenNormalSubgroup.toSubgroup_inf, Subgroup.mem_inf] at hx
        rw [Subgroup.mem_comap, OpenNormalSubgroup.toSubgroup_inf, Subgroup.mem_inf]
        refine ⟨hx.2, ?_⟩
        have hinv_x : invΓ₁ (invΓ₁ x) = x := invΓ₁.left_inv x
        change invΓ₁ (invΓ₁ x) ∈ U.toSubgroup; rw [hinv_x]; exact hx.1
    let τ_W : Equiv.Perm (Multiplicative (Fin 3 → ℤ_[p]) ⧸ W.toSubgroup) :=
      { toFun := QuotientGroup.map W.toSubgroup W.toSubgroup (invΓ₁ : _ →* _) hW_inv
        invFun := QuotientGroup.map W.toSubgroup W.toSubgroup (invΓ₁ : _ →* _) hW_inv
        left_inv q := by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          rw [QuotientGroup.map_mk, QuotientGroup.map_mk]
          exact congrArg (QuotientGroup.mk' W.toSubgroup) (invΓ₁.left_inv x)
        right_inv q := by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          rw [QuotientGroup.map_mk, QuotientGroup.map_mk]
          exact congrArg (QuotientGroup.mk' W.toSubgroup) (invΓ₁.left_inv x) }
    have hτ_inv : ∀ q, τ_W (τ_W q) = q := τ_W.left_inv
    let w := completedGroupAlgebra.proj ℤ_[p] _ W b'
    have hw_neg : MonoidAlgebra.mapDomain τ_W w = -w := by
      have h1 := congrArg (completedGroupAlgebra.proj ℤ_[p] _ W) hb'
      rwa [completedGroupAlgebra.coe_domCongr,
        completedGroupAlgebra.proj_map_of_le ℤ_[p] (invΓ₁ : _ →* _) (map_continuous invΓ₁)
          W W hW_inv, map_neg] at h1
    let lo : LinearOrder (Multiplicative (Fin 3 → ℤ_[p]) ⧸ W.toSubgroup) :=
      WellOrderingRel.isWellOrder.linearOrder
    let c_W : MonoidAlgebra ℤ_[p] (Multiplicative (Fin 3 → ℤ_[p]) ⧸ W.toSubgroup) :=
      MonoidAlgebra.ofCoeff
        (Finsupp.equivFunOnFinite.symm fun q ↦ if lo.lt q (τ_W q) then w.coeff q else 0)
    have hc_W : c_W - MonoidAlgebra.mapDomain τ_W c_W = w := by
      refine MonoidAlgebra.coeff_injective (Finsupp.ext fun q ↦ ?_)
      rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_mapDomain,
        Finsupp.mapDomain_equiv_apply]
      change (if lo.lt q (τ_W q) then w.coeff q else 0) -
        (if lo.lt (τ_W q) (τ_W (τ_W q)) then w.coeff (τ_W q) else 0) = w.coeff q
      have hwq : w.coeff (τ_W q) = -w.coeff q := by
        have h2 := Finsupp.ext_iff.mp (MonoidAlgebra.ext_iff.mp hw_neg) (τ_W q)
        rw [MonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_equiv_apply,
          Equiv.symm_apply_apply, MonoidAlgebra.coeff_neg, Finsupp.neg_apply] at h2
        exact neg_eq_iff_eq_neg.mp h2.symm
      rcases @lt_trichotomy _ lo q (τ_W q) with hlt | heq | hgt
      · have hnot : ¬ lo.lt (τ_W q) (τ_W (τ_W q)) := by
          rw [hτ_inv]; exact @lt_asymm _ lo.toPreorder _ _ hlt
        rw [ite_eq_left hlt, ite_eq_right hnot, sub_zero]
      · have hnot : ¬ lo.lt q (τ_W q) := by rw [← heq]; exact @lt_irrefl _ lo.toPreorder q
        have hw0 : w.coeff q = 0 := by
          have h2 := hwq; rw [← heq] at h2
          have hmul : (2 : ℤ_[p]) * w.coeff q = 0 := by
            rw [two_mul]; nth_rw 2 [h2]; exact add_neg_cancel _
          exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
        rw [ite_eq_right hnot, ← heq, ite_eq_right hnot, sub_self, hw0]
      · have hnot : ¬ lo.lt q (τ_W q) := @lt_asymm _ lo.toPreorder _ _ hgt
        have hgt' : lo.lt (τ_W q) (τ_W (τ_W q)) := by rwa [hτ_inv]
        rw [ite_eq_right hnot, ite_eq_left hgt', zero_sub, hwq, neg_neg]
    obtain ⟨c, hc⟩ := completedGroupAlgebra.proj_surjective ℤ_[p] _ W c_W
    refine ⟨c, ?_⟩
    change completedGroupAlgebra.proj ℤ_[p] _ U
      (c - completedGroupAlgebra.domCongr ℤ_[p] invΓ₁ c) =
      completedGroupAlgebra.proj ℤ_[p] _ U b'
    rw [← completedGroupAlgebra.mapDomain_mapOfLE_proj (inf_le_left : W ≤ U),
      ← completedGroupAlgebra.mapDomain_mapOfLE_proj (inf_le_left : W ≤ U)]
    congr 1
    rw [map_sub, completedGroupAlgebra.coe_domCongr,
      completedGroupAlgebra.proj_map_of_le ℤ_[p] (invΓ₁ : _ →* _) (map_continuous invΓ₁)
        W W hW_inv, hc]
    exact hc_W
  have hmono : ∀ ⦃U V : OpenNormalSubgroup (Multiplicative (Fin 3 → ℤ_[p]))⦄,
      U ≤ V → C U ⊆ C V := fun U V hUV c hc ↦ by
    change completedGroupAlgebra.proj ℤ_[p] _ V
      (c - completedGroupAlgebra.domCongr ℤ_[p] invΓ₁ c) =
      completedGroupAlgebra.proj ℤ_[p] _ V b'
    rw [← completedGroupAlgebra.mapDomain_mapOfLE_proj hUV, hc,
      completedGroupAlgebra.mapDomain_mapOfLE_proj]
  obtain ⟨c', hc'⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (directed_of_isDirected_ge fun _ _ hUV ↦ hmono hUV) hne
    (fun U ↦ (hclosed U).isCompact) hclosed
  have hc'_eq : c' - completedGroupAlgebra.domCongr ℤ_[p] invΓ₁ c' = b' :=
    completedGroupAlgebra.ext fun U ↦ Set.mem_iInter.mp hc' U
  refine ⟨mvIwasawaAlgEquiv p 3 c', ?_⟩
  have hres := congrArg (mvIwasawaAlgEquiv p 3) hc'_eq
  rw [map_sub] at hres
  have hg_c : mvIwasawaAlgEquiv p 3 (completedGroupAlgebra.domCongr ℤ_[p] invΓ₁ c') =
      gammaHInvEquivGen ℤ_[p] (mvIwasawaAlgEquiv p 3 c') := by
    rw [← hg_eq]; simp [g_alg]
  rw [hg_c] at hres; simpa [b'] using hres.symm

private lemma skew_add {p r : ℕ} [Fact p.Prime] (σH : Equiv.Perm (Fin r)) (x y : SSeries p r) :
    skew σH (x + y) = skew σH x + skew σH y := by simp only [skew_def, map_add]; abel

private lemma skew_sub {p r : ℕ} [Fact p.Prime] (σH : Equiv.Perm (Fin r)) (x y : SSeries p r) :
    skew σH (x - y) = skew σH x - skew σH y := by simp only [skew_def, map_sub]; abel

private lemma gammaAlgEquiv_tauElem (p : ℕ) [Fact p.Prime] :
    gammaAlgEquiv sigmaTwo (tauElem p) = tauElem p := by
  have h0 : (0 : Fin 4) = idxH 2 0 := rfl
  have h1 : (1 : Fin 4) = idxH 2 1 := rfl
  simp only [tauElem, h0, h1, map_add, map_mul, gammaAlgEquiv_def,
    renameEquiv_apply_eq, MvPowerSeries.rename_X, gammaSwap_idxH, sigmaTwo,
    Equiv.swap_apply_left, Equiv.swap_apply_right]; ring

private lemma skew_mul_tauElem {p : ℕ} [Fact p.Prime] (c : SSeries p 2) :
    skew sigmaTwo c * tauElem p = skew sigmaTwo (c * tauElem p) := by
  simp only [skew_def, sub_mul, map_mul, gammaAlgEquiv_tauElem]

/-- If `r_el(1 - γ) = aτ + bζ` in `SSeries p 2`, then `r_el(1 - γ) = (uτ + vζ)(1 - γ)` for
some `u, v : SSeries p 2`. -/
theorem skewSym_inter_tau_add_zeta {p : ℕ} [Fact p.Prime] {r_el a b : SSeries p 2}
    (h : skew sigmaTwo r_el = a * tauElem p + b * zetaElem p 2) :
    ∃ u v : SSeries p 2, skew sigmaTwo r_el = skew sigmaTwo (u * tauElem p + v * zetaElem p 2) := by
  have hq := congrArg (quotTauHom p) h
  rw [skew_def, map_sub, quotTauHom_gammaAlgEquiv, map_add, map_mul, map_mul,
    quotTauHom_tauElem, mul_zero, zero_add, quotTauHom_zetaElem] at hq
  have hpsi := congrArg (psi p 1) hq
  rw [map_sub, psi_gammaHInv, psi_mul_zeta] at hpsi
  have hq_neg : gammaHInvEquivGen ℚ_[p] (toQSeries p 1 (quotTauHom p b)) =
      -toQSeries p 1 (quotTauHom p b) := by
    rw [← hpsi, map_sub, gammaHInvEquivGen_involutive, neg_sub]
  rw [← toQSeries_gammaHInvEquivGen, ← map_neg] at hq_neg
  obtain ⟨c₁, hc₁⟩ := exists_skew_gammaHInv p (toQSeries_injective p 1 hq_neg)
  let v : SSeries p 2 := liftTauHom p c₁
  have hv_mem : b - skew sigmaTwo v ∈ RingHom.ker (quotTauHom p) := by
    rw [RingHom.mem_ker, map_sub, skew_def, map_sub, quotTauHom_gammaAlgEquiv]
    change quotTauHom p b - (quotTauHom p (liftTauHom p c₁) -
      gammaHInvEquivGen ℤ_[p] (quotTauHom p (liftTauHom p c₁))) = 0
    rw [quotTauHom_comp_liftTauHom, ← hc₁, sub_self]
  rw [ker_quotTauHom_eq_span, Ideal.mem_span_singleton] at hv_mem
  obtain ⟨d, hd⟩ := hv_mem
  have hb_eq : b = skew sigmaTwo v + tauElem p * d := eq_add_of_sub_eq' hd
  have htau_eq : skew sigmaTwo (r_el - v * zetaElem p 2) = (a + d * zetaElem p 2) * tauElem p := by
    rw [skew_sub, h, hb_eq, ← skew_mul_zetaElem]; ring
  obtain ⟨u, hu⟩ := skewSym_inter_tau htau_eq
  refine ⟨u, v, ?_⟩
  rw [skew_add, ← skew_mul_tauElem, ← skew_mul_zetaElem, ← hu, h, hb_eq]; ring

/-- Set-theoretic characterization `R(1 - γ) ∩ (Rτ + Rζ) = (Rτ + Rζ)(1 - γ)` in `SSeries p 2`. -/
theorem mem_skewSym_inter_tau_add_zeta_iff {p : ℕ} [Fact p.Prime] (x : SSeries p 2) :
    ((∃ r_el, x = skew sigmaTwo r_el) ∧ (∃ a b, x = a * tauElem p + b * zetaElem p 2)) ↔
      ∃ u v, x = skew sigmaTwo (u * tauElem p + v * zetaElem p 2) := by
  constructor
  · rintro ⟨⟨r_el, rfl⟩, ⟨a, b, hab⟩⟩; obtain ⟨u, v, huv⟩ := skewSym_inter_tau_add_zeta hab
    exact ⟨u, v, huv⟩
  · rintro ⟨u, v, rfl⟩
    refine ⟨⟨u * tauElem p + v * zetaElem p 2, rfl⟩, ⟨skew sigmaTwo u, skew sigmaTwo v, ?_⟩⟩
    rw [skew_add, ← skew_mul_tauElem, ← skew_mul_zetaElem]

/-- Completed-group-algebra version of Lemma `\ref{RsmeetDelta}` on
`completedGroupAlgebra ℤ_[p] (AbelianQuot p × AbelianQuot p)` under the diagonal generator swap
`(x, y) ↔ (y, x)`. -/
theorem completedGroupAlgebra_skewSym_inter_tau_add_zeta (p : ℕ) [Fact p.Prime] :
    let γ : completedGroupAlgebra ℤ_[p] (AbelianQuot p × AbelianQuot p) ≃ₐ[ℤ_[p]]
        completedGroupAlgebra ℤ_[p] (AbelianQuot p × AbelianQuot p) :=
      (iwasawaTwoProdMvPowerSeriesEquiv p).trans
        ((gammaAlgEquiv sigmaTwo).trans (iwasawaTwoProdMvPowerSeriesEquiv p).symm)
    let τ : completedGroupAlgebra ℤ_[p] (AbelianQuot p × AbelianQuot p) :=
      completedGroupAlgebra.of ℤ_[p] _ ((genX p : AbelianQuot p), 1) *
        completedGroupAlgebra.of ℤ_[p] _ ((genY p : AbelianQuot p), 1) - 1
    let ζ : completedGroupAlgebra ℤ_[p] (AbelianQuot p × AbelianQuot p) :=
      completedGroupAlgebra.of ℤ_[p] _ (1, (genX p : AbelianQuot p)) *
        completedGroupAlgebra.of ℤ_[p] _ (1, (genY p : AbelianQuot p)) - 1
    ∀ r_el a b : completedGroupAlgebra ℤ_[p] (AbelianQuot p × AbelianQuot p),
      r_el - γ r_el = a * τ + b * ζ →
      ∃ u v : completedGroupAlgebra ℤ_[p] (AbelianQuot p × AbelianQuot p),
        r_el - γ r_el = (u * τ + v * ζ) - γ (u * τ + v * ζ) := by
  intro γ τ ζ r_el a b h
  let Φ := iwasawaTwoProdMvPowerSeriesEquiv p
  have hτ : Φ τ = tauElem p := by
    simp only [τ, Φ, map_sub, map_mul, map_one,
      iwasawaTwoProdMvPowerSeriesEquiv_genX_fst, iwasawaTwoProdMvPowerSeriesEquiv_genY_fst,
      tauElem]; ring
  have hζ : Φ ζ = zetaElem p 2 := by
    have h2 : idxX1 2 = 2 := rfl
    have h3 : idxX2 2 = 3 := rfl
    simp only [ζ, Φ, map_sub, map_mul, map_one,
      iwasawaTwoProdMvPowerSeriesEquiv_genX_snd, iwasawaTwoProdMvPowerSeriesEquiv_genY_snd,
      zetaElem_def, varXi1_def, varXi2_def, h2, h3]; ring
  have hΦ := congrArg Φ h
  have hγ : ∀ x, Φ (γ x) = gammaAlgEquiv sigmaTwo (Φ x) := fun x ↦ by simp [γ, Φ]
  rw [map_sub, hγ, map_add, map_mul, map_mul, hτ, hζ] at hΦ
  obtain ⟨u', v', huv'⟩ := skewSym_inter_tau_add_zeta hΦ
  refine ⟨Φ.symm u', Φ.symm v', ?_⟩
  apply Φ.injective
  rw [map_sub, hγ, map_sub, hγ, map_add, map_mul, map_mul, hτ, hζ,
    AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  exact huv'

end Papers.arxiv_2505_04816
