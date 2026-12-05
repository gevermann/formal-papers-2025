module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Segal, "On some relatively free pro-p
   groups", arXiv:2505.04816, https://arxiv.org/abs/2505.04816. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04816.MetabelianFA
public import Papers.arxiv_2505_04816.PropositionProofs

import Mathlib.Data.Nat.Choose.Dvd

/-!
# Forward Realization of the Metabelian Sentence on $F/D_2$

This module establishes the forward direction of Theorem `\ref{meta}` (`[M]`, Th. 1, cited in
`main.tex` lines 174–176): the free 2-generator metabelian pro-$p$ group `FreeMetabelianProP p`
is a pro-$p$ group satisfying `metabelianFASentence p`.

## Main declarations

* `Papers.arxiv_2505_04816.isProP_freeMetabelianProP`: `IsProP p (FreeMetabelianProP p)`.
* `Papers.arxiv_2505_04816.realize_metabelianFASentence_freeMetabelianProP`:
  `FreeMetabelianProP p ⊨ metabelianFASentence p`.

## Source correspondence

* `main.tex` (`arXiv:2505.04816`, Section 2 `\ref{meta}`,
  lines 174–176): `FreeMetabelianProP p` satisfies its characterizing sentence.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language TauCeti Multiplicative Additive
open scoped MvPowerSeries.WithPiTopology commutatorElement

namespace Papers.arxiv_2505_04816

section ForwardFreeMetabelian

variable (p : ℕ) [Fact p.Prime]

private lemma commElem_mem_derived {p : ℕ} (a b : freeProPTwo p) :
    commElem a b ∈ derivedSubgroup p :=
  Subgroup.le_topologicalClosure _
    (commElem_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))

/-- Power-series coordinate map `D → MvPowerSeries (Fin 2) ℤ_[p]` on `F` factoring through
`M₁ = D / D₂ ≃ R ≃ ℤ_[p][[X₀, X₁]]`. -/
private noncomputable def metabelianCoords (d : derivedSubgroup p) : MvPowerSeries (Fin 2) ℤ_[p] :=
  iwasawaTwoMvPowerSeriesEquiv p
    ((freeCyclicActionEquiv p).symm (Additive.ofMul (QuotientGroup.mk d)))

private lemma metabelianCoords_surjective :
    Function.Surjective (metabelianCoords p) := by
  intro ψ
  obtain ⟨q, hq⟩ := Additive.ofMul.surjective
    (freeCyclicActionEquiv p ((iwasawaTwoMvPowerSeriesEquiv p).symm ψ))
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨d, ?_⟩
  dsimp only [metabelianCoords]
  rw [hq, LinearEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply]

private lemma metabelianCoords_mul (d₁ d₂ : derivedSubgroup p) :
    metabelianCoords p (d₁ * d₂) = metabelianCoords p d₁ + metabelianCoords p d₂ := by
  have hq : Additive.ofMul (QuotientGroup.mk (d₁ * d₂) : QuotientD1D2 p) =
      Additive.ofMul (QuotientGroup.mk d₁) + Additive.ofMul (QuotientGroup.mk d₂) := by simp
  dsimp only [metabelianCoords]
  rw [hq, map_add, map_add]

private lemma metabelianCoords_pow (d : derivedSubgroup p) (k : ℕ) :
    metabelianCoords p (d ^ k) = (k : ℤ_[p]) • metabelianCoords p d := by
  induction k with
  | zero => simp [metabelianCoords]
  | succ k ih =>
    rw [pow_succ, metabelianCoords_mul, ih, Nat.cast_succ, add_smul, one_smul]

private lemma metabelianCoords_eq_zero_iff (d : derivedSubgroup p) :
    metabelianCoords p d = 0 ↔ (d : freeProPTwo p) ∈ secondDerivedSubgroup p := by
  dsimp only [metabelianCoords]
  rw [map_eq_zero_iff _ (iwasawaTwoMvPowerSeriesEquiv p).injective,
    map_eq_zero_iff _ (freeCyclicActionEquiv p).symm.injective]
  constructor
  · intro h
    exact Subgroup.mem_subgroupOf.mp
      ((QuotientGroup.eq_one_iff _).mp (Additive.toMul.injective h))
  · intro hd
    have hq : (QuotientGroup.mk d : QuotientD1D2 p) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hd)
    rw [hq]; rfl

private lemma metabelianCoords_commU :
    metabelianCoords p ⟨commU p, commElem_mem_derived (genY p) (genX p)⟩ = 1 := by
  dsimp only [metabelianCoords]
  have h1 : (freeCyclicActionEquiv p).symm
      (Additive.ofMul (QuotientGroup.mk ⟨commU p, commElem_mem_derived (genY p) (genX p)⟩)) =
      1 :=
    (freeCyclicActionEquiv p).injective (by simp [freeCyclicActionEquiv_apply, uBar_def])
  rw [h1, map_one]

private lemma metabelianCoords_commElem (d : derivedSubgroup p) (f : freeProPTwo p) :
    metabelianCoords p
        ⟨commElem (d : freeProPTwo p) f, commElem_mem_derived (d : freeProPTwo p) f⟩ =
      (iwasawaTwoMvPowerSeriesEquiv p
        (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (QuotientGroup.mk f)) - 1) *
        metabelianCoords p d := by
  let _ := moduleQuotientD1D2 p
  have hq : Additive.ofMul (QuotientGroup.mk
      ⟨commElem (d : freeProPTwo p) f, commElem_mem_derived (d : freeProPTwo p) f⟩ :
      QuotientD1D2 p) =
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (QuotientGroup.mk f) - 1) •
        Additive.ofMul (QuotientGroup.mk d) := by
    rw [sub_smul, one_smul, moduleQuotientD1D2_of_smul]
    apply Additive.toMul.injective
    simp only [sub_eq_add_neg, toMul_ofMul, toMul_add, toMul_neg, Additive.toMul_smul]
    rw [smul_quotientD1D2_mk, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
    apply QuotientGroup.eq.mpr
    apply Subgroup.mem_subgroupOf.mpr
    have hcj : (conjD1 p f d : freeProPTwo p) = f⁻¹ * (d : freeProPTwo p) * f := rfl
    have heq : (commElem (d : freeProPTwo p) f)⁻¹ *
        ((conjD1 p f d : freeProPTwo p) * (d : freeProPTwo p)⁻¹) =
        commElem (conjD1 p f d : freeProPTwo p) (d : freeProPTwo p)⁻¹ := by
      rw [hcj, commElem_def, commElem_def]; group
    change (commElem (d : freeProPTwo p) f)⁻¹ *
      ((conjD1 p f d : freeProPTwo p) * (d : freeProPTwo p)⁻¹) ∈ secondDerivedSubgroup p
    rw [heq]
    exact Subgroup.le_topologicalClosure _
      (commElem_mem_commutator (conjD1 p f d).2 ((derivedSubgroup p).inv_mem d.2))
  dsimp only [metabelianCoords]
  rw [hq, map_smul, smul_eq_mul, map_mul, map_sub, map_one]

private lemma metabelianCoords_commElem_genX (d : derivedSubgroup p) :
    metabelianCoords p
      ⟨commElem (d : freeProPTwo p) (genX p), commElem_mem_derived (d : freeProPTwo p) (genX p)⟩ =
      MvPowerSeries.X (0 : Fin 2) * metabelianCoords p d := by
  rw [metabelianCoords_commElem, iwasawaTwoMvPowerSeriesEquiv_genX]; ring

private lemma metabelianCoords_commElem_genY (d : derivedSubgroup p) :
    metabelianCoords p
      ⟨commElem (d : freeProPTwo p) (genY p), commElem_mem_derived (d : freeProPTwo p) (genY p)⟩ =
      MvPowerSeries.X (1 : Fin 2) * metabelianCoords p d := by
  rw [metabelianCoords_commElem, iwasawaTwoMvPowerSeriesEquiv_genY]; ring

private lemma constantCoeff_iwasawaTwoMvPowerSeriesEquiv_of (g : AbelianQuot p) :
    MvPowerSeries.constantCoeff
      (iwasawaTwoMvPowerSeriesEquiv p
        (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g)) = 1 := by
  let Gn := Multiplicative (Fin 2 → ℤ_[p])
  let w : Gn := abelianQuotTopEquiv p g
  have hfab : g = (abelianQuotTopEquiv p).symm w :=
    ((abelianQuotTopEquiv p).symm_apply_apply g).symm
  have hdom : iwasawaTwoMvPowerSeriesEquiv p
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g) =
      mvIwasawaAlgEquiv p 2 (completedGroupAlgebra.of ℤ_[p] Gn w) := by
    rw [hfab]
    change (mvIwasawaAlgEquiv p 2)
      ((completedGroupAlgebra.domCongr ℤ_[p] (abelianQuotTopEquiv p))
        (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) ((abelianQuotTopEquiv p).symm w))) = _
    rw [completedGroupAlgebra.domCongr_of, ContinuousMulEquiv.apply_symm_apply]
  let ψ := mvIwasawaAlgEquiv p 2 (completedGroupAlgebra.of ℤ_[p] Gn w)
  have hψ_eq : completedGroupAlgebra.of ℤ_[p] Gn w = mvEvalCoord p 2 ψ :=
    (AlgEquiv.symm_apply_apply (mvIwasawaAlgEquiv p 2) _).symm
  let Utop : OpenNormalSubgroup Gn :=
    { toSubgroup := ⊤
      isOpen' := isOpen_univ
      isNormal' := inferInstance }
  let _ : Unique (Gn ⧸ Utop.toSubgroup) :=
    ⟨⟨1⟩, fun q ↦ by
      obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective q
      exact (QuotientGroup.eq_one_iff v).mpr trivial⟩
  let aug : completedGroupAlgebra ℤ_[p] Gn →+ ℤ_[p] :=
    { toFun := fun x ↦
        (completedGroupAlgebra.proj ℤ_[p] Gn Utop x).coeff (1 : Gn ⧸ Utop.toSubgroup)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  have haug_cont : Continuous aug := completedGroupAlgebra.continuous_coeff_proj ℤ_[p] Gn Utop 1
  have haug_of (v : Gn) : aug (completedGroupAlgebra.of ℤ_[p] Gn v) = 1 := by
    change (completedGroupAlgebra.proj ℤ_[p] Gn Utop
      (completedGroupAlgebra.of ℤ_[p] Gn v)).coeff 1 = 1
    rw [completedGroupAlgebra.proj_of, Subsingleton.elim (v : Gn ⧸ Utop.toSubgroup) 1,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have hsum := (MvPowerSeries.hasSum_aeval (evalCoordHasEval p 2) ψ).map aug haug_cont
  have hterm : ∀ e : Fin 2 →₀ ℕ,
      aug (MvPowerSeries.coeff e ψ • e.prod fun i k ↦
        (completedGroupAlgebra.of ℤ_[p] Gn (Multiplicative.ofAdd (Pi.single i 1)) - 1) ^ k) =
        if e = 0 then MvPowerSeries.constantCoeff ψ else 0 := by
    intro e
    have hsm : aug (MvPowerSeries.coeff e ψ • e.prod fun i k ↦
        (completedGroupAlgebra.of ℤ_[p] Gn (Multiplicative.ofAdd (Pi.single i 1)) - 1) ^ k) =
        MvPowerSeries.coeff e ψ *
          aug (e.prod fun i k ↦
            (completedGroupAlgebra.of ℤ_[p] Gn
              (Multiplicative.ofAdd (Pi.single i 1)) - 1) ^ k) := by
      change ((completedGroupAlgebra.proj ℤ_[p] Gn Utop) _).coeff 1 = _
      rw [map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]; rfl
    rw [hsm]
    by_cases he : e = 0
    · subst he
      have h1 : aug (1 : completedGroupAlgebra ℤ_[p] Gn) = 1 := by
        simpa using haug_of 1
      simp only [Finsupp.prod_zero_index, h1, mul_one, ↓reduceIte]
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp he
      have hi0 : e i ≠ 0 := by simpa using hi
      have hproj_zero : completedGroupAlgebra.proj ℤ_[p] Gn Utop
          (e.prod fun j k ↦
            (completedGroupAlgebra.of ℤ_[p] Gn (Multiplicative.ofAdd (Pi.single j 1)) - 1) ^ k) =
          0 := by
        rw [Finsupp.prod, map_prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi0)]
        have hfac0 : completedGroupAlgebra.proj ℤ_[p] Gn Utop
            (completedGroupAlgebra.of ℤ_[p] Gn (Multiplicative.ofAdd (Pi.single i 1)) - 1) = 0 := by
          rw [map_sub, map_one, completedGroupAlgebra.proj_of,
            Subsingleton.elim ((Multiplicative.ofAdd (Pi.single i (1 : ℤ_[p])) : Gn) :
              Gn ⧸ Utop.toSubgroup) 1]
          exact sub_self (1 : MonoidAlgebra ℤ_[p] (Gn ⧸ Utop.toSubgroup))
        rw [map_pow, hfac0, zero_pow hi0]
      have haug0 : aug (e.prod fun j k ↦
          (completedGroupAlgebra.of ℤ_[p] Gn (Multiplicative.ofAdd (Pi.single j 1)) - 1) ^ k) =
          0 := by
        change ((completedGroupAlgebra.proj ℤ_[p] Gn Utop) _).coeff 1 = 0
        rw [hproj_zero]; simp
      rw [haug0, mul_zero]; simp [he]
  have hsum' : HasSum (fun e : Fin 2 →₀ ℕ ↦
      if e = 0 then MvPowerSeries.constantCoeff ψ else 0)
      (aug (mvEvalCoord p 2 ψ)) := by
    have hfn : (⇑aug ∘ fun d : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff d ψ • d.prod fun s e ↦
        (completedGroupAlgebra.of ℤ_[p] Gn (Multiplicative.ofAdd (Pi.single s 1)) - 1) ^ e) =
        fun e : Fin 2 →₀ ℕ ↦ if e = 0 then MvPowerSeries.constantCoeff ψ else 0 :=
      funext hterm
    rwa [hfn] at hsum
  have heq1 := (hsum'.unique (hasSum_single 0 fun e he ↦ by simp [he])).symm
  rw [← hψ_eq, haug_of w] at heq1
  rw [hdom]; exact heq1

private lemma mvPowerSeries_sub_constantCoeff_eq_X0_mul_add_X1_mul
    (ψ : MvPowerSeries (Fin 2) ℤ_[p]) :
    ∃ q₀ q₁ : MvPowerSeries (Fin 2) ℤ_[p],
      ψ - MvPowerSeries.C (MvPowerSeries.constantCoeff ψ) =
        MvPowerSeries.X 0 * q₀ + MvPowerSeries.X 1 * q₁ := by
  let ψ' := ψ - MvPowerSeries.C (MvPowerSeries.constantCoeff ψ)
  have h0 := divVar_mul_X_add_zeroVarHom (0 : Fin 2) ψ'
  have h1 := divVar_mul_X_add_zeroVarHom (1 : Fin 2) (zeroVarHom (R := ℤ_[p]) 0 ψ')
  have hconst : MvPowerSeries.coeff (0 : Fin 2 →₀ ℕ) (zeroVarHom (R := ℤ_[p]) 1
      (zeroVarHom (R := ℤ_[p]) 0 ψ')) = 0 := by
    rw [coeff_zeroVarHom, ite_eq_left (by simp : (0 : Fin 2 →₀ ℕ) 1 = 0),
      coeff_zeroVarHom, ite_eq_left (by simp : (0 : Fin 2 →₀ ℕ) 0 = 0),
      MvPowerSeries.coeff_zero_eq_constantCoeff]
    simp [ψ']
  have hzero : zeroVarHom (R := ℤ_[p]) 1 (zeroVarHom (R := ℤ_[p]) 0 ψ') = 0 := by
    refine MvPowerSeries.ext fun e ↦ ?_
    by_cases he0 : e 0 = 0
    · by_cases he1 : e 1 = 0
      · have he : e = 0 := by ext i; fin_cases i <;> simp [he0, he1]
        subst he; simpa using hconst
      · simp [coeff_zeroVarHom, he1]
    · simp [coeff_zeroVarHom, he0]
  rw [hzero, add_zero] at h1
  refine ⟨divVar (0 : Fin 2) ψ', divVar (1 : Fin 2) (zeroVarHom (R := ℤ_[p]) 0 ψ'), ?_⟩
  calc
    ψ' = divVar (0 : Fin 2) ψ' * MvPowerSeries.X 0 + zeroVarHom (R := ℤ_[p]) 0 ψ' := h0.symm
    _ = MvPowerSeries.X 0 * divVar (0 : Fin 2) ψ' +
          MvPowerSeries.X 1 * divVar (1 : Fin 2) (zeroVarHom (R := ℤ_[p]) 0 ψ') := by
        linear_combination h1.symm

private lemma one_add_X_pow_prime_pow_sub_one_mem_span (N m : ℕ) (hN : 1 ≤ N) :
    ((1 + MvPowerSeries.X (0 : Fin 2)) ^ (p ^ (N + m)) - 1 : MvPowerSeries (Fin 2) ℤ_[p]) ∈
      Ideal.span {(p : MvPowerSeries (Fin 2) ℤ_[p]) ^ N,
        MvPowerSeries.X 0 ^ (p ^ (m + 1))} := by
  have hp : Nat.Prime p := Fact.out
  have hbase : ∀ k : ℕ,
      ((1 + MvPowerSeries.X (0 : Fin 2)) ^ (p ^ (k + 1)) - 1 : MvPowerSeries (Fin 2) ℤ_[p]) ∈
        Ideal.span {(p : MvPowerSeries (Fin 2) ℤ_[p]), MvPowerSeries.X 0 ^ (p ^ (k + 1))} := by
    intro k
    induction k with
    | zero =>
      rw [zero_add, pow_one, add_pow, Finset.sum_range_succ]
      simp only [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
        mul_one, add_sub_cancel_right]
      let I0 : Ideal (MvPowerSeries (Fin 2) ℤ_[p]) :=
        Ideal.span {(p : MvPowerSeries (Fin 2) ℤ_[p]), MvPowerSeries.X 0 ^ p}
      change _ ∈ I0
      refine Ideal.sum_mem I0 fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      by_cases hj0 : j = 0
      · subst hj0; simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        exact Ideal.subset_span (by simp)
      · obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hp hj0 hj
        have hcast : ((p.choose j : ℕ) : MvPowerSeries (Fin 2) ℤ_[p]) =
            (p : MvPowerSeries (Fin 2) ℤ_[p]) * (c : MvPowerSeries (Fin 2) ℤ_[p]) := by
          rw [hc, Nat.cast_mul]
        rw [hcast, mul_comm, mul_assoc]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    | succ k ihk =>
      rw [Ideal.mem_span_pair] at ihk
      obtain ⟨U, V, hUV⟩ := ihk
      have heq : (1 + MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ_[p]) ^
          (p ^ (k + 2)) - 1 =
          (1 + ((p : MvPowerSeries (Fin 2) ℤ_[p]) * U +
            MvPowerSeries.X 0 ^ (p ^ (k + 1)) * V)) ^ p - 1 := by
        rw [pow_succ, pow_mul, sub_eq_iff_eq_add.mp hUV.symm, mul_comm U _, mul_comm V _, add_comm]
      rw [heq, add_pow, Finset.sum_range_succ]
      simp only [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
        mul_one, add_sub_cancel_right]
      let I := Ideal.span {(p : MvPowerSeries (Fin 2) ℤ_[p]),
        MvPowerSeries.X 0 ^ (p ^ (k + 2))}
      change _ ∈ I
      refine Ideal.sum_mem I fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rcases eq_or_ne j 0 with rfl | hj0
      · simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        rw [add_pow]
        refine Ideal.sum_mem I fun i hi ↦ ?_
        rw [Finset.mem_range, Nat.lt_succ_iff] at hi
        by_cases hi1 : 1 ≤ i
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hi1
          rw [hr, pow_add, pow_one]
          have hfac : ((p : MvPowerSeries (Fin 2) ℤ_[p]) * U *
              ((p : MvPowerSeries (Fin 2) ℤ_[p]) * U) ^ r) *
              (MvPowerSeries.X 0 ^ (p ^ (k + 1)) * V) ^ (p - (1 + r)) *
              ((p.choose (1 + r) : ℕ) : MvPowerSeries (Fin 2) ℤ_[p]) =
              (p : MvPowerSeries (Fin 2) ℤ_[p]) *
                (U * ((p : MvPowerSeries (Fin 2) ℤ_[p]) * U) ^ r *
                (MvPowerSeries.X 0 ^ (p ^ (k + 1)) * V) ^ (p - (1 + r)) *
                ((p.choose (1 + r) : ℕ) : MvPowerSeries (Fin 2) ℤ_[p])) := by
            rw [mul_pow]; ring
          rw [hfac]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
        · have hi0 : i = 0 := by omega
          subst hi0
          simp only [Nat.sub_zero, pow_zero, mul_pow, one_mul, mul_one,
            Nat.choose_zero_right, Nat.cast_one]
          rw [← pow_mul, ← pow_succ, show k + 1 + 1 = k + 2 from rfl]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      · obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hp hj0 hj
        have hcast : ((p.choose j : ℕ) : MvPowerSeries (Fin 2) ℤ_[p]) =
            (p : MvPowerSeries (Fin 2) ℤ_[p]) * (c : MvPowerSeries (Fin 2) ℤ_[p]) := by
          rw [hc, Nat.cast_mul]
        rw [hcast, mul_comm, mul_assoc]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  induction N, hN using Nat.le_induction with
  | base =>
    rw [pow_one, Nat.add_comm 1 m]
    exact hbase m
  | succ k hk ih =>
    rw [Ideal.mem_span_pair] at ih
    obtain ⟨U, V, hUV⟩ := ih
    have heq : (1 + MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ_[p]) ^
        (p ^ (k + 1 + m)) - 1 =
        (1 + ((p : MvPowerSeries (Fin 2) ℤ_[p]) ^ k * U +
          MvPowerSeries.X 0 ^ (p ^ (m + 1)) * V)) ^ p - 1 := by
      rw [Nat.add_right_comm k 1 m, pow_succ, pow_mul, sub_eq_iff_eq_add.mp hUV.symm,
        mul_comm U _, mul_comm V _, add_comm]
    rw [heq, add_pow, Finset.sum_range_succ]
    simp only [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
      mul_one, add_sub_cancel_right]
    let I := Ideal.span {(p : MvPowerSeries (Fin 2) ℤ_[p]) ^ (k + 1),
      MvPowerSeries.X 0 ^ (p ^ (m + 1))}
    change _ ∈ I
    refine Ideal.sum_mem I fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [add_pow]
      refine Ideal.sum_mem I fun i hi ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hi
      by_cases hi2 : 2 ≤ i
      · have hpow : (p : MvPowerSeries (Fin 2) ℤ_[p]) ^ (k + 1) ∣
            ((p : MvPowerSeries (Fin 2) ℤ_[p]) ^ k) ^ i := by
          rw [← pow_mul]
          exact pow_dvd_pow _ (by nlinarith)
        obtain ⟨W, hW⟩ := hpow
        have hfac : ((p : MvPowerSeries (Fin 2) ℤ_[p]) ^ k * U) ^ i *
            (MvPowerSeries.X 0 ^ (p ^ (m + 1)) * V) ^ (p - i) *
            ((p.choose i : ℕ) : MvPowerSeries (Fin 2) ℤ_[p]) =
            (p : MvPowerSeries (Fin 2) ℤ_[p]) ^ (k + 1) *
              (W * U ^ i * (MvPowerSeries.X 0 ^ (p ^ (m + 1)) * V) ^ (p - i) *
                ((p.choose i : ℕ) : MvPowerSeries (Fin 2) ℤ_[p])) := by
          rw [mul_pow, hW]; ring
        rw [hfac]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      · have hip : 1 ≤ p - i := by have := hp.two_le; omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hip
        rw [hr, pow_add, pow_one]
        have hfac : ((p : MvPowerSeries (Fin 2) ℤ_[p]) ^ k * U) ^ i *
            (MvPowerSeries.X 0 ^ (p ^ (m + 1)) * V *
              (MvPowerSeries.X 0 ^ (p ^ (m + 1)) * V) ^ r) *
            ((p.choose i : ℕ) : MvPowerSeries (Fin 2) ℤ_[p]) =
            MvPowerSeries.X 0 ^ (p ^ (m + 1)) *
              (((p : MvPowerSeries (Fin 2) ℤ_[p]) ^ k * U) ^ i * V *
                (MvPowerSeries.X 0 ^ (p ^ (m + 1)) * V) ^ r *
                ((p.choose i : ℕ) : MvPowerSeries (Fin 2) ℤ_[p])) := by
          rw [mul_pow]; ring
        rw [hfac]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hp hj0 hj
      have hcast : ((p.choose j : ℕ) : MvPowerSeries (Fin 2) ℤ_[p]) =
          (p : MvPowerSeries (Fin 2) ℤ_[p]) * (c : MvPowerSeries (Fin 2) ℤ_[p]) := by
        rw [hc, Nat.cast_mul]
      have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have hj_le : 1 ≤ p - j := by omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hj_le
      rw [hr, pow_add, pow_one, hcast]
      have hfac : ((p : MvPowerSeries (Fin 2) ℤ_[p]) ^ k * U +
          MvPowerSeries.X 0 ^ (p ^ (m + 1)) * V) *
          ((p : MvPowerSeries (Fin 2) ℤ_[p]) ^ k * U +
            MvPowerSeries.X 0 ^ (p ^ (m + 1)) * V) ^ r *
          ((p : MvPowerSeries (Fin 2) ℤ_[p]) * (c : MvPowerSeries (Fin 2) ℤ_[p])) =
          (p : MvPowerSeries (Fin 2) ℤ_[p]) ^ (k + 1) *
            (((p : MvPowerSeries (Fin 2) ℤ_[p]) ^ k * U +
              MvPowerSeries.X 0 ^ (p ^ (m + 1)) * V) ^ r * U *
              (c : MvPowerSeries (Fin 2) ℤ_[p])) +
          MvPowerSeries.X 0 ^ (p ^ (m + 1)) *
            (((p : MvPowerSeries (Fin 2) ℤ_[p]) ^ k * U +
              MvPowerSeries.X 0 ^ (p ^ (m + 1)) * V) ^ r * V *
              (p : MvPowerSeries (Fin 2) ℤ_[p]) * (c : MvPowerSeries (Fin 2) ℤ_[p])) := by
        rw [pow_succ]; ring
      rw [hfac]
      exact I.add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

private lemma coeff_eq_zero_of_dvd_all_one_add_X_pow
    (ψ : MvPowerSeries (Fin 2) ℤ_[p])
    (hdvd : ∀ k : ℕ, 1 ≤ k →
      (((1 + MvPowerSeries.X (0 : Fin 2)) ^ k - 1 : MvPowerSeries (Fin 2) ℤ_[p]) ∣ ψ)) :
    ψ = 0 := by
  have hp : Nat.Prime p := Fact.out
  refine MvPowerSeries.ext fun e ↦ ?_
  have hmem : MvPowerSeries.coeff e ψ ∈ ⨅ N : ℕ, Ideal.span {(p : ℤ_[p])} ^ N := by
    rw [Ideal.mem_iInf]
    intro N
    rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      let m := e 0
      have hk_pos : 1 ≤ p ^ (N + m) := Nat.one_le_pow _ _ hp.pos
      obtain ⟨Q, hQ⟩ := hdvd (p ^ (N + m)) hk_pos
      have hspan := Ideal.mul_mem_right Q _ (one_add_X_pow_prime_pow_sub_one_mem_span p N m hN)
      rw [← hQ, Ideal.mem_span_pair] at hspan
      obtain ⟨U, V, hUV⟩ := hspan
      have hcoeff : MvPowerSeries.coeff e ψ =
          (p : ℤ_[p]) ^ N * MvPowerSeries.coeff e U +
            MvPowerSeries.coeff e (MvPowerSeries.X 0 ^ (p ^ (m + 1)) * V) := by
        have hC : ((p : MvPowerSeries (Fin 2) ℤ_[p]) ^ N) =
            MvPowerSeries.C ((p : ℤ_[p]) ^ N) := by simp
        rw [← hUV, map_add, mul_comm U _, hC, MvPowerSeries.coeff_C_mul, mul_comm V _]
      have hX_zero :
          MvPowerSeries.coeff e (MvPowerSeries.X (0 : Fin 2) ^ (p ^ (m + 1)) * V) = 0 := by
        rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul]
        have hnot : ¬ (Finsupp.single (0 : Fin 2) (p ^ (m + 1)) ≤ e) := by
          intro hle
          have h0 : p ^ (m + 1) ≤ e 0 := by simpa using hle 0
          have hlt : e 0 < p ^ (m + 1) :=
            lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) (Nat.pow_le_pow_right hp.pos (Nat.le_succ _))
          omega
        simp [hnot]
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hcoeff, hX_zero, add_zero]
      exact dvd_mul_right _ _
  have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (I := Ideal.span {(p : ℤ_[p])})
    (Ideal.span_singleton_ne_top (mem_nonunits_iff.mp PadicInt.p_nonunit))
  rwa [hbot, Ideal.mem_bot] at hmem

omit [Fact p.Prime] in
theorem isProP_freeMetabelianProP : IsProP p (FreeMetabelianProP p) :=
  (isProP_freeProP p (Fin 2)).quotient (secondDerivedSubgroup p)

/-- **Forward direction of Theorem `\ref{meta}`**: `FreeMetabelianProP p` satisfies
`metabelianFASentence p`. -/
theorem realize_metabelianFASentence_freeMetabelianProP :
    let _ := TauCeti.Group.structureOfGroup (FreeMetabelianProP p)
    FreeMetabelianProP p ⊨ metabelianFASentence p := by
  have hp : Nat.Prime p := Fact.out
  let _ := TauCeti.Group.structureOfGroup (FreeMetabelianProP p)
  have _ : IsClosed (secondDerivedSubgroup p : Set (freeProPTwo p)) :=
    isClosed_secondDerivedSubgroup p
  let _ : CompactSpace (FreeMetabelianProP p) := Quotient.compactSpace
  let _ : TotallyDisconnectedSpace (FreeMetabelianProP p) :=
    TauCeti.QuotientGroup.instTotallyDisconnectedSpace
  let qM : freeProPTwo p →* FreeMetabelianProP p := QuotientGroup.mk' (secondDerivedSubgroup p)
  let xM : FreeMetabelianProP p := qM (genX p)
  let yM : FreeMetabelianProP p := qM (genY p)
  have hgenM :
      (Subgroup.closure ({xM, yM} : Set (FreeMetabelianProP p))).topologicalClosure = ⊤ := by
    rw [eq_top_iff]; intro g _; obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective g
    have hf := topologicalClosure_closure_genX_genY p; rw [eq_top_iff] at hf
    have hmap :
        (Subgroup.closure ({genX p, genY p} : Set (freeProPTwo p))).topologicalClosure.map qM ≤
          (Subgroup.closure ({xM, yM} : Set (FreeMetabelianProP p))).topologicalClosure := by
      rw [Subgroup.map_le_iff_le_comap]
      refine Subgroup.topologicalClosure_minimal _ ?_
        ((Subgroup.isClosed_topologicalClosure _).preimage QuotientGroup.continuous_mk)
      rw [Subgroup.closure_le]; rintro z (rfl | rfl) <;>
        exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp [xM, yM, qM]))
    exact hmap ⟨f, hf (Subgroup.mem_top f), rfl⟩
  let qAb : FreeMetabelianProP p →* AbelianQuot p :=
    QuotientGroup.lift (secondDerivedSubgroup p) (QuotientGroup.mk' (derivedSubgroup p))
      (fun d hd ↦ (QuotientGroup.eq_one_iff d).mpr (secondDerivedSubgroup_le_derivedSubgroup p hd))
  have hqAb_cont : Continuous qAb := continuous_quot_lift _ QuotientGroup.continuous_mk
  have hqAb_surj : Function.Surjective qAb := fun z ↦ by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective z; exact ⟨qM f, rfl⟩
  have hfratt_card :
      Nat.card (FreeMetabelianProP p ⧸ TauCeti.proPFrattini p (FreeMetabelianProP p)) = p ^ 2 := by
    let ΦM := TauCeti.proPFrattini p (FreeMetabelianProP p)
    let πΦ := QuotientGroup.mk' ΦM
    have hcommΦ : IsMulCommutative (FreeMetabelianProP p ⧸ ΦM) :=
      isMulCommutative_quotient_proPFrattini hp
    have hexpΦ : ∀ u : FreeMetabelianProP p ⧸ ΦM, u ^ p = 1 :=
      Monoid.exponent_dvd_iff_forall_pow_eq_one.mp exponent_quotient_proPFrattini_dvd
    have _ : IsClosed (ΦM : Set (FreeMetabelianProP p)) := isClosed_proPFrattini
    let _ : CompactSpace (FreeMetabelianProP p ⧸ ΦM) := Quotient.compactSpace
    let _ : TotallyDisconnectedSpace (FreeMetabelianProP p ⧸ ΦM) :=
      TauCeti.QuotientGroup.instTotallyDisconnectedSpace
    let f : Fin p × Fin p → FreeMetabelianProP p ⧸ ΦM := fun ab ↦ πΦ (xM ^ ab.1.1 * yM ^ ab.2.1)
    have hf_surj : Function.Surjective f := by
      let H₀ : Subgroup (FreeMetabelianProP p) :=
        { carrier := {w | πΦ w ∈ Set.range f}
          one_mem' := ⟨(⟨0, hp.pos⟩, ⟨0, hp.pos⟩), by simp [f]⟩
          mul_mem' := by
            rintro w₁ w₂ ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩
            refine ⟨(⟨(a₁.1 + a₂.1) % p, Nat.mod_lt _ hp.pos⟩,
              ⟨(b₁.1 + b₂.1) % p, Nat.mod_lt _ hp.pos⟩), ?_⟩
            have hpow_mod : ∀ (z : FreeMetabelianProP p ⧸ ΦM) (k : ℕ), z ^ (k % p) = z ^ k := by
              intro z k
              conv_rhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, hexpΦ z, one_pow, one_mul]
            change πΦ (xM ^ ((a₁.1 + a₂.1) % p) * yM ^ ((b₁.1 + b₂.1) % p)) = πΦ (w₁ * w₂)
            rw [map_mul, map_mul, ← h₁, ← h₂]
            simp only [f, map_mul, map_pow, hpow_mod, pow_add]
            rw [mul_assoc, ← mul_assoc (πΦ xM ^ a₂.1), hcommΦ.is_comm.comm (πΦ xM ^ a₂.1),
              mul_assoc, ← mul_assoc]
          inv_mem' := by
            rintro w ⟨⟨a, b⟩, hw⟩
            refine ⟨(⟨(p - a.1) % p, Nat.mod_lt _ hp.pos⟩,
              ⟨(p - b.1) % p, Nat.mod_lt _ hp.pos⟩), ?_⟩
            have hpow_inv : ∀ (z : FreeMetabelianProP p ⧸ ΦM) (k : Fin p),
                z ^ ((p - k.1) % p) = (z ^ k.1)⁻¹ := by
              intro z k
              have hmod : z ^ ((p - k.1) % p) = z ^ (p - k.1) := by
                conv_rhs => rw [← Nat.div_add_mod (p - k.1) p, pow_add, pow_mul, hexpΦ z,
                  one_pow, one_mul]
              rw [hmod, eq_inv_iff_mul_eq_one, ← pow_add, Nat.sub_add_cancel k.isLt.le, hexpΦ z]
            change πΦ (xM ^ ((p - a.1) % p) * yM ^ ((p - b.1) % p)) = πΦ w⁻¹
            rw [map_inv, ← hw]
            simp only [f, map_mul, map_pow, hpow_inv, mul_inv_rev]
            exact hcommΦ.is_comm.comm _ _ }
      have hH₀_closed : IsClosed (H₀ : Set (FreeMetabelianProP p)) :=
        (Set.finite_range f).isClosed.preimage QuotientGroup.continuous_mk
      have hH₀_top : (⊤ : Subgroup (FreeMetabelianProP p)) ≤ H₀ := by
        rw [← hgenM]
        refine Subgroup.topologicalClosure_minimal _ ?_ hH₀_closed
        rw [Subgroup.closure_le]
        rintro z (rfl | rfl)
        · refine ⟨(⟨1 % p, Nat.mod_lt _ hp.pos⟩, ⟨0, hp.pos⟩), ?_⟩
          have hx1 : (πΦ xM) ^ (1 % p) = πΦ xM := by
            conv_rhs => rw [← pow_one (πΦ xM), ← Nat.div_add_mod 1 p, pow_add, pow_mul,
              hexpΦ (πΦ xM), one_pow, one_mul]
          simp [f, hx1]
        · refine ⟨(⟨0, hp.pos⟩, ⟨1 % p, Nat.mod_lt _ hp.pos⟩), ?_⟩
          have hy1 : (πΦ yM) ^ (1 % p) = πΦ yM := by
            conv_rhs => rw [← pow_one (πΦ yM), ← Nat.div_add_mod 1 p, pow_add, pow_mul,
              hexpΦ (πΦ yM), one_pow, one_mul]
          simp [f, hy1]
      intro u
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
      exact hH₀_top (Subgroup.mem_top g)
    let _ : Finite (FreeMetabelianProP p ⧸ ΦM) := Finite.of_surjective f hf_surj
    let _ : Fintype (FreeMetabelianProP p ⧸ ΦM) := Fintype.ofFinite _
    have hcard_le : Nat.card (FreeMetabelianProP p ⧸ ΦM) ≤ p ^ 2 := by
      rw [Nat.card_eq_fintype_card]
      calc
        Fintype.card (FreeMetabelianProP p ⧸ ΦM) ≤ Fintype.card (Fin p × Fin p) :=
          Fintype.card_le_of_surjective f hf_surj
        _ = p ^ 2 := by simp [sq]
    let toZModFun : (Fin 2 → ℤ_[p]) →+ (Fin 2 → ZMod p) :=
      { toFun := fun v i ↦ PadicInt.toZMod (v i)
        map_zero' := by ext i; simp
        map_add' := fun u v ↦ by ext i; simp }
    let toZMod2 : AbelianQuot p →* Multiplicative (Fin 2 → ZMod p) :=
      (AddMonoidHom.toMultiplicative toZModFun).comp (abelianQuotTopEquiv p).toMonoidHom
    let ψ : FreeMetabelianProP p →* Multiplicative (Fin 2 → ZMod p) := toZMod2.comp qAb
    have hψ_cont : Continuous ψ := by
      have h1 : Continuous (AddMonoidHom.toMultiplicative toZModFun) :=
        continuous_ofAdd.comp (continuous_pi fun i ↦
          PadicInt.continuous_toZMod.comp ((continuous_apply i).comp continuous_toAdd))
      exact (h1.comp (abelianQuotTopEquiv p).continuous).comp hqAb_cont
    have hψ_surj : Function.Surjective ψ := by
      intro v
      let w : Fin 2 → ℤ_[p] := fun i ↦ ((v.toAdd i).val : ℤ_[p])
      obtain ⟨z, hz⟩ := (abelianQuotTopEquiv p).surjective (Multiplicative.ofAdd w)
      obtain ⟨g, rfl⟩ := hqAb_surj z
      refine ⟨g, Multiplicative.toAdd.injective (funext fun i ↦ ?_)⟩
      change toZModFun (abelianQuotTopEquiv p (qAb g)).toAdd i = v.toAdd i
      rw [hz, toAdd_ofAdd]
      simp [toZModFun, w]
    have hexp_ZMod : Monoid.exponent (Multiplicative (Fin 2 → ZMod p)) ∣ p :=
      Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun u ↦ Multiplicative.toAdd.injective
        (funext fun i ↦ by simp [CharP.cast_eq_zero])
    have hΦ_le_ker : ΦM ≤ ψ.ker :=
      proPFrattini_le_ker_of_exponent_dvd hp ψ (isClosed_singleton.preimage hψ_cont) hexp_ZMod
    let qKer : FreeMetabelianProP p ⧸ ΦM →* FreeMetabelianProP p ⧸ ψ.ker :=
      QuotientGroup.map ΦM ψ.ker (MonoidHom.id _) hΦ_le_ker
    have hqKer_surj : Function.Surjective qKer := fun u ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
      exact ⟨(g : FreeMetabelianProP p ⧸ ΦM), rfl⟩
    let _ : Finite (FreeMetabelianProP p ⧸ ψ.ker) :=
      Finite.of_surjective qKer hqKer_surj
    let _ : Fintype (FreeMetabelianProP p ⧸ ψ.ker) := Fintype.ofFinite _
    have hcard_ge : p ^ 2 ≤ Nat.card (FreeMetabelianProP p ⧸ ΦM) := by
      have heq_card : Nat.card (FreeMetabelianProP p ⧸ ψ.ker) =
          Nat.card (Multiplicative (Fin 2 → ZMod p)) :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
      have hcard_target : Nat.card (Multiplicative (Fin 2 → ZMod p)) = p ^ 2 := by
        simp [ZMod.card, sq]
      rw [← hcard_target, ← heq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_surjective qKer hqKer_surj
    exact le_antisymm hcard_le hcard_ge
  rw [realize_metabelianFASentence_iff]
  refine ⟨realize_twoGenRankSentence_of_isProP_twoGen (isProP_freeMetabelianProP p)
    hgenM hfratt_card, xM, yM, ?_⟩
  let A : Subgroup (FreeMetabelianProP p) := (derivedSubgroup p).map qM
  have hqM_surj : Function.Surjective qM := QuotientGroup.mk'_surjective _
  have hA_norm : A.Normal := ⟨fun y hy g ↦ by
    obtain ⟨f, rfl⟩ := hqM_surj g
    obtain ⟨d, hd, rfl⟩ := hy
    exact ⟨f * d * f⁻¹, by simpa [mul_assoc] using (instNormal_derivedSubgroup p).conj_mem d hd f,
      by simp [map_mul, map_inv]⟩⟩
  have hA_car : (A : Set (FreeMetabelianProP p)) = twoGenCommSet Set.univ xM yM := by
    have hcomm_eq : A = ⁅(⊤ : Subgroup (FreeMetabelianProP p)),
        (⊤ : Subgroup (FreeMetabelianProP p))⁆ := by
      apply le_antisymm
      · rintro _ ⟨d, hd, rfl⟩
        have hle : derivedSubgroup p ≤
            (⁅(⊤ : Subgroup (FreeMetabelianProP p)),
              (⊤ : Subgroup (FreeMetabelianProP p))⁆).comap qM := by
          refine Subgroup.topologicalClosure_minimal _ ?_ ?_
          · rw [Subgroup.commutator_le]
            intro a _ b _
            rw [Subgroup.mem_comap, map_commutatorElement]
            exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
          · have hcl : IsClosed
                ((⁅(⊤ : Subgroup (FreeMetabelianProP p)),
                  (⊤ : Subgroup (FreeMetabelianProP p))⁆ :
                    Subgroup (FreeMetabelianProP p)) : Set (FreeMetabelianProP p)) := by
              rw [twoGenCommSet_eq_commutator (isProP_freeMetabelianProP p) hgenM ⊤ isClosed_univ]
              exact twoGenCommSet_isClosed_of_isClosed (⊤ : Subgroup _) isClosed_univ xM yM
            exact hcl.preimage QuotientGroup.continuous_mk
        exact hle hd
      · have hAcl : IsClosed (A : Set (FreeMetabelianProP p)) := by
          let _ : CompactSpace (derivedSubgroup p) :=
            isCompact_iff_compactSpace.mp (isClosed_derivedSubgroup p).isCompact
          have himg : (A : Set (FreeMetabelianProP p)) =
              Set.range (fun d : derivedSubgroup p ↦ qM d) := by
            ext z; simp [A]
          rw [himg]
          exact (isCompact_range (QuotientGroup.continuous_mk.comp continuous_subtype_val)).isClosed
        refine (Subgroup.topologicalClosure_minimal _ ?_ hAcl).trans'
          (Subgroup.le_topologicalClosure _)
        rw [Subgroup.commutator_le]
        intro a _ b _
        obtain ⟨fa, rfl⟩ := hqM_surj a
        obtain ⟨fb, rfl⟩ := hqM_surj b
        rw [← map_commutatorElement]
        exact ⟨⁅fa, fb⁆, Subgroup.le_topologicalClosure _
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)), rfl⟩
    rw [hcomm_eq, ← Subgroup.coe_top]
    exact twoGenCommSet_eq_commutator (isProP_freeMetabelianProP p) hgenM ⊤ isClosed_univ
  have hmemA_iff : ∀ f : freeProPTwo p, qM f ∈ A ↔ f ∈ derivedSubgroup p := by
    intro f
    constructor
    · rintro ⟨d, hd, hfd⟩
      have hker : f * d⁻¹ ∈ secondDerivedSubgroup p := by
        rw [← QuotientGroup.eq_one_iff]
        change qM (f * d⁻¹) = 1
        rw [map_mul, map_inv, hfd, mul_inv_cancel]
      have hprod : f = (f * d⁻¹) * d := by group
      rw [hprod]
      exact (derivedSubgroup p).mul_mem (secondDerivedSubgroup_le_derivedSubgroup p hker) hd
    · intro hf; exact ⟨f, hf, rfl⟩
  have hcoord_ex : ∀ a ∈ twoGenCommSet Set.univ xM yM,
      ∃ d : derivedSubgroup p, qM d = a := by
    intro a ha
    rw [← hA_car] at ha
    obtain ⟨d, hd, rfl⟩ := ha
    exact ⟨⟨d, hd⟩, rfl⟩
  let uD : derivedSubgroup p := ⟨commU p, commElem_mem_derived (genY p) (genX p)⟩
  let mkD (a b : freeProPTwo p) : derivedSubgroup p := ⟨commElem a b, commElem_mem_derived a b⟩
  have hinv_add : ∀ u v : derivedSubgroup p,
      metabelianCoords p (u⁻¹ * v) = 0 ↔ metabelianCoords p v = metabelianCoords p u := by
    intro u v
    rw [metabelianCoords_mul, add_eq_zero_iff_eq_neg]
    have hu : metabelianCoords p u + metabelianCoords p u⁻¹ = 0 := by
      rw [← metabelianCoords_mul, mul_inv_cancel]; simp [metabelianCoords]
    rw [eq_neg_of_add_eq_zero_right hu, neg_inj, eq_comm]
  have habX : abelianQuotTopEquiv p (genX p : AbelianQuot p) =
      Multiplicative.ofAdd (Pi.single 0 1) := by
    change freeProP.abelianizationEquiv p (Fin 2)
        ((freeProP.of 0 : freeProPTwo p) : TopologicalAbelianization (freeProP p (Fin 2))) = _
    rw [freeProP.abelianizationEquiv_mk, freeProP.exponentSum_of]
  have habY : abelianQuotTopEquiv p (genY p : AbelianQuot p) =
      Multiplicative.ofAdd (Pi.single 1 1) := by
    change freeProP.abelianizationEquiv p (Fin 2)
        ((freeProP.of 1 : freeProPTwo p) : TopologicalAbelianization (freeProP p (Fin 2))) = _
    rw [freeProP.abelianizationEquiv_mk, freeProP.exponentSum_of]
  refine ⟨⟨A, hA_norm, hA_car, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
    rw [← map_mul, ← map_mul]
    apply QuotientGroup.eq.mpr
    have hcomm : (d₁ * d₂)⁻¹ * (d₂ * d₁) = ⁅d₂⁻¹, d₁⁻¹⁆ := by simp [commutatorElement_def]; group
    rw [hcomm]
    exact Subgroup.le_topologicalClosure _
      (Subgroup.commutator_mem_commutator ((derivedSubgroup p).inv_mem hd₂)
        ((derivedSubgroup p).inv_mem hd₁))
  · exact ⟨commU p, commElem_mem_derived (genY p) (genX p),
      by simp [xM, yM, commU_def, map_commElem]⟩
  · intro g₁ g₂
    obtain ⟨f₁, rfl⟩ := hqM_surj g₁
    obtain ⟨f₂, rfl⟩ := hqM_surj g₂
    exact ⟨commElem f₁ f₂, commElem_mem_derived f₁ f₂, by simp [map_commElem]⟩
  · rintro _ ⟨d, hd, rfl⟩ hap
    rw [← map_pow] at hap
    have h0 : metabelianCoords p ((⟨d, hd⟩ : derivedSubgroup p) ^ p) = 0 :=
      (metabelianCoords_eq_zero_iff p _).mpr ((QuotientGroup.eq_one_iff _).mp hap)
    rw [metabelianCoords_pow] at h0
    have hd0 : metabelianCoords p ⟨d, hd⟩ = 0 := by
      have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      refine MvPowerSeries.ext fun e ↦ ?_
      have he := congrArg (MvPowerSeries.coeff e) h0
      simp only [map_smul, map_zero, smul_eq_mul] at he
      exact (mul_eq_zero.mp he).resolve_left hp_ne
    exact (QuotientGroup.eq_one_iff _).mpr ((metabelianCoords_eq_zero_iff p ⟨d, hd⟩).mp hd0)
  · intro g hg
    obtain ⟨f, rfl⟩ := hqM_surj g
    rw [← map_pow, hmemA_iff] at hg
    rw [hmemA_iff]
    have h0 : (p : ℕ) • (abelianQuotTopEquiv p (f : AbelianQuot p)).toAdd = 0 := by
      have hq1 : (f : AbelianQuot p) ^ p = 1 := by
        rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr hg
      have h1 := congrArg (fun u : AbelianQuot p ↦ (abelianQuotTopEquiv p u).toAdd) hq1
      simpa [map_pow, toAdd_pow] using h1
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p] ] at h0
    have h1 : (abelianQuotTopEquiv p (f : AbelianQuot p)).toAdd = 0 := by
      have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      refine funext fun i ↦ ?_
      have hi := congrFun h0 i
      simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
      exact (mul_eq_zero.mp hi).resolve_left hp_ne
    have hfab : (f : AbelianQuot p) = 1 :=
      (abelianQuotTopEquiv p).injective (Multiplicative.toAdd.injective (by simpa using h1))
    exact (QuotientGroup.eq_one_iff _).mp hfab
  · intro g
    obtain ⟨f, rfl⟩ := hqM_surj g
    let w := (abelianQuotTopEquiv p (f : AbelianQuot p)).toAdd
    let a : Fin p := ⟨(PadicInt.toZMod (w 0)).val, ZMod.val_lt _⟩
    let b : Fin p := ⟨(PadicInt.toZMod (w 1)).val, ZMod.val_lt _⟩
    have hdvd0 : (p : ℤ_[p]) ∣ w 0 - (a.1 : ℤ_[p]) :=
      (PadicInt.toZMod_eq_zero_iff_dvd _).mp <| by
        rw [map_sub, map_natCast, show a.1 = (PadicInt.toZMod (w 0)).val from rfl,
          ZMod.natCast_zmod_val, sub_self]
    have hdvd1 : (p : ℤ_[p]) ∣ w 1 - (b.1 : ℤ_[p]) :=
      (PadicInt.toZMod_eq_zero_iff_dvd _).mp <| by
        rw [map_sub, map_natCast, show b.1 = (PadicInt.toZMod (w 1)).val from rfl,
          ZMod.natCast_zmod_val, sub_self]
    obtain ⟨c₀, hc₀⟩ := hdvd0
    obtain ⟨c₁, hc₁⟩ := hdvd1
    obtain ⟨z_ab, hz_ab⟩ := (abelianQuotTopEquiv p).surjective
      (Multiplicative.ofAdd ![c₀, c₁])
    obtain ⟨fz, hfz⟩ := QuotientGroup.mk_surjective z_ab
    have hdiff : ((genX p ^ a.1 * genY p ^ b.1 * fz ^ p)⁻¹ * f) ∈ derivedSubgroup p := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_pow,
        QuotientGroup.mk_pow]
      apply (abelianQuotTopEquiv p).injective; apply Multiplicative.toAdd.injective
      simp only [map_mul, map_inv, map_pow, map_one, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_one,
        habX, habY, hfz, hz_ab, toAdd_ofAdd]
      apply funext; intro i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply]
      simp only [nsmul_eq_mul]
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.single_eq_same, mul_one,
          Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero]
        have hw0 : (abelianQuotTopEquiv p (f : AbelianQuot p)).toAdd 0 =
            (a.1 : ℤ_[p]) + (p : ℤ_[p]) * c₀ := by
          have : (abelianQuotTopEquiv p (f : AbelianQuot p)).toAdd = w := rfl
          rw [this, ← hc₀]; ring
        rw [hw0]; ring
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.single_eq_same,
          mul_one, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero]
        have hw1 : (abelianQuotTopEquiv p (f : AbelianQuot p)).toAdd 1 =
            (b.1 : ℤ_[p]) + (p : ℤ_[p]) * c₁ := by
          have : (abelianQuotTopEquiv p (f : AbelianQuot p)).toAdd = w := rfl
          rw [this, ← hc₁]; ring
        rw [hw1]; ring
    refine ⟨a, b, ?_⟩
    have hmem_fratt : qM ((genX p ^ a.1 * genY p ^ b.1)⁻¹ * f) ∈
        frattiniTwoGenSet p xM yM := by
      have heq_f : (genX p ^ a.1 * genY p ^ b.1)⁻¹ * f =
          fz ^ p * ((genX p ^ a.1 * genY p ^ b.1 * fz ^ p)⁻¹ * f) := by group
      rw [heq_f, map_mul, map_pow]
      have hd_mem : qM ((genX p ^ a.1 * genY p ^ b.1 * fz ^ p)⁻¹ * f) ∈
          twoGenCommSet Set.univ xM yM := by
        rw [← hA_car, SetLike.mem_coe, hmemA_iff]; exact hdiff
      obtain ⟨n₁, _, n₂, _, hn⟩ := hd_mem
      exact ⟨qM fz, n₁, n₂, by rw [hn, mul_assoc]⟩
    simpa [xM, yM, map_mul, map_pow, map_inv] using hmem_fratt
  · intro a b g hmem
    obtain ⟨f, rfl⟩ := hqM_surj g
    have hprod : qM (genX p ^ a.1 * genY p ^ b.1 * f ^ p) ∈ A := by
      simpa [xM, yM, map_mul, map_pow] using hmem
    rw [hmemA_iff] at hprod
    have hab_eq : (abelianQuotTopEquiv p ((genX p ^ a.1 * genY p ^ b.1 * f ^ p : freeProPTwo p) :
        AbelianQuot p)).toAdd = 0 := by
      have hq1 : ((genX p ^ a.1 * genY p ^ b.1 * f ^ p : freeProPTwo p) : AbelianQuot p) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hprod
      rw [hq1, map_one, toAdd_one]
    have ha0 : a.1 = 0 := by
      have h0 := congrArg (fun v : Fin 2 → ℤ_[p] ↦ PadicInt.toZMod (v 0)) hab_eq
      have h0' : (a.1 : ZMod p) = 0 := by
        simpa [map_mul, map_pow, toAdd_mul, toAdd_pow, habX, habY, CharP.cast_eq_zero] using h0
      exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff a.1 p).mp h0') a.isLt
    have hb0 : b.1 = 0 := by
      have h1 := congrArg (fun v : Fin 2 → ℤ_[p] ↦ PadicInt.toZMod (v 1)) hab_eq
      have h1' : (b.1 : ZMod p) = 0 := by
        simpa [map_mul, map_pow, toAdd_mul, toAdd_pow, habX, habY, CharP.cast_eq_zero] using h1
      exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff b.1 p).mp h1') b.isLt
    exact ⟨Fin.ext ha0, Fin.ext hb0⟩
  · intro a ha g
    obtain ⟨d, rfl⟩ := hcoord_ex a ha
    obtain ⟨f, rfl⟩ := hqM_surj g
    let Δf := iwasawaTwoMvPowerSeriesEquiv p
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (QuotientGroup.mk f)) - 1
    have hconst : MvPowerSeries.constantCoeff Δf = 0 := by
      dsimp only [Δf]
      rw [map_sub, map_one, constantCoeff_iwasawaTwoMvPowerSeriesEquiv_of, sub_self]
    obtain ⟨q₀, q₁, hq01⟩ := mvPowerSeries_sub_constantCoeff_eq_X0_mul_add_X1_mul p Δf
    rw [hconst, map_zero, sub_zero] at hq01
    obtain ⟨b₁, hb₁⟩ := metabelianCoords_surjective p (q₀ * metabelianCoords p d)
    obtain ⟨b₂, hb₂⟩ := metabelianCoords_surjective p (q₁ * metabelianCoords p d)
    refine ⟨qM b₁, ?_, qM b₂, ?_, ?_⟩
    · rw [← hA_car]; exact ⟨b₁, b₁.2, rfl⟩
    · rw [← hA_car]; exact ⟨b₂, b₂.2, rfl⟩
    · rw [← map_commElem, ← map_commElem, ← map_commElem, ← map_mul]
      apply QuotientGroup.eq.mpr
      change (((mkD (d : freeProPTwo p) f)⁻¹ *
          (mkD (b₁ : freeProPTwo p) (genX p) * mkD (b₂ : freeProPTwo p) (genY p)) :
          derivedSubgroup p) : freeProPTwo p) ∈ secondDerivedSubgroup p
      rw [← metabelianCoords_eq_zero_iff p, hinv_add, metabelianCoords_mul]
      dsimp only [mkD]
      rw [metabelianCoords_commElem_genX, metabelianCoords_commElem_genY,
        metabelianCoords_commElem, hb₁, hb₂]
      change MvPowerSeries.X 0 * (q₀ * metabelianCoords p d) +
          MvPowerSeries.X 1 * (q₁ * metabelianCoords p d) = Δf * metabelianCoords p d
      rw [hq01]; ring
  · intro a ha b₁ hb₁ b₂ hb₂ heq
    obtain ⟨da, rfl⟩ := hcoord_ex a ha
    obtain ⟨db₁, rfl⟩ := hcoord_ex b₁ hb₁
    obtain ⟨db₂, rfl⟩ := hcoord_ex b₂ hb₂
    have hq1 : qM (((uD⁻¹ * (da ^ p * mkD (db₁ : freeProPTwo p) (genX p) *
        mkD (db₂ : freeProPTwo p) (genY p)) : derivedSubgroup p) : freeProPTwo p)) = 1 := by
      dsimp only [uD, mkD]
      push_cast
      rw [map_mul, map_inv, map_mul, map_mul, map_pow, map_commElem, map_commElem,
        commU_def, map_commElem]
      exact inv_mul_eq_one.mpr (by simpa [xM, yM, mul_assoc] using heq)
    have h0 : metabelianCoords p
        (uD⁻¹ * (da ^ p * mkD (db₁ : freeProPTwo p) (genX p) *
          mkD (db₂ : freeProPTwo p) (genY p))) = 0 :=
      (metabelianCoords_eq_zero_iff p _).mpr ((QuotientGroup.eq_one_iff _).mp hq1)
    rw [hinv_add, metabelianCoords_mul, metabelianCoords_mul, metabelianCoords_pow] at h0
    dsimp only [uD, mkD] at h0
    rw [metabelianCoords_commU, metabelianCoords_commElem_genX,
      metabelianCoords_commElem_genY] at h0
    have hc0 := congrArg (MvPowerSeries.constantCoeff (R := ℤ_[p])) h0
    simp only [map_one, map_add, map_mul, MvPowerSeries.constantCoeff_X, zero_mul, add_zero] at hc0
    have hpsmul : (p : ℤ_[p]) • metabelianCoords p da =
        MvPowerSeries.C (p : ℤ_[p]) * metabelianCoords p da :=
      (Algebra.smul_def (p : ℤ_[p]) (metabelianCoords p da))
    rw [hpsmul, map_mul, MvPowerSeries.constantCoeff_C] at hc0
    exact PadicInt.p_nonunit (isUnit_iff_exists_inv.mpr ⟨_, hc0⟩)
  · intro m hm hcov
    obtain ⟨dm, rfl⟩ := hcoord_ex m hm
    suffices h0 : metabelianCoords p dm = 0 by
      exact (QuotientGroup.eq_one_iff _).mpr ((metabelianCoords_eq_zero_iff p dm).mp h0)
    refine coeff_eq_zero_of_dvd_all_one_add_X_pow p _ fun k hk ↦ ?_
    have hgk : genX p ^ k ∉ derivedSubgroup p := by
      intro hmem
      have h0 :
          (abelianQuotTopEquiv p ((genX p ^ k : freeProPTwo p) : AbelianQuot p)).toAdd = 0 := by
        rw [(QuotientGroup.eq_one_iff _).mpr hmem, map_one, toAdd_one]
      have h1 := congrArg (fun v : Fin 2 → ℤ_[p] ↦ v 0) h0
      simp only [QuotientGroup.mk_pow, map_pow, toAdd_pow, habX, toAdd_ofAdd, Pi.smul_apply,
        nsmul_eq_mul, Pi.single_eq_same, mul_one, Pi.zero_apply] at h1
      exact absurd (Nat.cast_eq_zero.mp h1) (by omega)
    have hgkA : qM (genX p ^ k) ∉ twoGenCommSet Set.univ xM yM := by
      rw [← hA_car, SetLike.mem_coe, hmemA_iff]; exact hgk
    obtain ⟨b, hb, hmb⟩ := hcov (qM (genX p ^ k)) hgkA
    obtain ⟨db, rfl⟩ := hcoord_ex b hb
    have hdiff : ((mkD (db : freeProPTwo p) (genX p ^ k))⁻¹ * dm : derivedSubgroup p).1 ∈
        secondDerivedSubgroup p := by
      apply (QuotientGroup.eq_one_iff _).mp
      change (qM (commElem (db : freeProPTwo p) (genX p ^ k)))⁻¹ * qM dm = 1
      rw [map_commElem, ← hmb, inv_mul_cancel]
    have hce := (metabelianCoords_eq_zero_iff p _).mpr hdiff
    rw [hinv_add] at hce
    dsimp only [mkD] at hce
    rw [metabelianCoords_commElem] at hce
    have hpow_of : iwasawaTwoMvPowerSeriesEquiv p
        (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (QuotientGroup.mk (genX p ^ k))) =
        (1 + MvPowerSeries.X (0 : Fin 2)) ^ k := by
      rw [QuotientGroup.mk_pow, map_pow, map_pow, iwasawaTwoMvPowerSeriesEquiv_genX]
    rw [hpow_of] at hce
    exact ⟨metabelianCoords p db, hce⟩
  · intro m hm hm1 g hgm
    obtain ⟨dm, rfl⟩ := hcoord_ex m hm
    obtain ⟨f, rfl⟩ := hqM_surj g
    rw [← hA_car, SetLike.mem_coe, hmemA_iff]
    by_contra hfD
    have hcomm1 : commElem (dm : freeProPTwo p) f ∈ secondDerivedSubgroup p := by
      apply (QuotientGroup.eq_one_iff _).mp
      change qM (commElem (dm : freeProPTwo p) f) = 1
      have h1 : (qM ↑dm)⁻¹ * ((qM f)⁻¹ * qM ↑dm * qM f) = 1 := by rw [hgm, inv_mul_cancel]
      rw [map_commElem, commElem_def]
      simpa [mul_assoc] using h1
    have hce := (metabelianCoords_eq_zero_iff p (mkD (dm : freeProPTwo p) f)).mpr hcomm1
    dsimp only [mkD] at hce
    rw [metabelianCoords_commElem] at hce
    rcases mul_eq_zero.mp hce with hf0 | hm0
    · have hfab1 : (QuotientGroup.mk f : AbelianQuot p) = 1 := by
        have h1 := (iwasawaTwoMvPowerSeriesEquiv p).injective
          ((sub_eq_zero.mp hf0).trans (map_one _).symm)
        have _ : IsClosed (derivedSubgroup p : Set (freeProPTwo p)) := isClosed_derivedSubgroup p
        let _ : TotallyDisconnectedSpace (AbelianQuot p) :=
          TauCeti.QuotientGroup.instTotallyDisconnectedSpace
        exact completedGroupAlgebra.of_injective ℤ_[p] (AbelianQuot p)
          (h1.trans (map_one _).symm)
      exact hfD ((QuotientGroup.eq_one_iff _).mp hfab1)
    · exact hm1 ((QuotientGroup.eq_one_iff _).mpr ((metabelianCoords_eq_zero_iff p dm).mp hm0))
  · intro g hg z hz heq
    obtain ⟨dz, rfl⟩ := hcoord_ex z hz
    obtain ⟨f, rfl⟩ := hqM_surj g
    have hq1 : qM (((uD⁻¹ * mkD (dz : freeProPTwo p) f : derivedSubgroup p) : freeProPTwo p)) =
        1 := by
      dsimp only [uD, mkD]
      push_cast
      rw [map_mul, map_inv, map_commElem, commU_def, map_commElem]
      exact inv_mul_eq_one.mpr (by simpa [xM, yM] using heq)
    have hce := (metabelianCoords_eq_zero_iff p (uD⁻¹ * mkD (dz : freeProPTwo p) f)).mpr
      ((QuotientGroup.eq_one_iff _).mp hq1)
    rw [hinv_add] at hce
    dsimp only [uD, mkD] at hce
    rw [metabelianCoords_commU, metabelianCoords_commElem] at hce
    have hc0 := congrArg (MvPowerSeries.constantCoeff (R := ℤ_[p])) hce.symm
    simp only [map_mul, map_sub, map_one, constantCoeff_iwasawaTwoMvPowerSeriesEquiv_of,
      sub_self, zero_mul] at hc0
    exact one_ne_zero hc0
  · intro a ha hax
    obtain ⟨da, rfl⟩ := hcoord_ex a ha
    have hq1 : qM ((mkD (da : freeProPTwo p) (genX p) : derivedSubgroup p) : freeProPTwo p) =
        1 := by
      dsimp only [mkD]; rw [map_commElem]; simpa [xM] using hax
    have hce := (metabelianCoords_eq_zero_iff p (mkD (da : freeProPTwo p) (genX p))).mpr
      ((QuotientGroup.eq_one_iff _).mp hq1)
    dsimp only [mkD] at hce
    rw [metabelianCoords_commElem_genX] at hce
    have hX0 : (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ_[p]) ≠ 0 := by
      intro h0; have := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) h0; simp at this
    exact (QuotientGroup.eq_one_iff _).mpr
      ((metabelianCoords_eq_zero_iff p da).mp ((mul_eq_zero.mp hce).resolve_left hX0))
  · intro a ha b hb hab
    obtain ⟨da, rfl⟩ := hcoord_ex a ha
    obtain ⟨db, rfl⟩ := hcoord_ex b hb
    have hq1 : qM ((((mkD (db : freeProPTwo p) (genY p))⁻¹ *
        mkD (da : freeProPTwo p) (genX p) : derivedSubgroup p) : freeProPTwo p)) = 1 := by
      dsimp only [mkD]; push_cast; rw [map_mul, map_inv, map_commElem, map_commElem]
      exact inv_mul_eq_one.mpr (by simpa [xM, yM] using hab.symm)
    have hce := (metabelianCoords_eq_zero_iff p
      ((mkD (db : freeProPTwo p) (genY p))⁻¹ * mkD (da : freeProPTwo p) (genX p))).mpr
      ((QuotientGroup.eq_one_iff _).mp hq1)
    rw [hinv_add] at hce
    dsimp only [mkD] at hce
    rw [metabelianCoords_commElem_genX, metabelianCoords_commElem_genY] at hce
    have hdecomp := divVar_mul_X_add_zeroVarHom (1 : Fin 2) (metabelianCoords p da)
    have hz0 : zeroVarHom (R := ℤ_[p]) 1 (metabelianCoords p da) *
        MvPowerSeries.X (0 : Fin 2) = 0 := by
      have h0 := congrArg (zeroVarHom (R := ℤ_[p]) 1) hce
      simp only [map_mul, zeroVarHom_X_self,
        zeroVarHom_X_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0
      rw [zero_mul, mul_comm] at h0; exact h0
    have hX0 : (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ_[p]) ≠ 0 := by
      intro h0; have := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) h0; simp at this
    have hz_eq : zeroVarHom (R := ℤ_[p]) 1 (metabelianCoords p da) = 0 :=
      (mul_eq_zero.mp hz0).resolve_right hX0
    rw [hz_eq, add_zero] at hdecomp
    let qc := divVar (1 : Fin 2) (metabelianCoords p da)
    obtain ⟨dc, hdc⟩ := metabelianCoords_surjective p qc
    have hX1 : (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℤ_[p]) ≠ 0 := by
      intro h0; have := congrArg (MvPowerSeries.coeff (Finsupp.single 1 1)) h0; simp at this
    have hdb_eq : metabelianCoords p db = MvPowerSeries.X (0 : Fin 2) * qc := by
      apply (mul_right_inj' hX1).mp
      calc
        MvPowerSeries.X 1 * metabelianCoords p db =
            MvPowerSeries.X 0 * (qc * MvPowerSeries.X 1) := by rw [← hce, hdecomp]
        _ = MvPowerSeries.X 1 * (MvPowerSeries.X 0 * qc) := by ring
    refine ⟨qM dc, ?_, ?_, ?_⟩
    · rw [← hA_car]; exact ⟨dc, dc.2, rfl⟩
    · rw [← map_commElem]; apply QuotientGroup.eq.mpr
      change (((da : derivedSubgroup p)⁻¹ * mkD (dc : freeProPTwo p) (genY p) :
        derivedSubgroup p) : freeProPTwo p) ∈ secondDerivedSubgroup p
      rw [← metabelianCoords_eq_zero_iff p, hinv_add]
      dsimp only [mkD]
      rw [metabelianCoords_commElem_genY, hdc, ← hdecomp]; ring
    · rw [← map_commElem]; apply QuotientGroup.eq.mpr
      change (((db : derivedSubgroup p)⁻¹ * mkD (dc : freeProPTwo p) (genX p) :
        derivedSubgroup p) : freeProPTwo p) ∈ secondDerivedSubgroup p
      rw [← metabelianCoords_eq_zero_iff p, hinv_add]
      dsimp only [mkD]
      rw [metabelianCoords_commElem_genX, hdc, hdb_eq]
  · intro a ha ⟨b₁, hb₁, b₂, hb₂, hp_eq⟩
    obtain ⟨da, rfl⟩ := hcoord_ex a ha
    obtain ⟨db₁, rfl⟩ := hcoord_ex b₁ hb₁
    obtain ⟨db₂, rfl⟩ := hcoord_ex b₂ hb₂
    have hq1 : qM ((((mkD (db₁ : freeProPTwo p) (genX p) *
        mkD (db₂ : freeProPTwo p) (genY p))⁻¹ * da ^ p : derivedSubgroup p) :
        freeProPTwo p)) = 1 := by
      dsimp only [mkD]; push_cast
      rw [map_mul, map_inv, map_mul, map_pow, map_commElem, map_commElem]
      exact inv_mul_eq_one.mpr (by simpa [xM, yM] using hp_eq.symm)
    have hce := (metabelianCoords_eq_zero_iff p
      ((mkD (db₁ : freeProPTwo p) (genX p) * mkD (db₂ : freeProPTwo p) (genY p))⁻¹ *
        da ^ p)).mpr ((QuotientGroup.eq_one_iff _).mp hq1)
    rw [hinv_add, metabelianCoords_pow, metabelianCoords_mul] at hce
    dsimp only [mkD] at hce
    rw [metabelianCoords_commElem_genX, metabelianCoords_commElem_genY] at hce
    have hc0 := congrArg (MvPowerSeries.constantCoeff (R := ℤ_[p])) hce
    simp only [map_add, map_mul, MvPowerSeries.constantCoeff_X, zero_mul, add_zero] at hc0
    have hpsmul : (p : ℤ_[p]) • metabelianCoords p da =
        MvPowerSeries.C (p : ℤ_[p]) * metabelianCoords p da :=
      Algebra.smul_def (p : ℤ_[p]) (metabelianCoords p da)
    rw [hpsmul, map_mul, MvPowerSeries.constantCoeff_C] at hc0
    have hconst0 : MvPowerSeries.constantCoeff (metabelianCoords p da) = 0 :=
      (mul_eq_zero.mp hc0).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)
    obtain ⟨q₀, q₁, hq01⟩ := mvPowerSeries_sub_constantCoeff_eq_X0_mul_add_X1_mul p
      (metabelianCoords p da)
    rw [hconst0, map_zero, sub_zero] at hq01
    obtain ⟨dc₁, hdc₁⟩ := metabelianCoords_surjective p q₀
    obtain ⟨dc₂, hdc₂⟩ := metabelianCoords_surjective p q₁
    refine ⟨qM dc₁, ?_, qM dc₂, ?_, ?_⟩
    · rw [← hA_car]; exact ⟨dc₁, dc₁.2, rfl⟩
    · rw [← hA_car]; exact ⟨dc₂, dc₂.2, rfl⟩
    · rw [← map_commElem, ← map_commElem, ← map_mul]
      apply QuotientGroup.eq.mpr
      change (((da : derivedSubgroup p)⁻¹ * (mkD (dc₁ : freeProPTwo p) (genX p) *
          mkD (dc₂ : freeProPTwo p) (genY p)) : derivedSubgroup p) : freeProPTwo p) ∈
        secondDerivedSubgroup p
      rw [← metabelianCoords_eq_zero_iff p, hinv_add, metabelianCoords_mul]
      dsimp only [mkD]
      rw [metabelianCoords_commElem_genX, metabelianCoords_commElem_genY, hdc₁, hdc₂, hq01]
  · intro a ha
    obtain ⟨da, rfl⟩ := hcoord_ex a ha
    let c₀ := MvPowerSeries.constantCoeff (metabelianCoords p da)
    let k : Fin p := ⟨(PadicInt.toZMod c₀).val, ZMod.val_lt _⟩
    have hdvd : (p : ℤ_[p]) ∣ c₀ - (k.1 : ℤ_[p]) :=
      (PadicInt.toZMod_eq_zero_iff_dvd _).mp <| by
        rw [map_sub, map_natCast, show k.1 = (PadicInt.toZMod c₀).val from rfl,
          ZMod.natCast_zmod_val, sub_self]
    obtain ⟨c_rem, hc_rem⟩ := hdvd
    obtain ⟨q₀, q₁, hq01⟩ := mvPowerSeries_sub_constantCoeff_eq_X0_mul_add_X1_mul p
      (metabelianCoords p da)
    obtain ⟨dz, hdz⟩ := metabelianCoords_surjective p (MvPowerSeries.C c_rem)
    obtain ⟨db₁, hdb₁⟩ := metabelianCoords_surjective p q₀
    obtain ⟨db₂, hdb₂⟩ := metabelianCoords_surjective p q₁
    refine ⟨k, qM dz, ?_, qM db₁, ?_, qM db₂, ?_, ?_⟩
    · rw [← hA_car]; exact ⟨dz, dz.2, rfl⟩
    · rw [← hA_car]; exact ⟨db₁, db₁.2, rfl⟩
    · rw [← hA_car]; exact ⟨db₂, db₂.2, rfl⟩
    · simp only [xM, yM, ← map_commElem, ← map_pow, ← map_mul]
      apply QuotientGroup.eq.mpr
      change (((da : derivedSubgroup p)⁻¹ * (uD ^ k.1 * dz ^ p *
          mkD (db₁ : freeProPTwo p) (genX p) * mkD (db₂ : freeProPTwo p) (genY p)) :
          derivedSubgroup p) : freeProPTwo p) ∈ secondDerivedSubgroup p
      rw [← metabelianCoords_eq_zero_iff p, hinv_add, metabelianCoords_mul, metabelianCoords_mul,
        metabelianCoords_mul, metabelianCoords_pow, metabelianCoords_pow]
      dsimp only [uD, mkD]
      rw [metabelianCoords_commU, hdz, metabelianCoords_commElem_genX, hdb₁,
        metabelianCoords_commElem_genY, hdb₂]
      have hc_eq : MvPowerSeries.C c₀ =
          (k.1 : ℤ_[p]) • (1 : MvPowerSeries (Fin 2) ℤ_[p]) +
            (p : ℤ_[p]) • MvPowerSeries.C c_rem := by
        refine MvPowerSeries.ext fun e ↦ ?_
        by_cases he : e = 0
        · subst he
          simp only [MvPowerSeries.coeff_C, ↓reduceIte, map_add, map_smul, MvPowerSeries.coeff_one,
            smul_eq_mul, mul_one]
          rw [← hc_rem]; ring
        · simp only [MvPowerSeries.coeff_C, map_add, map_smul, MvPowerSeries.coeff_one,
            he, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
      have hda_eq := sub_eq_iff_eq_add.mp hq01
      calc
        (k.1 : ℤ_[p]) • 1 + (p : ℤ_[p]) • MvPowerSeries.C c_rem +
            MvPowerSeries.X 0 * q₀ + MvPowerSeries.X 1 * q₁ =
            MvPowerSeries.X 0 * q₀ + MvPowerSeries.X 1 * q₁ + MvPowerSeries.C c₀ := by
          rw [hc_eq]; ring
        _ = metabelianCoords p da := hda_eq.symm

end ForwardFreeMetabelian

end Papers.arxiv_2505_04816
