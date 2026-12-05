module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, "Semigroup rings and algebraically independent sequences with respect to idempotents
in commutative semigroups", arXiv:2509.18724 (v1), https://arxiv.org/abs/2509.18724v1. Original
paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2509_18724/README.md. -/

public import Papers.arxiv_2509_18724.LowerConeAction

/-!
# General Bounds for Algebraic Zero-Sum Constants of Commutative Semigroups

Section 3 general upper and lower bounds, finiteness criteria, and finite-semigroup bounds of
Guoqing Wang, "Semigroup rings and algebraically independent sequences with respect to idempotents
in commutative semigroups" (`arXiv:2509.18724v1`).

## Main declarations

* `Papers.arxiv_2509_18724.lowerConeActionRingHom`,
  `Papers.arxiv_2509_18724.stabInActionRingHom`,
  `Papers.arxiv_2509_18724.stabInActionRingHom_eq_comp`: representations on $R[V_s]$ and lift
  identity $\varphi = \psi \circ \widetilde{\pi}_s$.
* `Papers.arxiv_2509_18724.schutzenbergerInv_le_enatAlgZeroSumConst`,
  `Papers.arxiv_2509_18724.iSup_schutzenbergerInv_le_enatAlgZeroSumConst`,
  `enatAlgZeroSumConst_le_iSup_epsilon_mul_relDavenport_add_schutzenbergerInv`,
  `Papers.arxiv_2509_18724.enatAlgZeroSumConst_between_iSup`: general Schützenberger lower bound
  and relative-Davenport upper bound in $\mathbb{N}\infty$.
* `Papers.arxiv_2509_18724.enatAlgZeroSumConst_lt_top_iff_of_bddAbove_relDavenport`,
  `Papers.arxiv_2509_18724.algZeroSumConst_between_sSup_of_bddAbove_relDavenport`,
  `Papers.arxiv_2509_18724.enatAlgZeroSumConst_lt_top_iff_of_davenportConstant_quotient_lt_top`,
  `Papers.arxiv_2509_18724.algZeroSumConst_between_sSup_of_davenportConstant_quotient_lt_top`,
  `Papers.arxiv_2509_18724.enatAlgZeroSumConst_lt_top_iff_forall_of_finite`,
  `Papers.arxiv_2509_18724.algZeroSumConst_between_sup_of_fintype`: finiteness characterizations
  and natural-number bounds.
* `Papers.arxiv_2509_18724.finite_enatAlgZeroSumConst_lt_top_and_bounds`: four-term bound chain
  for finite commutative semigroups over splitting fields or prime-power characteristic fields.

## Source correspondence

`Semigroupring.tex` (`arXiv:2509.18724v1`):
, `\eqref{equation represen1}`,
`\eqref{equation represen2}`, `\eqref{equation composite}`, , and
.

## Formalization notes

*  and :
  for infinite periodic commutative semigroups $S$, the source states pointwise finiteness
  $\forall a \in S,\, d(\Gamma(H_a), R) < \infty$ in place of uniform boundedness
  $\sup_{a \in S} d(\Gamma(H_a), R) < \infty$ (see `DisjointZModSemigroup` in
  `Papers.arxiv_2509_18724.FinitenessExamples` and `## Formalization Notes` in
  `Papers/arxiv_2509_18724/README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2509_18724

open AddCommSemigroup

private lemma univ_nonempty_of_pos {n : ℕ} (h : 0 < n) :
    (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩

private lemma isIdempotentElem_finsetSum_idemp_local {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {t : ℕ} (ht : 0 < t) (g : Fin t → S) :
    IsIdempotentElem (Multiplicative.ofAdd
      (finsetSum Finset.univ (univ_nonempty_of_pos ht) (fun i ↦ AddSemigroup.idemp hP (g i)))) := by
  rw [← idemp_finsetSum hP]; exact AddSemigroup.isIdempotentElem_idemp hP _

section Representations

private lemma mapDomain_linear_smul {R α : Type*} [CommRing R] (f : α → α) (r : R)
    (x : AddMonoidAlgebra R α) :
    AddMonoidAlgebra.mapDomain f (r • x) = r • AddMonoidAlgebra.mapDomain f x := by
  ext a; simp only [AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_ofCoeff]; rw [Finsupp.mapDomain_smul]

private lemma mapDomain_comp_eq {R α : Type*} [CommRing R] (f g : α → α)
    (x : AddMonoidAlgebra R α) : AddMonoidAlgebra.mapDomain (f ∘ g) x =
      AddMonoidAlgebra.mapDomain f (AddMonoidAlgebra.mapDomain g x) := by
  ext a; simp only [AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff]
  rw [Finsupp.mapDomain_comp]

private lemma mapDomain_id_eq {R α : Type*} [CommRing R] (x : AddMonoidAlgebra R α) :
    AddMonoidAlgebra.mapDomain id x = x := by ext a; simp [AddMonoidAlgebra.mapDomain]

/-- Representation $\psi : R[\Gamma(H_s)] \to+* \mathrm{End}_R(R[V_s])$ induced by the action
`lowerConeMulAction` of $\Gamma(H_s)$ on $V_s = \{x \in S \mid x \preceq_{\mathcal{H}} s\}$. -/
@[no_expose] noncomputable def lowerConeActionRingHom (S R : Type*) [AddCommSemigroup S]
    [CommRing R] (s : S) :
    AddMonoidAlgebra R (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd s))) →+*
      Module.End R (AddMonoidAlgebra R ↥(lowerConeAddSubsemigroup s)) :=
  let G := Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd s)
  let V := ↥(lowerConeAddSubsemigroup s)
  let smulFun (g : G) (v : V) : V :=
    ⟨(g • (⟨v.1, mem_lowerConeAddSubsemigroup_iff.mp v.2⟩ : {x : S // x ∈ lowerCone s})).1,
      mem_lowerConeAddSubsemigroup_iff.mpr
        (g • (⟨v.1, mem_lowerConeAddSubsemigroup_iff.mp v.2⟩ : {x : S // x ∈ lowerCone s})).2⟩
  let toEnd : Multiplicative (Additive G) →* Module.End R (AddMonoidAlgebra R V) :=
    { toFun := fun g ↦
        { toFun := AddMonoidAlgebra.mapDomain (smulFun g.toAdd.toMul),
          map_add' := AddMonoidAlgebra.mapDomain_add _, map_smul' := mapDomain_linear_smul _ }
      map_one' := by
        have hid : smulFun (1 : Multiplicative (Additive G)).toAdd.toMul = id := by
          funext v; apply Subtype.ext; exact congrArg Subtype.val (one_smul G
            (⟨v.1, mem_lowerConeAddSubsemigroup_iff.mp v.2⟩ : {x : S // x ∈ lowerCone s}))
        rw [hid]; exact LinearMap.ext fun x ↦ mapDomain_id_eq x
      map_mul' := fun g₁ g₂ ↦ by
        have hcomp : smulFun (g₁ * g₂).toAdd.toMul =
            smulFun g₁.toAdd.toMul ∘ smulFun g₂.toAdd.toMul := by
          funext v; apply Subtype.ext; exact congrArg Subtype.val (mul_smul g₁.toAdd.toMul
            g₂.toAdd.toMul (⟨v.1, mem_lowerConeAddSubsemigroup_iff.mp v.2⟩ :
              {x : S // x ∈ lowerCone s}))
        rw [hcomp]; exact LinearMap.ext fun x ↦ mapDomain_comp_eq _ _ x }
  (AddMonoidAlgebra.lift R (Module.End R (AddMonoidAlgebra R V)) (Additive G) toEnd).toRingHom

@[simp] theorem lowerConeActionRingHom_single (S R : Type*) [AddCommSemigroup S] [CommRing R]
    (s : S) (γ : Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd s))) (r : R)
    (v : ↥(lowerConeAddSubsemigroup s)) (b : R) :
    lowerConeActionRingHom S R s (AddMonoidAlgebra.single γ r) (AddMonoidAlgebra.single v b) =
      AddMonoidAlgebra.single ⟨(γ.toMul • (⟨v.1, mem_lowerConeAddSubsemigroup_iff.mp v.2⟩ :
        {x : S // x ∈ lowerCone s})).1, mem_lowerConeAddSubsemigroup_iff.mpr (γ.toMul •
          (⟨v.1, mem_lowerConeAddSubsemigroup_iff.mp v.2⟩ : {x : S // x ∈ lowerCone s})).2⟩
        (r * b) := by
  change (AddMonoidAlgebra.lift R (Module.End R (AddMonoidAlgebra R _)) (Additive _) _
    (AddMonoidAlgebra.single γ r)) (AddMonoidAlgebra.single v b) = _
  rw [AddMonoidAlgebra.lift_single, LinearMap.smul_apply]
  change r • AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single v b) = _
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.smul_single, smul_eq_mul]; rfl

/-- Representation $\varphi : R[\mathrm{St}(H_s)] \to_{\mathrm{n}}+* \mathrm{End}_R(R[V_s])$
induced by translation $(c, v) \mapsto c + v$ on $V_s$. -/
@[no_expose] noncomputable def stabInActionRingHom (S R : Type*) [AddCommSemigroup S] [CommRing R]
    (s : S) : AddMonoidAlgebra R ↥(stabInAddSubsemigroup S
      (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd s))) →ₙ+*
      Module.End R (AddMonoidAlgebra R ↥(lowerConeAddSubsemigroup s)) :=
  let N := stabInAddSubsemigroup S
    (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd s))
  let V := ↥(lowerConeAddSubsemigroup s)
  let toEnd : Multiplicative ↥N →ₙ* Module.End R (AddMonoidAlgebra R V) :=
    { toFun := fun g ↦
        { toFun := AddMonoidAlgebra.mapDomain
            (fun v : V ↦ ⟨g.toAdd.1 + v.1, add_mem_lowerCone_left g.toAdd.1 v.2⟩),
          map_add' := AddMonoidAlgebra.mapDomain_add _, map_smul' := mapDomain_linear_smul _ }
      map_mul' := fun g₁ g₂ ↦ by
        have hcomp : (fun v : V ↦ (⟨(g₁ * g₂).toAdd.1 + v.1,
              add_mem_lowerCone_left _ v.2⟩ : V)) =
            (fun v : V ↦ (⟨g₁.toAdd.1 + v.1, add_mem_lowerCone_left _ v.2⟩ : V)) ∘
            (fun v : V ↦ (⟨g₂.toAdd.1 + v.1, add_mem_lowerCone_left _ v.2⟩ : V)) := by
          funext v; apply Subtype.ext; exact add_assoc _ _ _
        rw [hcomp]; exact LinearMap.ext fun x ↦ mapDomain_comp_eq _ _ x }
  let F := AddMonoidAlgebra.liftMagma R toEnd
  { toFun := F, map_zero' := F.map_zero, map_add' := F.map_add, map_mul' := F.map_mul }

private lemma liftMagma_single_eq {R M A : Type*} [CommRing R] [Add M] [Ring A] [Algebra R A]
    (f : Multiplicative M →ₙ* A) (g : M) (r : R) :
    AddMonoidAlgebra.liftMagma R f (AddMonoidAlgebra.single g r) =
      r • f (Multiplicative.ofAdd g) := by rw [AddMonoidAlgebra.liftMagma_apply_apply]; simp

@[simp] theorem stabInActionRingHom_single (S R : Type*) [AddCommSemigroup S] [CommRing R]
    (s : S) (g : ↥(stabInAddSubsemigroup S (Multiplicative.toAdd '' Semigroup.greenHClass
      (Multiplicative.ofAdd s)))) (r : R) (v : ↥(lowerConeAddSubsemigroup s)) (b : R) :
    stabInActionRingHom S R s (AddMonoidAlgebra.single g r) (AddMonoidAlgebra.single v b) =
      AddMonoidAlgebra.single ⟨g.1 + v.1, add_mem_lowerCone_left g.1 v.2⟩ (r * b) := by
  let L : Module.End R (AddMonoidAlgebra R ↥(lowerConeAddSubsemigroup s)) :=
    { toFun := AddMonoidAlgebra.mapDomain (fun w : ↥(lowerConeAddSubsemigroup s) ↦
        ⟨g.1 + w.1, add_mem_lowerCone_left g.1 w.2⟩),
      map_add' := AddMonoidAlgebra.mapDomain_add _, map_smul' := mapDomain_linear_smul _ }
  have hL : stabInActionRingHom S R s (AddMonoidAlgebra.single g r) = r • L := by
    dsimp only [stabInActionRingHom]; exact liftMagma_single_eq _ g r
  rw [hL, LinearMap.smul_apply]
  change r • AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single v b) = _
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.smul_single, smul_eq_mul]

/-- Representation lift identity $\varphi = \psi \circ \widetilde{\pi}_s$ on $R[V_s]$. -/
theorem stabInActionRingHom_eq_comp (S R : Type*) [AddCommSemigroup S] [CommRing R] (s : S) :
    stabInActionRingHom S R s = (lowerConeActionRingHom S R s).toNonUnitalRingHom.comp
      (stabInAddMonoidAlgebraRingHom S R s) := by
  refine NonUnitalRingHom.ext fun f ↦ ?_
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single g r =>
    refine LinearMap.ext fun y ↦ ?_
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | single v b =>
      rw [NonUnitalRingHom.comp_apply]
      change stabInActionRingHom S R s (AddMonoidAlgebra.single g r) (AddMonoidAlgebra.single v b) =
        lowerConeActionRingHom S R s (stabInAddMonoidAlgebraRingHom S R s
          (AddMonoidAlgebra.single g r)) (AddMonoidAlgebra.single v b)
      rw [stabInAddMonoidAlgebraRingHom_single, stabInActionRingHom_single,
        lowerConeActionRingHom_single]
      congr 1; apply Subtype.ext; congr 1; apply Subtype.ext; rw [stabInSchutzenbergerAddHom_apply]
      exact (lowerConeMulAction_smul_of_mem_stabIn g.2
        ⟨v.1, mem_lowerConeAddSubsemigroup_iff.mp v.2⟩).symm

private def subsemigroupValAddHom {S : Type*} [AddSemigroup S] (W : AddSubsemigroup S) :
    ↥W →ₙ+ S where toFun := Subtype.val; map_add' _ _ := rfl

private lemma mapDomain_lowerConeAction_eq_mul {S R : Type*} [AddCommSemigroup S] [CommRing R]
    (s : S) (f : AddMonoidAlgebra R ↥(stabInAddSubsemigroup S
      (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd s))))
    (y : AddMonoidAlgebra R ↥(lowerConeAddSubsemigroup s)) :
    AddMonoidAlgebra.mapDomainNonUnitalRingHom R
        (subsemigroupValAddHom (lowerConeAddSubsemigroup s)) (stabInActionRingHom S R s f y) =
      AddMonoidAlgebra.mapDomainNonUnitalRingHom R (subsemigroupValAddHom (stabInAddSubsemigroup S
        (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd s)))) f *
      AddMonoidAlgebra.mapDomainNonUnitalRingHom R
        (subsemigroupValAddHom (lowerConeAddSubsemigroup s)) y := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, add_mul]; rw [h₁, h₂]
  | single g r =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, mul_add]; rw [h₁, h₂]
    | single v b =>
      simp only [stabInActionRingHom_single, AddMonoidAlgebra.mapDomainNonUnitalRingHom_apply,
        AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single]; rfl

end Representations

section LowerAndUpperBounds
attribute [local instance] schutzenbergerGroupCommGroup

private def toWithOneAddHom (S : Type*) [AddSemigroup S] :
    S →ₙ+ Additive (WithOne (Multiplicative S)) where
  toFun x := Additive.ofMul (WithOne.coe (Multiplicative.ofAdd x)); map_add' _ _ := rfl

private lemma finsetProd_single_sub_single_aux {S R : Type*} [AddCommSemigroup S] [CommRing R]
    {m : ℕ} (hm : 0 < m) (T e : Fin m → S) (a : Fin m → R) :
    finsetProd Finset.univ (univ_nonempty_of_pos hm)
        (fun i ↦ AddMonoidAlgebra.single (T i) (1 : R) - AddMonoidAlgebra.single (e i) (a i)) =
      ∑ I : Finset (Fin m), AddMonoidAlgebra.single
        (finsetSum Finset.univ (univ_nonempty_of_pos hm) (fun i ↦ if i ∈ I then e i else T i))
        ((-1 : R) ^ I.card * ∏ i ∈ I, a i) := by
  classical
  apply AddMonoidAlgebra.mapDomain_injective (R := R) (f := toWithOneAddHom S)
    fun _ _ h ↦ Multiplicative.ofAdd.injective (WithOne.coe_inj.mp (Additive.ofMul.injective h))
  change AddMonoidAlgebra.mapDomainNonUnitalRingHom R (toWithOneAddHom S) _ =
    AddMonoidAlgebra.mapDomainNonUnitalRingHom R (toWithOneAddHom S) _
  rw [map_finsetProd, finsetProd_eq_prod, map_sum]
  simp only [AddMonoidAlgebra.mapDomainNonUnitalRingHom_apply, map_sub,
    AddMonoidAlgebra.mapDomain_single]
  have hrew : ∀ i : Fin m, AddMonoidAlgebra.single (toWithOneAddHom S (T i)) (1 : R) -
      AddMonoidAlgebra.single (toWithOneAddHom S (e i)) (a i) = AddMonoidAlgebra.single
        (toWithOneAddHom S (e i)) (-a i) + AddMonoidAlgebra.single (toWithOneAddHom S (T i)) 1 :=
    fun i ↦ by rw [AddMonoidAlgebra.single_neg, sub_eq_neg_add]
  simp_rw [hrew, Fintype.prod_add]; refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [AddMonoidAlgebra.prod_single, AddMonoidAlgebra.prod_single,
    AddMonoidAlgebra.single_mul_single, Finset.prod_const_one, mul_one, Finset.prod_neg]
  congr 1; rw [AddCommSemigroup.map_finsetSum, finsetSum_eq_sum,
    ← Finset.sum_add_sum_compl I (fun i ↦ toWithOneAddHom S (if i ∈ I then e i else T i))]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ hi ↦ by simp [hi])
    (Finset.sum_congr rfl fun _ hi ↦ by simp [Finset.mem_compl.mp hi])

/-- For every element $a \in S$, $d(\Gamma(H_a), R) \le d(S, R)$. -/
theorem schutzenbergerInv_le_enatAlgZeroSumConst {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (R : Type*) [CommRing R] (a : S) :
    schutzenbergerInv S R hP a ≤ enatAlgZeroSumConst S R hP := by
  by_cases hSt : (stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty
  · rw [schutzenbergerInv_of_stabIn_nonempty S R hP hSt, AddCommGroup.enatAlgZeroSumConst_def]
    refine iSup₂_le fun n hn ↦ ?_; rcases hn with rfl | ⟨γ, hγ⟩
    · exact zero_le
    · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · exact zero_le
      · choose g hg using fun i ↦ stabInSchutzenbergerAddHom_surjective hSt (γ i)
        let N := stabInAddSubsemigroup S
          (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd a))
        have hg_free : IsAlgZeroSumFree R (isPeriodic_addSubsemigroup hP N) hn_pos g :=
          fun c hprod ↦ by
            apply hγ c; have hmap := congrArg (stabInAddMonoidAlgebraRingHom S R a) hprod
            rw [map_zero, map_finsetProd] at hmap
            have hrew : finsetProd Finset.univ (univ_nonempty_of_pos hn_pos)
                (fun i ↦ stabInAddMonoidAlgebraRingHom S R a
                  (AddMonoidAlgebra.single (g i) (1 : R) - AddMonoidAlgebra.single
                    (AddSemigroup.idemp (isPeriodic_addSubsemigroup hP N) (g i)) (c i).1)) =
                ∏ i : Fin n, (AddMonoidAlgebra.single (γ i) (1 : R) - AddMonoidAlgebra.single
                  (0 : Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a)))
                  (c i).1) := by
              rw [← finsetProd_eq_prod]
              refine finsetProd_congr (univ_nonempty_of_pos hn_pos) (univ_nonempty_of_pos hn_pos)
                rfl fun i _ ↦ ?_
              rw [stabInAddMonoidAlgebraRingHom_single_sub_idemp R hP (g i) (c i).1, hg i]
            exact hrew ▸ hmap
        exact le_enatAlgZeroSumConst_of_isAlgZeroSumFree
          (hg_free.map_of_injective (subsemigroupValAddHom N) Subtype.val_injective)
  · rw [schutzenbergerInv_of_not_stabIn_nonempty S R hP hSt]; exact zero_le

/-- Supremum lower bound $\sup_{a \in S} d(\Gamma(H_a), R) \le d(S, R)$. -/
theorem iSup_schutzenbergerInv_le_enatAlgZeroSumConst {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (R : Type*) [CommRing R] :
    (⨆ a : S, schutzenbergerInv S R hP a) ≤ enatAlgZeroSumConst S R hP :=
  iSup_le fun a ↦ schutzenbergerInv_le_enatAlgZeroSumConst hP R a

private lemma sdiff_nonempty_of_ne_univ {m : ℕ} {I : Finset (Fin m)} (h : I ≠ Finset.univ) :
    (Finset.univ \ I).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hJe ↦
  h (Finset.eq_univ_of_forall fun i ↦ (Finset.sdiff_eq_empty_iff_subset.mp hJe) (Finset.mem_univ i))

private lemma finsetSum_univ_ite_sdiff {S : Type*} [AddCommSemigroup S] {m : ℕ} (hm : 0 < m)
    {I : Finset (Fin m)} (hI : I.Nonempty) (hJ : (Finset.univ \ I).Nonempty) (f g : Fin m → S) :
    finsetSum Finset.univ (univ_nonempty_of_pos hm) (fun i ↦ if i ∈ I then f i else g i) =
      finsetSum I hI f + finsetSum (Finset.univ \ I) hJ g := by
  classical
  rw [finsetSum_congr (univ_nonempty_of_pos hm) (hI.mono Finset.subset_union_left)
      (Finset.union_sdiff_of_subset (Finset.subset_univ I)).symm fun _ _ ↦ rfl,
    finsetSum_union_of_disjoint hI hJ disjoint_sdiff_self_right]
  exact congrArg₂ (· + ·) (finsetSum_congr hI hI rfl fun _ hi ↦ by simp [hi])
    (finsetSum_congr hJ hJ rfl fun _ hi ↦ by simp [(Finset.mem_sdiff.mp hi).2])

private lemma equivFin_emb_map {ℓ : ℕ} (I₀ : Finset (Fin ℓ)) :
    Finset.univ.map ⟨fun k : Fin I₀.card ↦ ((Finset.equivFin I₀).symm k).1,
      Subtype.val_injective.comp (Finset.equivFin I₀).symm.injective⟩ = I₀ := by
  ext i; simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ ((Finset.equivFin I₀).symm k).2,
    fun hi ↦ ⟨(Finset.equivFin I₀) ⟨i, hi⟩, by simp⟩⟩

private lemma idemp_mem_stabIn_greenHClass {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (a : S) :
    AddSemigroup.idemp hP a ∈ stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd (AddSemigroup.idemp hP a))) := by
  rw [mem_stabIn_iff]; rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hy, congrArg Multiplicative.toAdd
    ((AddSemigroup.isIdempotentElem_idemp hP a).mul_eq_right_of_greenRLE hy.greenR.1).symm⟩

private lemma greenJ_ofAdd_iff_greenH' {S : Type*} [AddCommSemigroup S] {x y : S} :
    Semigroup.GreenJ (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔
      Semigroup.GreenH (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) := by
  have hJL : ∀ u v : S, Semigroup.GreenJLE (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) ↔
      Semigroup.GreenLLE (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) := fun u v ↦ by
    simp only [Semigroup.greenJLE_iff, Semigroup.greenLLE_iff]
    exact ⟨fun ⟨p, q, hpq⟩ ↦ ⟨p * q, by rw [mul_assoc, mul_comm q _, ← mul_assoc, hpq]⟩,
      fun ⟨p, hp⟩ ↦ ⟨p, 1, by rw [mul_one, hp]⟩⟩
  have hLR : ∀ u v : S, Semigroup.GreenLLE (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) ↔
      Semigroup.GreenRLE (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) := fun u v ↦ by
    simp only [Semigroup.greenLLE_iff, Semigroup.greenRLE_iff]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, by rw [mul_comm, hp]⟩, fun ⟨p, hp⟩ ↦ ⟨p, by rw [mul_comm, hp]⟩⟩
  rw [Semigroup.greenJ_iff, Semigroup.greenH_iff, Semigroup.greenL_iff, Semigroup.greenR_iff,
    hJL x y, hJL y x]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, ⟨(hLR x y).mp h1, (hLR y x).mp h2⟩⟩, fun ⟨hL, _⟩ ↦ hL⟩

private lemma idemp_sum_add_idemp_eq {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {m : ℕ} (hm : 0 < m) (T : Fin m → S)
    (i : Fin m) :
    finsetSum Finset.univ (univ_nonempty_of_pos hm) (fun j ↦ AddSemigroup.idemp hP (T j)) +
        AddSemigroup.idemp hP (T i) =
      finsetSum Finset.univ (univ_nonempty_of_pos hm) (fun j ↦ AddSemigroup.idemp hP (T j)) := by
  classical
  by_cases hE : Finset.univ.erase i = ∅
  · have hu : (Finset.univ : Finset (Fin m)) = {i} := by
      ext j; rw [Finset.mem_singleton]; refine ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ j⟩
      by_contra hji
      exact Finset.notMem_empty j (hE ▸ Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    rw [finsetSum_congr _ (Finset.singleton_nonempty i) hu (fun _ _ ↦ rfl), finsetSum_singleton,
      AddSemigroup.idemp_add_self]
  · have hne := Finset.nonempty_iff_ne_empty.mpr hE
    rw [finsetSum_congr _ (Finset.insert_nonempty i _)
        (Finset.insert_erase (Finset.mem_univ i)).symm (fun _ _ ↦ rfl),
      finsetSum_insert hne (Finset.notMem_erase i Finset.univ),
      add_comm _ (finsetSum _ hne _), add_assoc, AddSemigroup.idemp_add_self, add_comm]

private lemma finsetSum_const_idemp {ι S : Type*} [AddCommSemigroup S] (I : Finset ι)
    (hI : I.Nonempty) {e : S} (he : IsIdempotentElem (Multiplicative.ofAdd e)) :
    finsetSum I hI (fun _ ↦ e) = e := by
  rw [finsetSum_const]; exact AddSemigroup.posNsmul_eq_of_isIdempotentElem he _

private lemma prod_sub_idemp_eq_prod_add_sum_idemp {S R : Type*} [AddCommSemigroup S] [CommRing R]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {ℓ : ℕ} (hℓ : 0 < ℓ) (T : Fin ℓ → S)
    (heps : epsilon hP (finsetSum Finset.univ (univ_nonempty_of_pos hℓ) T) = 0) (c : Fin ℓ → R) :
    let e := finsetSum Finset.univ (univ_nonempty_of_pos hℓ) (fun i ↦ AddSemigroup.idemp hP (T i))
    finsetProd Finset.univ (univ_nonempty_of_pos hℓ)
        (fun i ↦ AddMonoidAlgebra.single (T i) (1 : R) -
          AddMonoidAlgebra.single (AddSemigroup.idemp hP (T i)) (c i)) =
      finsetProd Finset.univ (univ_nonempty_of_pos hℓ)
        (fun i ↦ AddMonoidAlgebra.single (e + T i) (1 : R) - AddMonoidAlgebra.single e (c i)) := by
  classical
  intro e
  have he_idem : IsIdempotentElem (Multiplicative.ofAdd e) :=
    isIdempotentElem_finsetSum_idemp_local hP hℓ T
  have he_add : e + e = e := Multiplicative.ofAdd.injective he_idem.eq
  rw [finsetProd_single_sub_single_aux hℓ T (fun i ↦ AddSemigroup.idemp hP (T i)) c,
    finsetProd_single_sub_single_aux hℓ (fun i ↦ e + T i) (fun _ ↦ e) c]
  refine Finset.sum_congr rfl fun I _ ↦ ?_; congr 1
  by_cases hIu : I = Finset.univ
  · subst hIu
    have hL : finsetSum Finset.univ (univ_nonempty_of_pos hℓ) (fun i ↦ if i ∈
        (Finset.univ : Finset (Fin ℓ)) then AddSemigroup.idemp hP (T i) else T i) = e :=
      finsetSum_congr _ _ rfl fun _ _ ↦ by simp
    have hR : finsetSum Finset.univ (univ_nonempty_of_pos hℓ) (fun i ↦ if i ∈
        (Finset.univ : Finset (Fin ℓ)) then e else e + T i) = e := by
      have h1 : finsetSum Finset.univ (univ_nonempty_of_pos hℓ) (fun i ↦ if i ∈
          (Finset.univ : Finset (Fin ℓ)) then e else e + T i) =
          finsetSum Finset.univ (univ_nonempty_of_pos hℓ) (fun _ ↦ e) :=
        finsetSum_congr _ _ rfl fun _ _ ↦ by simp
      rw [h1, finsetSum_const_idemp _ _ he_idem]
    rw [hL, hR]
  · let J := Finset.univ \ I; have hJ : J.Nonempty := sdiff_nonempty_of_ne_univ hIu
    let x := finsetSum Finset.univ (univ_nonempty_of_pos hℓ)
      (fun i ↦ if i ∈ I then AddSemigroup.idemp hP (T i) else T i)
    have hx_mem : Multiplicative.ofAdd x ∈ Semigroup.greenHClass (Multiplicative.ofAdd e) := by
      have hrew : finsetSum Finset.univ (univ_nonempty_of_pos hℓ)
          (fun i ↦ if i ∈ J then T i else AddSemigroup.idemp hP (T i)) = x :=
        finsetSum_congr _ _ rfl fun i _ ↦ by
          by_cases hi : i ∈ I
          · have hiJ : i ∉ J := fun hm ↦ (Finset.mem_sdiff.mp hm).2 hi; simp [hi, hiJ]
          · have hiJ : i ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩; simp [hi, hiJ]
      exact hrew ▸ (subSum_idemp_mem_greenHClass_sum_idemp hP hℓ T heps J).2
    have hex : e + x = x :=
      congrArg Multiplicative.toAdd (he_idem.mul_eq_right_of_greenRLE hx_mem.greenR.1)
    change x = _; rw [← hex]
    rcases I.eq_empty_or_nonempty with rfl | hI
    · have hxs : x = finsetSum Finset.univ (univ_nonempty_of_pos hℓ) T :=
        finsetSum_congr _ _ rfl fun _ _ ↦ by simp
      have hrs : finsetSum Finset.univ (univ_nonempty_of_pos hℓ)
          (fun i ↦ if i ∈ (∅ : Finset (Fin ℓ)) then e else e + T i) =
          finsetSum Finset.univ (univ_nonempty_of_pos hℓ) (fun _ ↦ e) +
            finsetSum Finset.univ (univ_nonempty_of_pos hℓ) T := by
        rw [← finsetSum_add]; exact finsetSum_congr _ _ rfl fun _ _ ↦ by simp
      rw [hxs, hrs, finsetSum_const_idemp _ _ he_idem]
    · have he_split : e = finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i)) +
          finsetSum J hJ (fun i ↦ AddSemigroup.idemp hP (T i)) := by
        dsimp only [e]; rw [← finsetSum_univ_ite_sdiff hℓ hI hJ
          (fun i ↦ AddSemigroup.idemp hP (T i)) (fun i ↦ AddSemigroup.idemp hP (T i))]
        exact finsetSum_congr _ _ rfl fun _ _ ↦ by simp
      have hI_idem := AddSemigroup.isIdempotentElem_idemp hP (finsetSum I hI T)
      rw [idemp_finsetSum hP I hI T] at hI_idem
      have hI_add : finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i)) +
          finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i)) =
          finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i)) :=
        Multiplicative.ofAdd.injective hI_idem.eq
      have heI : e + finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i)) = e := by
        calc e + finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i))
            = (finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i)) +
                finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i))) +
                finsetSum J hJ (fun i ↦ AddSemigroup.idemp hP (T i)) := by rw [he_split]; ac_rfl
          _ = e := by rw [hI_add, ← he_split]
      rw [show x = finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (T i)) + finsetSum J hJ T from
          finsetSum_univ_ite_sdiff hℓ hI hJ _ T,
        finsetSum_univ_ite_sdiff hℓ hI hJ (fun _ ↦ e) (fun j ↦ e + T j),
        finsetSum_add, finsetSum_const_idemp _ _ he_idem, finsetSum_const_idemp _ _ he_idem,
        ← add_assoc, heI]
      simp only [← add_assoc, he_add]; rfl

private lemma upper_bound_case_zero {S R : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R] {d : ℕ} (T : Fin (d + 1) → S)
    (heps : epsilon hP (finsetSum Finset.univ (univ_nonempty_of_pos (Nat.succ_pos d)) T) = 0)
    (hsch : schutzenbergerInv S R hP
      (finsetSum Finset.univ (univ_nonempty_of_pos (Nat.succ_pos d)) T) ≤ d) :
    ¬ IsAlgZeroSumFree R hP (Nat.succ_pos d) T := by
  classical
  let ℓ := d + 1; have hℓ : 0 < ℓ := Nat.succ_pos d
  let s := finsetSum Finset.univ (univ_nonempty_of_pos hℓ) T
  let e := finsetSum Finset.univ (univ_nonempty_of_pos hℓ) (fun i ↦ AddSemigroup.idemp hP (T i))
  have he_idem : IsIdempotentElem (Multiplicative.ofAdd e) :=
    isIdempotentElem_finsetSum_idemp_local hP hℓ T
  let ePos : Semigroup.IdempotentPoset (Multiplicative S) := ⟨Multiplicative.ofAdd e, he_idem⟩
  have hs_mem_He : Multiplicative.ofAdd s ∈ Semigroup.greenHClass ePos.val :=
    greenH_finsetSum_sum_idemp_of_epsilon_eq_zero hP hℓ T heps
  have he_stab : e ∈ stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd s)) := by
    rw [Semigroup.greenHClass_eq_of_greenH hs_mem_He, mem_stabIn_iff]
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, congrArg Multiplicative.toAdd (he_idem.mul_eq_right_of_greenRLE hy.greenR.1).symm⟩
  let _ : CommGroup (Semigroup.IdempotentPoset.MaximalSubgroup ePos) :=
    { (inferInstance : Group (Semigroup.IdempotentPoset.MaximalSubgroup ePos)) with
      mul_comm := fun x y ↦ Semigroup.IdempotentPoset.MaximalSubgroup.ext
        (Multiplicative.toAdd.injective (add_comm (Multiplicative.toAdd x.val)
          (Multiplicative.toAdd y.val))) }
  have hHe_le : AddCommGroup.enatAlgZeroSumConst
      (Additive (Semigroup.IdempotentPoset.MaximalSubgroup ePos)) R ≤ d := by
    rw [← AddCommGroup.enatAlgZeroSumConst_congr R
        (schutzenbergerGroupEquivMaximalSubgroupOfMem hs_mem_He).toAdditive,
      ← schutzenbergerInv_of_stabIn_nonempty S R hP ⟨e, he_stab⟩]; exact hsch
  have hT'_mem : ∀ i : Fin ℓ, Multiplicative.ofAdd (e + T i) ∈ Semigroup.greenHClass ePos.val := by
    intro i
    have hid : AddSemigroup.idemp hP (e + T i) = e := by
      rw [AddSemigroup.idemp_add, (AddSemigroup.idemp_eq_self_iff hP e).mpr he_idem]
      exact idemp_sum_add_idemp_eq hP hℓ T i
    have hJe : Semigroup.GreenJLE (Multiplicative.ofAdd e) (Multiplicative.ofAdd (e + T i)) := by
      conv_lhs => rw [← hid, AddSemigroup.idemp_def]
      induction AddSemigroup.idempExp hP (e + T i) using PNat.recOn with
      | one => rw [AddSemigroup.posNsmul_one]
      | succ k _ => rw [AddSemigroup.posNsmul_succ]; exact Semigroup.greenJLE_mul_left _ _
    exact greenJ_ofAdd_iff_greenH'.mp
      ⟨Semigroup.greenJLE_mul_right (Multiplicative.ofAdd e) (Multiplicative.ofAdd (T i)), hJe⟩
  obtain ⟨c, hc⟩ := AddCommMonoid.not_isAlgZeroSumFree_iff.mp
    ((AddCommGroup.enatAlgZeroSumConst_le_iff.mp hHe_le)
      fun i ↦ Additive.ofMul ⟨Multiplicative.ofAdd (e + T i), hT'_mem i⟩)
  rw [not_isAlgZeroSumFree_iff]; refine ⟨c, ?_⟩
  let ι : Additive (Semigroup.IdempotentPoset.MaximalSubgroup ePos) →ₙ+ S :=
    { toFun := fun x ↦ Multiplicative.toAdd x.toMul.val, map_add' := fun _ _ ↦ rfl }
  have hmap := congrArg (AddMonoidAlgebra.mapDomainNonUnitalRingHom R ι) hc
  rw [map_zero, ← finsetProd_eq_prod _ (univ_nonempty_of_pos hℓ), map_finsetProd] at hmap
  rw [prod_sub_idemp_eq_prod_add_sum_idemp hP hℓ T heps (fun i ↦ (c i).1)]
  refine (finsetProd_congr (univ_nonempty_of_pos hℓ) (univ_nonempty_of_pos hℓ) rfl
    fun i _ ↦ ?_).trans hmap
  simp only [AddMonoidAlgebra.mapDomainNonUnitalRingHom_apply, map_sub,
    AddMonoidAlgebra.mapDomain_single]; rfl

private lemma exists_min_irred_greenHAddConMk {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {ℓ : ℕ} (hℓ : 0 < ℓ) (T : Fin ℓ → S)
    (heps : epsilon hP (finsetSum Finset.univ (univ_nonempty_of_pos hℓ) T) = 1) :
    ∃ (I₀ : Finset (Fin ℓ)) (hI₀ : I₀.Nonempty), finsetSum I₀ hI₀ (greenHAddConMk S ∘ T) =
        greenHAddConMk S (finsetSum Finset.univ (univ_nonempty_of_pos hℓ) T) ∧
      (I₀.card : ℕ∞) ≤ relDavenportConstant (greenHAddCon S).Quotient
        (greenHAddConMk S (finsetSum Finset.univ (univ_nonempty_of_pos hℓ) T)) := by
  classical
  let s := finsetSum Finset.univ (univ_nonempty_of_pos hℓ) T
  let P : Finset (Fin ℓ) → Prop := fun I ↦
    ∃ hI : I.Nonempty, finsetSum I hI (greenHAddConMk S ∘ T) = greenHAddConMk S s
  have hP_univ : P Finset.univ := ⟨univ_nonempty_of_pos hℓ, by
    change finsetSum Finset.univ _ (fun i ↦ greenHAddConMk S (T i)) = _
    rw [← AddCommSemigroup.map_finsetSum (greenHAddConMk S) Finset.univ
      (univ_nonempty_of_pos hℓ) T]⟩
  obtain ⟨I₀, hI₀_mem, hI₀_min⟩ := Finset.exists_min_image (Finset.univ.filter P) Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_univ⟩⟩
  obtain ⟨hI₀, hI₀_sum⟩ := (Finset.mem_filter.mp hI₀_mem).2
  let t := I₀.card; have ht : 0 < t := Finset.card_pos.mpr hI₀
  let emb : Fin t ↪ Fin ℓ := ⟨fun k ↦ ((Finset.equivFin I₀).symm k).1,
    Subtype.val_injective.comp (Finset.equivFin I₀).symm.injective⟩
  let U : Fin t → (greenHAddCon S).Quotient := fun k ↦ greenHAddConMk S (T (emb k))
  have hU_sum : finsetSum Finset.univ (univ_nonempty_of_pos ht) U = greenHAddConMk S s := by
    change finsetSum Finset.univ (univ_nonempty_of_pos ht) ((greenHAddConMk S ∘ T) ∘ emb) = _
    rw [← finsetSum_map (univ_nonempty_of_pos ht) emb (greenHAddConMk S ∘ T)]
    exact (finsetSum_congr _ hI₀ (equivFin_emb_map I₀) fun _ _ ↦ rfl).trans hI₀_sum
  have hU_irred : ¬ IsAddReducible U := by
    rintro ⟨_, ⟨J, hJ, hJne, hJsum⟩ | ⟨z, hz, hzsum⟩⟩
    · let I₁ := J.map emb; have hI₁ : I₁.Nonempty := Finset.map_nonempty.mpr hJ
      have hle := hI₀_min I₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨hI₁, by rw [finsetSum_map]; exact hJsum.trans hU_sum⟩⟩)
      have hlt : J.card < t := by
        simpa [Fintype.card_fin] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hJne)
      rw [Finset.card_map] at hle; exact absurd (hle.trans_lt hlt) (lt_irrefl t)
    · have hH : Semigroup.GreenH (Multiplicative.ofAdd (s + s)) (Multiplicative.ofAdd s) :=
        greenHAddConMk_eq_iff.mp (by rw [map_add, ← hU_sum, hzsum, (hz z).1])
      have he0 : epsilon hP s = 0 := (epsilon_eq_zero_iff_monogenicIndex hP).mpr
        (((isSubgroupSet_greenHClass_tfae_of_isPeriodic hP s).out 3 4).mp hH)
      exact absurd he0 (by simp [s, heps])
  refine ⟨I₀, hI₀, hI₀_sum, ?_⟩; rw [relDavenportConstant_def]
  exact le_sSup ⟨t, rfl, Or.inr ⟨ht, U, hU_irred, hU_sum⟩⟩

private lemma mem_stabIn_of_greenH_subSum {S : Type*} [AddCommSemigroup S] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (T : Fin ℓ → S) {I₀ : Finset (Fin ℓ)} (hI₀ : I₀.Nonempty)
    (hI₀_sum : finsetSum I₀ hI₀ (greenHAddConMk S ∘ T) =
      greenHAddConMk S (finsetSum Finset.univ (univ_nonempty_of_pos hℓ) T))
    {j : Fin ℓ} (hj : j ∉ I₀) :
    T j ∈ stabIn S (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd
      (finsetSum Finset.univ (univ_nonempty_of_pos hℓ) T))) := by
  classical
  let s := finsetSum Finset.univ (univ_nonempty_of_pos hℓ) T; let s₀ := finsetSum I₀ hI₀ T
  have hs₀_mk : greenHAddConMk S s₀ = greenHAddConMk S s := by
    rw [AddCommSemigroup.map_finsetSum]; exact hI₀_sum
  have hJs : Semigroup.GreenJLE (Multiplicative.ofAdd s) (Multiplicative.ofAdd (T j + s₀)) := by
    let ins := insert j I₀
    have hins_sum : finsetSum ins (Finset.insert_nonempty j I₀) T = T j + s₀ :=
      finsetSum_insert hI₀ hj T
    by_cases hins_u : ins = Finset.univ
    · rw [show s = T j + s₀ from (finsetSum_congr _ _ hins_u fun _ _ ↦ rfl).symm.trans hins_sum]
    · let R₀ := Finset.univ \ ins; have hR₀ : R₀.Nonempty := sdiff_nonempty_of_ne_univ hins_u
      have hs_eq : s = finsetSum R₀ hR₀ T + (T j + s₀) := by
        rw [← hins_sum, add_comm (finsetSum R₀ hR₀ T), ← finsetSum_union_of_disjoint
          (Finset.insert_nonempty j I₀) hR₀ disjoint_sdiff_self_right]
        exact finsetSum_congr (univ_nonempty_of_pos hℓ) _
          (Finset.union_sdiff_of_subset (Finset.subset_univ ins)).symm fun _ _ ↦ rfl
      rw [hs_eq]; exact Semigroup.greenJLE_mul_left _ _
  have hJ_down : Semigroup.GreenJLE (Multiplicative.ofAdd (T j + s₀)) (Multiplicative.ofAdd s) :=
    (Semigroup.greenJLE_mul_left (Multiplicative.ofAdd (T j)) (Multiplicative.ofAdd s₀)).trans
      (greenJ_ofAdd_iff_greenH'.mpr (greenHAddConMk_eq_iff.mp hs₀_mk)).1
  have hTj_s₀_mk : greenHAddConMk S (T j + s₀) = greenHAddConMk S s :=
    greenHAddConMk_eq_iff.mpr (greenJ_ofAdd_iff_greenH'.mp ⟨hJ_down, hJs⟩)
  rw [mem_stabIn_iff]; rintro _ ⟨y, hy, rfl⟩
  refine ⟨Multiplicative.ofAdd (T j + Multiplicative.toAdd y), ?_, rfl⟩
  rw [Semigroup.mem_greenHClass_iff, ← ofAdd_toAdd y, ← greenHAddConMk_eq_iff] at hy ⊢
  rw [ofAdd_toAdd, map_add, hy]
  change greenHAddConMk S (T j) + greenHAddConMk S s = greenHAddConMk S s
  conv_lhs => rw [← hs₀_mk, ← map_add, hTj_s₀_mk]

private lemma finsetProd_sub_idemp_supp_lowerCone {S R : Type*} [AddCommSemigroup S] [CommRing R]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {ℓ : ℕ} (hℓ : 0 < ℓ) (T : Fin ℓ → S)
    {I₀ : Finset (Fin ℓ)} (hI₀ : I₀.Nonempty)
    (hI₀_sum : finsetSum I₀ hI₀ (greenHAddConMk S ∘ T) =
      greenHAddConMk S (finsetSum Finset.univ (univ_nonempty_of_pos hℓ) T))
    (c : Fin ℓ → R) (hc : ∀ i ∈ I₀, c i = 1) :
    ((finsetProd I₀ hI₀ (fun i ↦ AddMonoidAlgebra.single (T i) (1 : R) -
        AddMonoidAlgebra.single (AddSemigroup.idemp hP (T i)) (c i))).coeff.support : Set S) ⊆
      Set.range (subsemigroupValAddHom (lowerConeAddSubsemigroup
        (finsetSum Finset.univ (univ_nonempty_of_pos hℓ) T))) := by
  classical
  let s := finsetSum Finset.univ (univ_nonempty_of_pos hℓ) T
  let t := I₀.card; have ht : 0 < t := Finset.card_pos.mpr hI₀
  let embI : Fin t ↪ Fin ℓ := ⟨fun k ↦ ((Finset.equivFin I₀).symm k).1,
    Subtype.val_injective.comp (Finset.equivFin I₀).symm.injective⟩
  have hP_map : finsetProd I₀ hI₀ (fun i ↦ AddMonoidAlgebra.single (T i) (1 : R) -
      AddMonoidAlgebra.single (AddSemigroup.idemp hP (T i)) (c i)) =
      ∑ J : Finset (Fin t), AddMonoidAlgebra.single (finsetSum Finset.univ (univ_nonempty_of_pos ht)
        (fun k ↦ if k ∈ J then AddSemigroup.idemp hP (T (embI k)) else T (embI k)))
        ((-1 : R) ^ J.card * ∏ k ∈ J, (1 : R)) := by
    rw [finsetProd_congr hI₀ (Finset.map_nonempty.mpr (univ_nonempty_of_pos ht))
        (equivFin_emb_map I₀).symm (fun _ _ ↦ rfl), finsetProd_map]
    refine (finsetProd_congr (univ_nonempty_of_pos ht) (univ_nonempty_of_pos ht) rfl
      fun k _ ↦ ?_).trans (finsetProd_single_sub_single_aux ht (T ∘ embI)
        (fun k ↦ AddSemigroup.idemp hP (T (embI k))) (fun _ ↦ 1))
    dsimp only [Function.comp_apply]; rw [hc (embI k) ((Finset.equivFin I₀).symm k).2]
  intro x hx
  have hx_ne : (finsetProd I₀ hI₀ (fun i ↦ AddMonoidAlgebra.single (T i) (1 : R) -
      AddMonoidAlgebra.single (AddSemigroup.idemp hP (T i)) (c i))).coeff x ≠ 0 :=
    Finsupp.mem_support_iff.mp hx
  rw [hP_map, AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at hx_ne
  obtain ⟨J, _, hJ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx_ne
  rw [AddMonoidAlgebra.coeff_single] at hJ_ne
  have hx_eq : finsetSum Finset.univ (univ_nonempty_of_pos ht)
      (fun k ↦ if k ∈ J then AddSemigroup.idemp hP (T (embI k)) else T (embI k)) = x := by
    by_contra hne; exact hJ_ne (Finsupp.single_eq_of_ne (Ne.symm hne))
  have hrew : finsetSum Finset.univ (univ_nonempty_of_pos ht)
        (fun k ↦ if k ∈ J then AddSemigroup.idemp hP (T (embI k)) else T (embI k)) =
      finsetSum Finset.univ (univ_nonempty_of_pos ht)
        (fun k ↦ if k ∈ Jᶜ then T (embI k) else AddSemigroup.idemp hP (T (embI k))) :=
    finsetSum_congr _ _ rfl fun k _ ↦ by by_cases hk : k ∈ J <;> simp [hk]
  have hs₀_eq : finsetSum Finset.univ (univ_nonempty_of_pos ht) (T ∘ embI) =
      finsetSum I₀ hI₀ T := by
    rw [← finsetSum_map (univ_nonempty_of_pos ht) embI T]
    exact finsetSum_congr _ hI₀ (equivFin_emb_map I₀) fun _ _ ↦ rfl
  have hmem_s₀ : x ∈ lowerCone (finsetSum I₀ hI₀ T) := by
    rw [← hx_eq, hrew, ← hs₀_eq]; exact subSum_idemp_mem_lowerCone hP ht (T ∘ embI) Jᶜ
  have hs₀_H : Semigroup.GreenH (Multiplicative.ofAdd (finsetSum I₀ hI₀ T))
      (Multiplicative.ofAdd s) := greenHAddConMk_eq_iff.mp (by
        rw [AddCommSemigroup.map_finsetSum]; exact hI₀_sum)
  exact ⟨⟨x, mem_lowerConeAddSubsemigroup_iff.mpr
    (hmem_s₀.trans (greenJ_ofAdd_iff_greenH'.mpr hs₀_H).1)⟩, rfl⟩

private lemma upper_bound_case_one {S R : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R] [Nontrivial R] {d : ℕ}
    (T : Fin (d + 1) → S)
    (heps : epsilon hP (finsetSum Finset.univ (univ_nonempty_of_pos (Nat.succ_pos d)) T) = 1)
    (hbound : relDavenportConstant (greenHAddCon S).Quotient
        (greenHAddConMk S (finsetSum Finset.univ (univ_nonempty_of_pos (Nat.succ_pos d)) T)) +
      schutzenbergerInv S R hP
        (finsetSum Finset.univ (univ_nonempty_of_pos (Nat.succ_pos d)) T) ≤ d) :
    ¬ IsAlgZeroSumFree R hP (Nat.succ_pos d) T := by
  classical
  let ℓ := d + 1; have hℓ : 0 < ℓ := Nat.succ_pos d
  let s := finsetSum Finset.univ (univ_nonempty_of_pos hℓ) T
  obtain ⟨I₀, hI₀, hI₀_sum, ht_le_D⟩ := exists_min_irred_greenHAddConMk hP hℓ T heps
  let t := I₀.card
  have ht_le_d : t ≤ d := Nat.cast_le.mp (ht_le_D.trans (le_self_add.trans hbound))
  have hI₀_ne_univ : I₀ ≠ Finset.univ := fun heq ↦ by
    have hcard : t = ℓ := by simpa [t, Fintype.card_fin] using congrArg Finset.card heq
    omega
  let K₀ := Finset.univ \ I₀; have hK₀ : K₀.Nonempty := sdiff_nonempty_of_ne_univ hI₀_ne_univ
  have hK₀_stab : ∀ j ∈ K₀, T j ∈ stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd s)) :=
    fun j hj ↦ mem_stabIn_of_greenH_subSum hℓ T hI₀ hI₀_sum (Finset.mem_sdiff.mp hj).2
  have hSt : (stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd s))).Nonempty :=
    ⟨T hK₀.choose, hK₀_stab hK₀.choose hK₀.choose_spec⟩
  let m := K₀.card; have hm : 0 < m := Finset.card_pos.mpr hK₀
  have hm_eq : t + m = ℓ := by
    dsimp only [t, m, K₀]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ I₀),
      Finset.card_univ, Fintype.card_fin]
    have hle_ℓ : I₀.card ≤ ℓ := (Finset.card_le_univ I₀).trans_eq (Fintype.card_fin ℓ); omega
  have hGamma_le : AddCommGroup.enatAlgZeroSumConst (Additive (Semigroup.SchutzenbergerGroup
      (Multiplicative.ofAdd s))) R ≤ ((m - 1 : ℕ) : ℕ∞) := by
    have hsum_le : (t : ℕ∞) + schutzenbergerInv S R hP s ≤ (d : ℕ∞) :=
      (add_le_add ht_le_D le_rfl).trans hbound
    rw [schutzenbergerInv_of_stabIn_nonempty S R hP hSt] at hsum_le
    rcases eq_or_ne (AddCommGroup.enatAlgZeroSumConst
        (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd s))) R) ⊤ with htop | hne
    · rw [htop, add_top] at hsum_le; exact False.elim (ENat.natCast_ne_top d (top_unique hsum_le))
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hk, ← Nat.cast_add, Nat.cast_le] at hsum_le; rw [← hk, Nat.cast_le]; omega
  let eK : Fin m ≃ K₀ := (Finset.equivFin K₀).symm
  let N := stabInAddSubsemigroup S
    (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd s))
  let gK : Fin m → ↥N := fun r ↦ ⟨T (eK r).1, hK₀_stab (eK r).1 (eK r).2⟩
  let γ : Fin m → Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd s)) :=
    fun r ↦ stabInSchutzenbergerAddHom S s (gK r)
  have hγ_not : ¬ AddCommMonoid.IsAlgZeroSumFree R γ := fun hfree ↦ by
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    refine (AddCommGroup.enatAlgZeroSumConst_le_iff.mp hGamma_le)
      (fun r ↦ γ (Fin.cast hm1 r)) fun a hprod ↦ hfree (fun r ↦ a (Fin.cast hm1.symm r)) ?_
    refine (Fintype.prod_equiv (finCongr hm1) _ _ fun r ↦ ?_).symm.trans hprod; simp
  obtain ⟨cK, hcK⟩ := AddCommMonoid.not_isAlgZeroSumFree_iff.mp hγ_not
  let c : Fin ℓ → {r : R // r ≠ 0} := fun i ↦
    if hi : i ∈ K₀ then cK (eK.symm ⟨i, hi⟩) else ⟨1, one_ne_zero⟩
  rw [not_isAlgZeroSumFree_iff]; refine ⟨c, ?_⟩
  let Q_K : AddMonoidAlgebra R ↥N := finsetProd Finset.univ (univ_nonempty_of_pos hm)
    (fun r ↦ AddMonoidAlgebra.single (gK r) (1 : R) -
      AddMonoidAlgebra.single (AddSemigroup.idemp (isPeriodic_addSubsemigroup hP N) (gK r))
        (cK r).1)
  have hQK_act : stabInActionRingHom S R s Q_K = 0 := by
    rw [stabInActionRingHom_eq_comp S R s]
    change lowerConeActionRingHom S R s (stabInAddMonoidAlgebraRingHom S R s Q_K) = 0
    have hQK_stab : stabInAddMonoidAlgebraRingHom S R s Q_K = 0 := by
      dsimp only [Q_K]; rw [map_finsetProd]
      refine (finsetProd_congr (univ_nonempty_of_pos hm) (univ_nonempty_of_pos hm) rfl
        fun r _ ↦ stabInAddMonoidAlgebraRingHom_single_sub_idemp R hP (gK r) (cK r).1).trans ?_
      rw [finsetProd_eq_prod]; exact hcK
    rw [hQK_stab, map_zero]
  let embK : Fin m ↪ Fin ℓ := ⟨fun r ↦ (eK r).1, Subtype.val_injective.comp eK.injective⟩
  have hPK_eq : AddMonoidAlgebra.mapDomainNonUnitalRingHom R (subsemigroupValAddHom N) Q_K =
      finsetProd K₀ hK₀ (fun i ↦ AddMonoidAlgebra.single (T i) (1 : R) -
        AddMonoidAlgebra.single (AddSemigroup.idemp hP (T i)) (c i).1) := by
    dsimp only [Q_K]
    rw [map_finsetProd, finsetProd_congr hK₀ (Finset.map_nonempty.mpr (univ_nonempty_of_pos hm))
        (equivFin_emb_map K₀).symm (fun _ _ ↦ rfl), finsetProd_map]
    refine finsetProd_congr (univ_nonempty_of_pos hm) (univ_nonempty_of_pos hm) rfl fun r _ ↦ ?_
    simp only [AddMonoidAlgebra.mapDomainNonUnitalRingHom_apply, map_sub,
      AddMonoidAlgebra.mapDomain_single, Function.comp_apply]
    have hc_eq : (c (embK r)).1 = (cK r).1 := by
      dsimp only [c, embK]; split_ifs with hi
      · congr 2; exact eK.symm_apply_apply r
      · exact absurd (eK r).2 hi
    change AddMonoidAlgebra.single (gK r).1 (1 : R) -
        AddMonoidAlgebra.single ((AddSemigroup.idemp (isPeriodic_addSubsemigroup hP N) (gK r) :
          ↥N) : S) (cK r).1 = _
    rw [hc_eq, coe_idemp_addSubsemigroup hP N (gK r)]; rfl
  let P_I : AddMonoidAlgebra R S := finsetProd I₀ hI₀
    (fun i ↦ AddMonoidAlgebra.single (T i) (1 : R) -
      AddMonoidAlgebra.single (AddSemigroup.idemp hP (T i)) (c i).1)
  have hPI_supp := finsetProd_sub_idemp_supp_lowerCone hP hℓ T hI₀ hI₀_sum (fun i ↦ (c i).1)
    fun i hi ↦ by
      dsimp only [c]; split_ifs with hm
      · exact absurd hi (Finset.mem_sdiff.mp hm).2
      · rfl
  let Q_I : AddMonoidAlgebra R ↥(lowerConeAddSubsemigroup s) :=
    AddMonoidAlgebra.comapDomain Subtype.val Subtype.val_injective P_I
  have hQI_map : AddMonoidAlgebra.mapDomainNonUnitalRingHom R
      (subsemigroupValAddHom (lowerConeAddSubsemigroup s)) Q_I = P_I := by
    change AddMonoidAlgebra.mapDomain Subtype.val
      (AddMonoidAlgebra.comapDomain Subtype.val Subtype.val_injective P_I) = P_I
    exact AddMonoidAlgebra.mapDomain_comapDomain hPI_supp Subtype.val_injective
  have hunion : K₀ ∪ I₀ = Finset.univ := by
    ext i; simp only [K₀, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  calc finsetProd Finset.univ (univ_nonempty_of_pos hℓ)
        (fun i ↦ AddMonoidAlgebra.single (T i) (1 : R) -
          AddMonoidAlgebra.single (AddSemigroup.idemp hP (T i)) (c i).1)
      = finsetProd (K₀ ∪ I₀) (hK₀.mono Finset.subset_union_left)
          (fun i ↦ AddMonoidAlgebra.single (T i) (1 : R) -
            AddMonoidAlgebra.single (AddSemigroup.idemp hP (T i)) (c i).1) :=
        finsetProd_congr (univ_nonempty_of_pos hℓ) _ hunion.symm fun _ _ ↦ rfl
    _ = AddMonoidAlgebra.mapDomainNonUnitalRingHom R (subsemigroupValAddHom N) Q_K *
          AddMonoidAlgebra.mapDomainNonUnitalRingHom R
            (subsemigroupValAddHom (lowerConeAddSubsemigroup s)) Q_I := by
        rw [finsetProd_union_of_disjoint hK₀ hI₀ disjoint_sdiff_self_left, hPK_eq, hQI_map]
    _ = AddMonoidAlgebra.mapDomainNonUnitalRingHom R (subsemigroupValAddHom
          (lowerConeAddSubsemigroup s)) (stabInActionRingHom S R s Q_K Q_I) :=
        (mapDomain_lowerConeAction_eq_mul s Q_K Q_I).symm
    _ = 0 := by rw [hQK_act, LinearMap.zero_apply, map_zero]

/-- General upper bound: for every periodic commutative semigroup $S$ and commutative unitary
ring $R$, $d(S, R) \le \sup_{a \in S} (\varepsilon_a D_{\bar{a}}(S/\mathcal{H}) +
d(\Gamma(H_a), R))$. -/
theorem enatAlgZeroSumConst_le_iSup_epsilon_mul_relDavenport_add_schutzenbergerInv
    {S : Type*} [AddCommSemigroup S] (hP : Semigroup.IsPeriodic (Multiplicative S))
    (R : Type*) [CommRing R] :
    enatAlgZeroSumConst S R hP ≤
      ⨆ a : S, (epsilon hP a : ℕ∞) *
        relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) +
        schutzenbergerInv S R hP a := by
  by_cases hEmpty : IsEmpty S
  · rw [enatAlgZeroSumConst_eq_zero_of_isEmpty]; exact zero_le
  · rw [not_isEmpty_iff] at hEmpty
    rcases subsingleton_or_nontrivial R with hSub | hNontriv
    · obtain ⟨a₀⟩ := hEmpty; let e := AddSemigroup.idemp hP a₀
      have hSt : (stabIn S (Multiplicative.toAdd ''
          Semigroup.greenHClass (Multiplicative.ofAdd e))).Nonempty :=
        ⟨e, idemp_mem_stabIn_greenHClass hP a₀⟩
      have htop_e : schutzenbergerInv S R hP e = ⊤ := by
        rw [schutzenbergerInv_of_stabIn_nonempty S R hP hSt, ENat.eq_top_iff_forall_ge]; intro n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact zero_le
        · exact AddCommGroup.le_enatAlgZeroSumConst_of_isAlgZeroSumFree (g := fun _ : Fin n ↦ 0)
            fun a _ ↦ (a ⟨0, hn⟩).2 (Subsingleton.elim _ 0)
      rw [top_unique (le_iSup_of_le e (by rw [htop_e, add_top]))]; exact le_top
    · set B := ⨆ a : S, (epsilon hP a : ℕ∞) *
        relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) +
        schutzenbergerInv S R hP a
      by_cases hB : B = ⊤
      · rw [hB]; exact le_top
      · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hB
        rw [← hd, enatAlgZeroSumConst_le_iff]; intro T
        let s := finsetSum Finset.univ (univ_nonempty_of_pos (Nat.succ_pos d)) T
        have hs_le : (epsilon hP s : ℕ∞) *
            relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S s) +
            schutzenbergerInv S R hP s ≤ d := hd ▸ le_iSup (fun a : S ↦ (epsilon hP a : ℕ∞) *
          relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) +
          schutzenbergerInv S R hP a) s
        by_cases heps0 : epsilon hP s = 0
        · rw [heps0, Nat.cast_zero, zero_mul, zero_add] at hs_le
          exact upper_bound_case_zero hP T heps0 hs_le
        · have heps1 : epsilon hP s = 1 := by have := epsilon_le_one hP s; omega
          rw [heps1, Nat.cast_one, one_mul] at hs_le
          exact upper_bound_case_one hP T heps1 hs_le

/-- Double inequality in $\mathbb{N}\infty$ for `enatAlgZeroSumConst`. -/
theorem enatAlgZeroSumConst_between_iSup {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (R : Type*) [CommRing R] :
    (⨆ a : S, schutzenbergerInv S R hP a) ≤ enatAlgZeroSumConst S R hP ∧
      enatAlgZeroSumConst S R hP ≤
        ⨆ a : S, (epsilon hP a : ℕ∞) *
          relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) +
          schutzenbergerInv S R hP a :=
  ⟨iSup_schutzenbergerInv_le_enatAlgZeroSumConst hP R,
   enatAlgZeroSumConst_le_iSup_epsilon_mul_relDavenport_add_schutzenbergerInv hP R⟩

end LowerAndUpperBounds

section FinitenessAndBounds

private lemma iSup_epsilon_mul_relDavenport_add_schutzenbergerInv_le {S : Type*}
    [AddCommSemigroup S] {hP : Semigroup.IsPeriodic (Multiplicative S)} (R : Type*) [CommRing R]
    {M K : ℕ} (hM : sSup ((fun a : S ↦ relDavenportConstant (greenHAddCon S).Quotient
      (greenHAddConMk S a)) '' {a : S | epsilon hP a = 1}) ≤ M)
    (hK : (⨆ a : S, schutzenbergerInv S R hP a) ≤ K) :
    (⨆ a : S, (epsilon hP a : ℕ∞) * relDavenportConstant (greenHAddCon S).Quotient
      (greenHAddConMk S a) + schutzenbergerInv S R hP a) ≤ ((M + K : ℕ) : ℕ∞) := by
  refine iSup_le fun a ↦ ?_
  have ha_sch : schutzenbergerInv S R hP a ≤ K := (le_iSup (schutzenbergerInv S R hP) a).trans hK
  by_cases heps : epsilon hP a = 0
  · rw [heps, Nat.cast_zero, zero_mul, zero_add]
    exact ha_sch.trans (Nat.cast_le.mpr (Nat.le_add_left K M))
  · have heps1 : epsilon hP a = 1 := by have := epsilon_le_one hP a; omega
    have ha_rel : relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) ≤ M :=
      (le_sSup (α := ℕ∞) (Set.mem_image_of_mem (fun a : S ↦ relDavenportConstant
        (greenHAddCon S).Quotient (greenHAddConMk S a)) heps1)).trans hM
    rw [heps1, Nat.cast_one, one_mul, Nat.cast_add]; exact add_le_add ha_rel ha_sch

/-- General finiteness characterization: if the relative Davenport constants
$D_{\bar{a}}(S/\mathcal{H})$ are bounded across non-group-cyclic elements $\varepsilon_a = 1$,
then $d(S, R) < \infty$ iff $\sup_{a \in S} d(\Gamma(H_a), R) < \infty$. -/
theorem enatAlgZeroSumConst_lt_top_iff_of_bddAbove_relDavenport {S : Type*} [AddCommSemigroup S]
    {hP : Semigroup.IsPeriodic (Multiplicative S)} (R : Type*) [CommRing R]
    (hD : sSup ((fun a : S ↦ relDavenportConstant (greenHAddCon S).Quotient
      (greenHAddConMk S a)) '' {a : S | epsilon hP a = 1}) < ⊤) :
    enatAlgZeroSumConst S R hP < ⊤ ↔ (⨆ a : S, schutzenbergerInv S R hP a) < ⊤ := by
  refine ⟨fun h ↦ lt_of_le_of_lt (iSup_schutzenbergerInv_le_enatAlgZeroSumConst hP R) h,
    fun hS ↦ ?_⟩
  obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp hD.ne
  obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.mp hS.ne
  exact lt_of_le_of_lt
    ((enatAlgZeroSumConst_le_iSup_epsilon_mul_relDavenport_add_schutzenbergerInv hP R).trans
      (iSup_epsilon_mul_relDavenport_add_schutzenbergerInv_le R hM.symm.le hK.symm.le))
    (ENat.natCast_lt_top _)

private lemma sSup_range_toNat_eq_toNat_iSup {S : Type*} (f : S → ℕ∞) (hf : (⨆ a : S, f a) < ⊤) :
    sSup (Set.range (fun a : S ↦ (f a).toNat)) = (⨆ a : S, f a).toNat := by
  by_cases hEmpty : IsEmpty S
  · have hr : Set.range (fun a : S ↦ (f a).toNat) = ∅ := Set.range_eq_empty _; simp [hr]
  · rw [not_isEmpty_iff] at hEmpty; obtain ⟨B, hB⟩ := ENat.ne_top_iff_exists.mp hf.ne
    have hbdd : BddAbove (Set.range (fun a : S ↦ (f a).toNat)) :=
      ⟨B, by rintro _ ⟨a, rfl⟩; exact ENat.toNat_le_of_le_natCast (hB ▸ le_iSup f a)⟩
    obtain ⟨a₀, ha₀⟩ := Nat.sSup_mem (Set.range_nonempty _) hbdd
    refine le_antisymm ?_ (ENat.toNat_le_of_le_natCast (iSup_le fun a ↦ ?_))
    · rw [← ha₀]; exact ENat.toNat_le_of_le_natCast
        ((le_iSup f a₀).trans_eq (ENat.natCast_toNat hf.ne).symm)
    · rw [← ENat.natCast_toNat (lt_of_le_of_lt (le_iSup f a) hf).ne, Nat.cast_le]
      exact le_csSup hbdd ⟨a, rfl⟩

/-- Natural-number (`ℕ`) bounds for `algZeroSumConst` under bounded relative Davenport constants
on `{a | epsilon hP a = 1}` when `enatAlgZeroSumConst S R hP < ⊤`. -/
theorem algZeroSumConst_between_sSup_of_bddAbove_relDavenport {S : Type*} [AddCommSemigroup S]
    {hP : Semigroup.IsPeriodic (Multiplicative S)} (R : Type*) [CommRing R]
    (hD : sSup ((fun a : S ↦ relDavenportConstant (greenHAddCon S).Quotient
      (greenHAddConMk S a)) '' {a : S | epsilon hP a = 1}) < ⊤)
    (hfin : enatAlgZeroSumConst S R hP < ⊤) :
    sSup (Set.range (fun a : S ↦ finSchutzenbergerInv S R hP a)) ≤ algZeroSumConst S R hP ∧
      algZeroSumConst S R hP ≤ sSup (Set.range (fun a : S ↦ epsilon hP a *
        ENat.toNat (relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a)) +
        finSchutzenbergerInv S R hP a)) := by
  have hS : (⨆ a : S, schutzenbergerInv S R hP a) < ⊤ :=
    (enatAlgZeroSumConst_lt_top_iff_of_bddAbove_relDavenport R hD).mp hfin
  obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp hD.ne
  obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.mp hS.ne
  let g : S → ℕ∞ := fun a ↦ (epsilon hP a : ℕ∞) *
    relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) +
    schutzenbergerInv S R hP a
  have hg_lt : (⨆ a : S, g a) < ⊤ := lt_of_le_of_lt
    (iSup_epsilon_mul_relDavenport_add_schutzenbergerInv_le R hM.symm.le hK.symm.le)
    (ENat.natCast_lt_top _)
  have hg_toNat : ∀ a : S, ENat.toNat (g a) = epsilon hP a *
      ENat.toNat (relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a)) +
        finSchutzenbergerInv S R hP a := fun a ↦ by
    have ha_sch_ne : schutzenbergerInv S R hP a ≠ ⊤ :=
      (lt_of_le_of_lt (le_iSup (schutzenbergerInv S R hP) a) hS).ne
    by_cases heps : epsilon hP a = 0
    · dsimp only [g]; rw [heps, Nat.cast_zero, zero_mul, zero_add, zero_mul, zero_add,
        finSchutzenbergerInv_def]
    · have heps1 : epsilon hP a = 1 := by have := epsilon_le_one hP a; omega
      have ha_rel_ne : relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) ≠ ⊤ :=
        (lt_of_le_of_lt ((le_sSup (α := ℕ∞) (Set.mem_image_of_mem (fun a : S ↦
          relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a)) heps1)).trans_eq
          hM.symm) (ENat.natCast_lt_top M)).ne
      dsimp only [g]
      rw [heps1, Nat.cast_one, one_mul, one_mul, ENat.toNat_add ha_rel_ne ha_sch_ne,
        finSchutzenbergerInv_def]
  refine ⟨?_, ?_⟩
  · simp_rw [finSchutzenbergerInv_def]
    rw [sSup_range_toNat_eq_toNat_iSup _ hS, algZeroSumConst_def]
    exact ENat.toNat_le_of_le_natCast ((iSup_schutzenbergerInv_le_enatAlgZeroSumConst hP R).trans_eq
      (ENat.natCast_toNat hfin.ne).symm)
  · simp_rw [← hg_toNat]; rw [sSup_range_toNat_eq_toNat_iSup g hg_lt, algZeroSumConst_def]
    exact ENat.toNat_le_of_le_natCast
      ((enatAlgZeroSumConst_le_iSup_epsilon_mul_relDavenport_add_schutzenbergerInv hP R).trans_eq
        (ENat.natCast_toNat hg_lt.ne).symm)

private lemma bddAbove_relDavenport_of_davenportConstant_quotient_lt_top {S : Type*}
    [AddCommSemigroup S] (hP : Semigroup.IsPeriodic (Multiplicative S))
    (hQ : davenportConstant (greenHAddCon S).Quotient < ⊤) :
    sSup ((fun a : S ↦ relDavenportConstant (greenHAddCon S).Quotient
      (greenHAddConMk S a)) '' {a : S | epsilon hP a = 1}) < ⊤ := by
  obtain ⟨M, hM⟩ := (davenportConstant_lt_top_iff_bddAbove_rel (greenHAddCon S).Quotient).mp hQ
  exact lt_of_le_of_lt (sSup_le fun _ ⟨a, _, heq⟩ ↦ heq ▸ hM (greenHAddConMk S a))
    (ENat.natCast_lt_top M)

/-- Finiteness equivalence when $D(S/\mathcal{H}) < \infty$: $d(S, R) < \infty$ iff
$\sup_{a \in S} d(\Gamma(H_a), R) < \infty$. -/
theorem enatAlgZeroSumConst_lt_top_iff_of_davenportConstant_quotient_lt_top {S : Type*}
    [AddCommSemigroup S] (hP : Semigroup.IsPeriodic (Multiplicative S)) (R : Type*) [CommRing R]
    (hQ : davenportConstant (greenHAddCon S).Quotient < ⊤) :
    enatAlgZeroSumConst S R hP < ⊤ ↔ (⨆ a : S, schutzenbergerInv S R hP a) < ⊤ :=
  enatAlgZeroSumConst_lt_top_iff_of_bddAbove_relDavenport R
    (bddAbove_relDavenport_of_davenportConstant_quotient_lt_top hP hQ)

/-- Natural-number (`ℕ`) bounds when $D(S/\mathcal{H}) < \infty$ and $d(S, R) < \infty$. -/
theorem algZeroSumConst_between_sSup_of_davenportConstant_quotient_lt_top {S : Type*}
    [AddCommSemigroup S] (hP : Semigroup.IsPeriodic (Multiplicative S)) (R : Type*) [CommRing R]
    (hQ : davenportConstant (greenHAddCon S).Quotient < ⊤)
    (hfin : enatAlgZeroSumConst S R hP < ⊤) :
    sSup (Set.range (fun a : S ↦ finSchutzenbergerInv S R hP a)) ≤ algZeroSumConst S R hP ∧
      algZeroSumConst S R hP ≤ sSup (Set.range (fun a : S ↦ epsilon hP a *
        ENat.toNat (relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a)) +
        finSchutzenbergerInv S R hP a)) :=
  algZeroSumConst_between_sSup_of_bddAbove_relDavenport R
    (bddAbove_relDavenport_of_davenportConstant_quotient_lt_top hP hQ) hfin

/-- For a finite commutative semigroup $S$, $d(S, R) < \infty$ iff $d(\Gamma(H_a), R) < \infty$
for every $a \in S$. -/
theorem enatAlgZeroSumConst_lt_top_iff_forall_of_finite {S : Type*} [AddCommSemigroup S] [Finite S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (R : Type*) [CommRing R] :
    enatAlgZeroSumConst S R hP < ⊤ ↔ ∀ a : S, schutzenbergerInv S R hP a < ⊤ := by
  have hfinQ : Finite (greenHAddCon S).Quotient := finite_greenHAddCon_quotient S
  have hQ : davenportConstant (greenHAddCon S).Quotient < ⊤ :=
    davenportConstant_lt_top_of_finite (greenHAddCon S).Quotient
  rw [enatAlgZeroSumConst_lt_top_iff_of_davenportConstant_quotient_lt_top hP R hQ]
  refine ⟨fun h a ↦ lt_of_le_of_lt (le_iSup (schutzenbergerInv S R hP) a) h, fun h ↦ ?_⟩
  let _ : Fintype S := Fintype.ofFinite S
  have hsup : (⨆ a : S, schutzenbergerInv S R hP a) =
      Finset.univ.sup (fun a : S ↦ schutzenbergerInv S R hP a) :=
    le_antisymm (iSup_le fun a ↦ Finset.le_sup (Finset.mem_univ a))
      (Finset.sup_le fun a _ ↦ le_iSup (schutzenbergerInv S R hP) a)
  rw [hsup, Finset.sup_lt_iff (WithTop.coe_lt_top 0)]; exact fun a _ ↦ h a

private lemma sup_eq_sSup_range_of_fintype {α : Type*} [Fintype α] (f : α → ℕ) :
    Finset.univ.sup f = sSup (Set.range f) := by
  by_cases hEmpty : IsEmpty α
  · have hr : Set.range f = ∅ := Set.range_eq_empty _; simp [Finset.univ_eq_empty, hr]
  · rw [not_isEmpty_iff] at hEmpty
    have hbdd : BddAbove (Set.range f) :=
      ⟨Finset.univ.sup f, by rintro _ ⟨a, rfl⟩; exact Finset.le_sup (Finset.mem_univ a)⟩
    exact le_antisymm (Finset.sup_le fun a _ ↦ le_csSup hbdd ⟨a, rfl⟩)
      (csSup_le (Set.range_nonempty f) (by
        rintro _ ⟨a, rfl⟩; exact Finset.le_sup (Finset.mem_univ a)))

/-- Finite-semigroup (`[Fintype S]`) bounds in `ℕ` using `Finset.univ.sup` when
$d(S, R) < \infty$. -/
theorem algZeroSumConst_between_sup_of_fintype {S : Type*} [AddCommSemigroup S] [Fintype S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (R : Type*) [CommRing R]
    (hfin : enatAlgZeroSumConst S R hP < ⊤) :
    Finset.univ.sup (fun a : S ↦ finSchutzenbergerInv S R hP a) ≤ algZeroSumConst S R hP ∧
      algZeroSumConst S R hP ≤ Finset.univ.sup (fun a : S ↦ epsilon hP a *
        ENat.toNat (relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a)) +
        finSchutzenbergerInv S R hP a) := by
  have hfinQ : Finite (greenHAddCon S).Quotient := finite_greenHAddCon_quotient S
  have hQ : davenportConstant (greenHAddCon S).Quotient < ⊤ :=
    davenportConstant_lt_top_of_finite (greenHAddCon S).Quotient
  rw [sup_eq_sSup_range_of_fintype, sup_eq_sSup_range_of_fintype]
  exact algZeroSumConst_between_sSup_of_davenportConstant_quotient_lt_top hP R hQ hfin

end FinitenessAndBounds

section FiniteSemigroupTheorem
attribute [local instance] schutzenbergerGroupCommGroup

/-- If $S$ is a finite commutative semigroup and $K$ is a field that is either a splitting field
of $S$ or of prime characteristic $p$ with $\exp(S) = p^t$, then $d(S, K) < \infty$ and the
four-term bound chain holds in both $\mathbb{N}\infty$ and $\mathbb{N}$. -/
theorem finite_enatAlgZeroSumConst_lt_top_and_bounds {S K : Type*} [AddCommSemigroup S]
    [Fintype S] {hP : Semigroup.IsPeriodic (Multiplicative S)} [Field K]
    (hcond : IsSplittingField S hP K ∨
      ∃ p : ℕ, p.Prime ∧ CharP K p ∧ ∃ t : ℕ, (AddSemigroup.exponent S hP : ℕ) = p ^ t) :
    enatAlgZeroSumConst S K hP < ⊤ ∧
      ((⨆ a : S, schutzenbergerInv S K hP a) ≤ enatAlgZeroSumConst S K hP ∧
       enatAlgZeroSumConst S K hP ≤ (⨆ a : S, (epsilon hP a : ℕ∞) *
           relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) +
           schutzenbergerInv S K hP a) ∧
       (⨆ a : S, (epsilon hP a : ℕ∞) * relDavenportConstant (greenHAddCon S).Quotient
           (greenHAddConMk S a) + schutzenbergerInv S K hP a) ≤
         (⨆ a : S, (epsilon hP a : ℕ∞) * (idealChainDepth S a + 1) +
           schutzenbergerInv S K hP a)) ∧
      (Finset.univ.sup (fun a : S ↦ finSchutzenbergerInv S K hP a) ≤ algZeroSumConst S K hP ∧
       algZeroSumConst S K hP ≤ Finset.univ.sup (fun a : S ↦ epsilon hP a *
           ENat.toNat (relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a)) +
           finSchutzenbergerInv S K hP a) ∧
       Finset.univ.sup (fun a : S ↦ epsilon hP a *
           ENat.toNat (relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a)) +
           finSchutzenbergerInv S K hP a) ≤
         Finset.univ.sup (fun a : S ↦ epsilon hP a * (finIdealChainDepth S a + 1) +
           finSchutzenbergerInv S K hP a)) := by
  have hsch_lt : ∀ a : S, schutzenbergerInv S K hP a < ⊤ := fun a ↦ by
    by_cases hSt : (stabIn S (Multiplicative.toAdd ''
        Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty
    · rw [schutzenbergerInv_of_stabIn_nonempty S K hP hSt]
      have hfinG : Finite (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a)) :=
        Finite.of_injective _ (Semigroup.schutzenbergerGroup_apply_injective
          ⟨Multiplicative.ofAdd a, Semigroup.mem_greenHClass_self _⟩)
      have hfinΓ : Finite (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a))) :=
        @Finite.of_equiv _ _ hfinG Additive.ofMul
      rcases hcond with hSplit | ⟨p, hp, hchar, t, ht⟩
      · have : HasEnoughRootsOfUnity K (AddMonoid.exponent
            (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a)))) :=
          (hSplit.schutzenbergerGroup hSt).2
        exact AddCommGroup.enatAlgZeroSumConst_lt_top_of_hasEnoughRootsOfUnity _ K
      · have hdvd : AddMonoid.exponent
            (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a))) ∣ p ^ t :=
          ht ▸ exponent_schutzenbergerGroup_dvd_exponent hP hSt
        exact (IsAddPGroup.of_exponent_dvd_pow hdvd).enatAlgZeroSumConst_lt_top_of_charP hp K
    · rw [schutzenbergerInv_of_not_stabIn_nonempty S K hP hSt]; exact WithTop.coe_lt_top 0
  have hfin : enatAlgZeroSumConst S K hP < ⊤ :=
    (enatAlgZeroSumConst_lt_top_iff_forall_of_finite hP K).mpr hsch_lt
  have h_enat_12 := enatAlgZeroSumConst_between_iSup hP K
  have h_enat_3 :
      (⨆ a : S, (epsilon hP a : ℕ∞) * relDavenportConstant (greenHAddCon S).Quotient
          (greenHAddConMk S a) + schutzenbergerInv S K hP a) ≤
        ⨆ a : S, (epsilon hP a : ℕ∞) * (idealChainDepth S a + 1) +
          schutzenbergerInv S K hP a := by
    refine iSup_le fun a ↦ le_iSup_of_le a ?_
    have hle := relDavenportConstant_greenHQuot_le_idealChainDepth_add_one S a; gcongr
  have h_nat_12 := algZeroSumConst_between_sup_of_fintype hP K hfin
  have h_nat_3 :
      Finset.univ.sup (fun a : S ↦ epsilon hP a *
          ENat.toNat (relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a)) +
          finSchutzenbergerInv S K hP a) ≤
        Finset.univ.sup (fun a : S ↦ epsilon hP a * (finIdealChainDepth S a + 1) +
          finSchutzenbergerInv S K hP a) := by
    refine Finset.sup_le fun a _ ↦ le_trans ?_ (Finset.le_sup (Finset.mem_univ a))
    have hpsi : ENat.toNat (relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a)) ≤
        finIdealChainDepth S a + 1 := by
      have hle := relDavenportConstant_greenHQuot_le_idealChainDepth_add_one S a
      rw [← ENat.natCast_toNat (idealChainDepth_lt_top_of_finite a).ne, ← finIdealChainDepth_def,
        ← Nat.cast_one, ← Nat.cast_add] at hle
      exact ENat.toNat_le_of_le_natCast hle
    gcongr
  exact ⟨hfin, ⟨h_enat_12.1, h_enat_12.2, h_enat_3⟩, ⟨h_nat_12.1, h_nat_12.2, h_nat_3⟩⟩

end FiniteSemigroupTheorem

end Papers.arxiv_2509_18724

end
