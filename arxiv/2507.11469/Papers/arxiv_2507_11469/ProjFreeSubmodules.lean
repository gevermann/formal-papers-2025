module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Harman, "The permutation dimension of
   the Klein 4-group", arXiv:2507.11469, https://arxiv.org/abs/2507.11469, DOI:
   https://doi.org/10.1007/s10468-026-10424-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11469.DimensionOneResolutions
public import Papers.arxiv_2507_11469.PencilsAndClassification
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Projective-Free Permutation Modules and Their Submodules

Formalization of Section 4.A of Henry Harman, *"The permutation dimension of
the Klein 4-group"* (`arXiv:2507.11469`): projective-free `k[G]`-modules (`IsProjFree`),
characterization `isProjFree_perm_iff_directSum` and splitting `exists_projFree_perm_compl`,
Remark 4.1 (`rem:pfhom`) via `kleinThreeKerSpace`, Propositions 4.2–4.7 (`prop_mker`..`prop_efker`),
Theorem 4.8 (`thm_pfsub_indec`, `thm_pfsub`), and closing embeddings `mModOne_embed_et_einf`,
`mModTwo_embed_et_et1_einf`. Proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`. Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2507_11469

open Polynomial
open scoped MonoidAlgebra DirectSum

universe w

section ProjectiveFreePerm

/-- A `k[G]`-module `M` is **projective-free** if it has no nonzero projective direct summand
(Section 4.A). -/
def IsProjFree (k G M : Type*) [Field k] [Group G] [AddCommGroup M] [Module k[G] M] : Prop :=
  ∀ P : Submodule k[G] M, (∃ Q : Submodule k[G] M, IsCompl P Q) →
    Module.Projective k[G] P → P = ⊥

lemma isProjFree_def (k G M : Type*) [Field k] [Group G] [AddCommGroup M] [Module k[G] M] :
    IsProjFree k G M ↔ ∀ P : Submodule k[G] M, (∃ Q : Submodule k[G] M, IsCompl P Q) →
      Module.Projective k[G] P → P = ⊥ := Iff.rfl

theorem IsProjFree.of_linearEquiv {k G M N : Type*} [Field k] [Group G] [AddCommGroup M]
    [Module k[G] M] [AddCommGroup N] [Module k[G] N] (hM : IsProjFree k G M)
    (e : M ≃ₗ[k[G]] N) : IsProjFree k G N := by
  rintro P ⟨Q, hPQ⟩ hP; let eLat := Submodule.orderIsoMapComap e.symm
  exact eLat.injective ((hM (eLat P) ⟨eLat Q, eLat.isCompl hPQ⟩
    (Module.Projective.of_equiv (Submodule.equivMapOfInjective (e.symm : N →ₗ[k[G]] M)
      e.symm.injective P))).trans (OrderIso.map_bot eLat).symm)

/-- Any `k[V₄]`-module annihilated by `ab` is projective-free. -/
theorem isProjFree_of_ab_eq_zero {k G M : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ) [AddCommGroup M] [Module k[G] M]
    (hab : ∀ m : M, (aGen k σ * bGen k τ) • m = 0) : IsProjFree k G M := by
  intro P _ hP; by_contra hne
  let _ : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hne
  let _ : Module.Free k[G] P := (klein_moduleProjective_iff_moduleFree k P).mp hP
  let B := Module.Free.chooseBasis k[G] P; obtain ⟨x, hx0⟩ := exists_ne (0 : P)
  obtain ⟨i, _⟩ := Finsupp.support_nonempty_iff.mpr
    (fun h ↦ hx0 (B.repr.injective (h.trans (map_zero _).symm)))
  have h1 : B.repr ((aGen k σ * bGen k τ) • B i) i = aGen k σ * bGen k τ := by
    rw [map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  rw [show (aGen k σ * bGen k τ) • B i = 0 from Subtype.ext (hab (B i : M)), map_zero,
    Finsupp.zero_apply] at h1
  exact aGen_mul_bGen_ne_zero k hσ hτ hστ h1.symm

private lemma isCompl_range_ker_of_comp {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {f : A →ₗ[R] B} {g : B →ₗ[R] A} (hgf : g.comp f = LinearMap.id) :
    Function.Injective f ∧ IsCompl (LinearMap.range f) (LinearMap.ker g) := by
  refine ⟨fun x y hxy ↦ ?_, Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · simpa [LinearMap.comp_apply] using
      (LinearMap.congr_fun hgf x).symm.trans ((congrArg g hxy).trans (LinearMap.congr_fun hgf y))
  · rintro _ ⟨y, rfl⟩ hy
    have hy0 : y = 0 := by
      simpa using (LinearMap.congr_fun hgf y).symm.trans (LinearMap.mem_ker.mp hy)
    simp [hy0]
  · intro m _; rw [← sub_add_cancel m (f (g m)), add_comm]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨g m, rfl⟩) (Submodule.mem_sup_right <| by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hgf, LinearMap.id_apply, sub_self])

private lemma subsingleton_of_range_eq_bot {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {f : A →ₗ[R] B} (hf : Function.Injective f)
    (hbot : LinearMap.range f = ⊥) : Subsingleton A := ⟨fun x y ↦ hf <| by
  have hx : f x ∈ (⊥ : Submodule R B) := hbot ▸ ⟨x, rfl⟩
  have hy : f y ∈ (⊥ : Submodule R B) := hbot ▸ ⟨y, rfl⟩
  rw [Submodule.mem_bot] at hx hy; exact hx.trans hy.symm⟩

private lemma moduleProjective_dualMod_of_projective {k G P : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] [AddCommGroup P] [Module k P] [Module k[G] P]
    [IsScalarTower k k[G] P] [FiniteDimensional k P] (hP : Module.Projective k[G] P) :
    Module.Projective k[G] (DualMod k G P) := by
  classical
  let _ : Module.Free k[G] P := (klein_moduleProjective_iff_moduleFree k P).mp hP
  let _ : Module.Finite k[G] P := Module.Finite.of_restrictScalars_finite k k[G] P
  let B := Module.Free.chooseBasis k[G] P; let ι := Module.Free.ChooseBasisIndex k[G] P
  let _ : Finite ι := Module.Finite.finite_basis B; let _ := Fintype.ofFinite ι
  let ePi : P ≃ₗ[k[G]] (ι → RegMod k G) :=
    B.repr.trans (Finsupp.linearEquivFunOnFinite k[G] k[G] ι)
  obtain ⟨eReg⟩ := dualMod_regMod k G
  exact Module.Projective.of_equiv ((dualMapEquiv ePi.symm).trans ((dualMod_pi k G
    (fun _ : ι ↦ RegMod k G)).trans ((LinearEquiv.piCongrRight fun _ ↦ eReg).trans
      (Finsupp.linearEquivFunOnFinite k[G] k[G] ι).symm))).symm

/-- The contragredient dual of a finite-dimensional projective-free `k[V₄]`-module is
projective-free. -/
theorem IsProjFree.dualMod {k G M : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [FiniteDimensional k M] (hM : IsProjFree k G M) : IsProjFree k G (DualMod k G M) := by
  rintro P ⟨Q, hPQ⟩ hP
  let PGrp : AddSubgroup (DualMod k G M) :=
    { carrier := P, add_mem' := P.add_mem', zero_mem' := P.zero_mem',
      neg_mem' := fun hx ↦ by rw [← neg_one_smul k[G]]; exact P.smul_mem (-1) hx }
  let _ : AddCommGroup P := PGrp.toAddCommGroup
  let _ : Module k P :=
    { smul := fun c x ↦ ⟨c • (x : DualMod k G M), by
        rw [← one_smul k[G] (x : DualMod k G M), ← smul_assoc]
        exact P.smul_mem (c • (1 : k[G])) x.2⟩
      one_smul := fun x ↦ Subtype.ext (one_smul k (x : DualMod k G M))
      mul_smul := fun a b x ↦ Subtype.ext (mul_smul a b (x : DualMod k G M))
      smul_zero := fun a ↦ Subtype.ext (smul_zero a)
      smul_add := fun a x y ↦ Subtype.ext (smul_add a (x : DualMod k G M) (y : DualMod k G M))
      add_smul := fun a b x ↦ Subtype.ext (add_smul a b (x : DualMod k G M))
      zero_smul := fun x ↦ Subtype.ext (zero_smul k (x : DualMod k G M)) }
  let _ : IsScalarTower k k[G] P :=
    ⟨fun c g x ↦ Subtype.ext (smul_assoc c g (x : DualMod k G M))⟩
  let _ : FiniteDimensional k P :=
    Module.Finite.of_injective ((dualModEquiv k G M).toLinearMap.comp (P.subtype.restrictScalars k))
      ((dualModEquiv k G M).injective.comp Subtype.val_injective)
  let _ : Module.Projective k[G] (DualMod k G P) := moduleProjective_dualMod_of_projective hP
  have hex : ∀ x : DualMod k G M, ∃ pq : P × Q, (pq.1 : DualMod k G M) + pq.2 = x := fun x ↦ by
    rcases Submodule.mem_sup.mp (hPQ.sup_eq_top ▸ Submodule.mem_top : x ∈ P ⊔ Q) with
      ⟨p, hp, q, hq, hpq⟩
    exact ⟨(⟨p, hp⟩, ⟨q, hq⟩), hpq⟩
  have huniq : ∀ (p₁ p₂ : P) (q₁ q₂ : Q),
      (p₁ : DualMod k G M) + q₁ = (p₂ : DualMod k G M) + q₂ → p₁ = p₂ := fun p₁ p₂ q₁ q₂ h ↦ by
    have h' : (p₁ : DualMod k G M) + q₁ = q₂ + p₂ :=
      (h : (p₁ : DualMod k G M) + q₁ = p₂ + q₂).trans (add_comm _ _)
    have hp2 : -(p₂ : DualMod k G M) ∈ P := by
      rw [← neg_one_smul k[G]]; exact P.smul_mem (-1) p₂.2
    have hq1 : -(q₁ : DualMod k G M) ∈ Q := by
      rw [← neg_one_smul k[G]]; exact Q.smul_mem (-1) q₁.2
    have hmem : (p₁ : DualMod k G M) - p₂ ∈ P ⊓ Q :=
      ⟨by rw [sub_eq_add_neg]; exact P.add_mem p₁.2 hp2,
       by rw [sub_eq_sub_iff_add_eq_add.mpr h', sub_eq_add_neg]; exact Q.add_mem q₂.2 hq1⟩
    rw [hPQ.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem; exact Subtype.ext hmem
  let ι : P →ₗ[k[G]] DualMod k G M := P.subtype
  let π : DualMod k G M →ₗ[k[G]] P :=
    { toFun := fun x ↦ (Classical.choose (hex x)).1
      map_add' := fun x y ↦ huniq _ _ ((Classical.choose (hex (x + y))).2)
        ((Classical.choose (hex x)).2 + (Classical.choose (hex y)).2) <| by
          let p1 : DualMod k G M := (Classical.choose (hex x)).1
          let q1 : DualMod k G M := (Classical.choose (hex x)).2
          let p2 : DualMod k G M := (Classical.choose (hex y)).1
          let q2 : DualMod k G M := (Classical.choose (hex y)).2
          calc ((Classical.choose (hex (x + y))).1 : DualMod k G M) +
                (Classical.choose (hex (x + y))).2 = x + y := Classical.choose_spec (hex (x + y))
            _ = (p1 + q1) + (p2 + q2) := by
              rw [Classical.choose_spec (hex x), Classical.choose_spec (hex y)]
            _ = (p1 + p2) + (q1 + q2) := add_add_add_comm p1 q1 p2 q2
      map_smul' := fun r x ↦ huniq _ _ (Classical.choose (hex (r • x))).2
        (r • (Classical.choose (hex x)).2) <| by
          calc ((Classical.choose (hex (r • x))).1 : DualMod k G M) +
                (Classical.choose (hex (r • x))).2 = r • x := Classical.choose_spec (hex (r • x))
            _ = r • (((Classical.choose (hex x)).1 : DualMod k G M) +
                (Classical.choose (hex x)).2) := by rw [Classical.choose_spec (hex x)]
            _ = ((r • (Classical.choose (hex x)).1 : P) : DualMod k G M) +
                ((r • (Classical.choose (hex x)).2 : Q) : DualMod k G M) := by
              rw [smul_add]; rfl }
  have hcomp : π.comp ι = LinearMap.id := LinearMap.ext fun p ↦
    huniq _ p (Classical.choose (hex (p : DualMod k G M))).2 0 <| by
      change ((Classical.choose (hex (p : DualMod k G M))).1 : DualMod k G M) +
        (Classical.choose (hex (p : DualMod k G M))).2 = (p : DualMod k G M) + 0
      rw [Classical.choose_spec (hex (p : DualMod k G M)), add_zero]
  let f : DualMod k G P →ₗ[k[G]] M := (dualDualEquiv k G M).symm.toLinearMap ∘ₗ dualMap π
  let g : M →ₗ[k[G]] DualMod k G P := dualMap ι ∘ₗ (dualDualEquiv k G M).toLinearMap
  have hgf : g.comp f = LinearMap.id := by
    ext x; change dualMap ι ((dualDualEquiv k G M) ((dualDualEquiv k G M).symm (dualMap π x))) = x
    rw [(dualDualEquiv k G M).apply_symm_apply, ← LinearMap.comp_apply, ← dualMap_comp, hcomp,
      dualMap_id, LinearMap.id_apply]
  obtain ⟨hf_inj, hcompl⟩ :=
    isCompl_range_ker_of_comp (A := DualMod k G P) (B := M) hgf
  let _ : Subsingleton (DualMod k G P) := subsingleton_of_range_eq_bot hf_inj
    (hM (LinearMap.range f) ⟨LinearMap.ker g, hcompl⟩
      (Module.Projective.of_equiv (LinearEquiv.ofInjective f hf_inj)))
  let _ : Subsingleton P := Module.finrank_zero_iff.mp
    (by rw [← dualMod_finrank k G P, Module.finrank_zero_of_subsingleton])
  exact (Submodule.eq_bot_iff P).mpr fun x hx ↦ Subtype.ext_iff.mp (Subsingleton.elim ⟨x, hx⟩ 0)

/-- Predicate characterizing `{k, E_t, E_{t+1}, E_∞}` (projective-free indecomposable permutation
`k[V₄]`-modules, Section 4.A). -/
def IsProjFreeDimZeroIndec (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    (M : Type*) [AddCommGroup M] [Module k[G] M] : Prop :=
  Nonempty (M ≃ₗ[k[G]] TrivialMod k G) ∨ Nonempty (M ≃ₗ[k[G]] EMod k hσ hτ hστ Polynomial.X) ∨
  Nonempty (M ≃ₗ[k[G]] EMod k hσ hτ hστ (Polynomial.X + 1)) ∨
  Nonempty (M ≃ₗ[k[G]] EInfMod k hσ hτ hστ 1)

section DimZeroIndecProps
variable {k G M N : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ} [AddCommGroup M] [Module k[G] M]

lemma IsProjFreeDimZeroIndec.of_linearEquiv [AddCommGroup N] [Module k[G] N]
    (hM : IsProjFreeDimZeroIndec k hσ hτ hστ M) (e : M ≃ₗ[k[G]] N) :
    IsProjFreeDimZeroIndec k hσ hτ hστ N := by
  rcases hM with h | h | h | h <;> obtain ⟨e'⟩ := h
  exacts [Or.inl ⟨e.symm.trans e'⟩, Or.inr (Or.inl ⟨e.symm.trans e'⟩),
    Or.inr (Or.inr (Or.inl ⟨e.symm.trans e'⟩)), Or.inr (Or.inr (Or.inr ⟨e.symm.trans e'⟩))]

lemma IsProjFreeDimZeroIndec.isDimZeroIndec (hM : IsProjFreeDimZeroIndec k hσ hτ hστ M) :
    IsDimZeroIndec k hσ hτ hστ M := by
  rcases hM with h | h | h | h
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
    Or.inr (Or.inr (Or.inr (Or.inl h)))]

theorem IsProjFreeDimZeroIndec.isPermModule [Module k M] [IsScalarTower k k[G] M]
    (hM : IsProjFreeDimZeroIndec k hσ hτ hστ M) : IsPermModule k G M :=
  hM.isDimZeroIndec.isPermModule k hσ hτ hστ

theorem IsProjFreeDimZeroIndec.isIndecomposableModule (hM : IsProjFreeDimZeroIndec k hσ hτ hστ M) :
    TauCeti.IsIndecomposableModule k[G] M := hM.isDimZeroIndec.isIndecomposableModule k hσ hτ hστ

lemma IsProjFreeDimZeroIndec.ab_eq_zero (hM : IsProjFreeDimZeroIndec k hσ hτ hστ M) (m : M) :
    (aGen k σ * bGen k τ) • m = 0 := by
  rcases hM with h | h | h | h <;> obtain ⟨e⟩ := h
  · exact e.injective (by simpa using trivialMod_ab_eq_zero k G σ τ (e m))
  · exact e.injective (by simpa using ePolyMod_ab_eq_zero k hσ hτ hστ _ _ (e m))
  · exact e.injective (by simpa using ePolyMod_ab_eq_zero k hσ hτ hστ _ _ (e m))
  · exact e.injective (by simpa using eInfMod_ab_eq_zero k hσ hτ hστ 1 (e m))

theorem IsProjFreeDimZeroIndec.isProjFree (hM : IsProjFreeDimZeroIndec k hσ hτ hστ M) :
    IsProjFree k G M := isProjFree_of_ab_eq_zero hσ hτ hστ hM.ab_eq_zero
end DimZeroIndecProps

/-- A `p`-permutation `k[V₄]`-module is projective-free if and only if it decomposes as a finite
direct sum of `{k, E_t, E_{t+1}, E_∞}` (Section 4.A). -/
theorem isProjFree_perm_iff_directSum (k : Type*) {G : Type*} {M : Type w}
    [Field k] [CharP k 2] [Group G] [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1)
    (hστ : σ ≠ τ) [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (hM : IsPermModule k G M) :
    IsProjFree k G M ↔
      ∃ (n : ℕ) (N : Fin n → Type w) (_ : ∀ i, AddCommGroup (N i))
        (_ : ∀ i, Module k (N i)) (_ : ∀ i, Module k[G] (N i))
        (_ : ∀ i, IsScalarTower k k[G] (N i)),
        (∀ i, IsProjFreeDimZeroIndec k hσ hτ hστ (N i)) ∧ Nonempty (M ≃ₗ[k[G]] ⨁ i, N i) := by
  classical
  constructor
  · intro hPF; let _ : FiniteDimensional k M := hM.finiteDimensional
    obtain ⟨n, N, _, _, _, _, hN, ⟨e⟩⟩ := (isPermModule_iff_directSum_dim0 k hσ hτ hστ).mp hM
    refine ⟨n, N, inferInstance, inferInstance, inferInstance, inferInstance, fun i ↦ ?_, ⟨e⟩⟩
    rcases hN i with h | h | h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
      Or.inr (Or.inr (Or.inr h)), by
      exfalso; obtain ⟨ei⟩ := h
      let f := e.symm.toLinearMap ∘ₗ DirectSum.lof k[G] (Fin n) N i
      let g := (DirectSum.component k[G] (Fin n) N i).comp e.toLinearMap
      obtain ⟨hf_inj, hcompl⟩ := isCompl_range_ker_of_comp (f := f) (g := g)
        (by ext x; simp [f, g, DirectSum.component.lof_self])
      let _ : Subsingleton (N i) := subsingleton_of_range_eq_bot hf_inj
        (hPF (LinearMap.range f) ⟨LinearMap.ker g, hcompl⟩
          (Module.Projective.of_equiv ((LinearEquiv.ofInjective f hf_inj).symm.trans ei).symm))
      exact one_ne_zero (ei.symm.injective (Subsingleton.elim _ _))]
  · rintro ⟨n, N, _, _, _, _, hN, ⟨e⟩⟩
    refine isProjFree_of_ab_eq_zero hσ hτ hστ fun m ↦ e.injective ?_
    rw [map_smul, map_zero]
    induction e m using DirectSum.induction_on with
    | zero => exact smul_zero _
    | of i y =>
      change (aGen k σ * bGen k τ) • DirectSum.lof k[G] (Fin n) N i y = 0
      rw [← LinearMap.map_smul, (hN i).ab_eq_zero, map_zero]
    | add _ _ hx hy => rw [smul_add, hx, hy, add_zero]

/-- Every `p`-permutation `k[V₄]`-module splits as `P = P_pf ⊕ P_proj` with `P_pf` projective-free
permutation and `P_proj` projective. -/
theorem exists_projFree_perm_compl {k G : Type*} {P : Type w} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    (hP : IsPermModule k G P) :
    ∃ Ppf Pproj : Submodule k[G] P, IsCompl Ppf Pproj ∧ IsPermModule k G Ppf ∧
      IsProjFree k G Ppf ∧ Module.Projective k[G] Pproj := by
  classical
  let _ : FiniteDimensional k P := hP.finiteDimensional
  obtain ⟨σ, τ, hσ, hτ, hστ⟩ := klein_exists_gens (G := G)
  obtain ⟨n, N, _, _, _, _, hN, ⟨eDS⟩⟩ := (isPermModule_iff_directSum_dim0 k hσ hτ hστ).mp hP
  let isReg : Fin n → Prop := fun i ↦ Nonempty (N i ≃ₗ[k[G]] RegMod k G)
  let A := {i : Fin n // ¬ isReg i}; let B := {i : Fin n // isReg i}
  let toA : (⨁ i : A, N i.1) →ₗ[k[G]] ⨁ i : Fin n, N i :=
    DirectSum.toModule k[G] A _ fun i ↦ DirectSum.lof k[G] (Fin n) N i.1
  let toB : (⨁ j : B, N j.1) →ₗ[k[G]] ⨁ i : Fin n, N i :=
    DirectSum.toModule k[G] B _ fun j ↦ DirectSum.lof k[G] (Fin n) N j.1
  let pA : (⨁ i : Fin n, N i) →ₗ[k[G]] ⨁ i : A, N i.1 := DirectSum.toModule k[G] (Fin n) _ fun i ↦
    if h : isReg i then 0 else DirectSum.lof k[G] A (fun a ↦ N a.1) ⟨i, h⟩
  let pB : (⨁ i : Fin n, N i) →ₗ[k[G]] ⨁ j : B, N j.1 := DirectSum.toModule k[G] (Fin n) _ fun i ↦
    if h : isReg i then DirectSum.lof k[G] B (fun b ↦ N b.1) ⟨i, h⟩ else 0
  have hAA : pA.comp toA = LinearMap.id := DirectSum.linearMap_ext k[G] fun i ↦
    LinearMap.ext fun v ↦ by simp [toA, pA, i.2]; rfl
  have hAB : pA.comp toB = 0 := DirectSum.linearMap_ext k[G] fun j ↦
    LinearMap.ext fun v ↦ by simp [toB, pA, j.2]
  have hBB : pB.comp toB = LinearMap.id := DirectSum.linearMap_ext k[G] fun j ↦
    LinearMap.ext fun v ↦ by simp [toB, pB, j.2]; rfl
  let f1 := eDS.symm.toLinearMap ∘ₗ toA; let f2 := eDS.symm.toLinearMap ∘ₗ toB
  have hf1 : Function.Injective f1 := eDS.symm.injective.comp fun x y h ↦ by
    simpa [LinearMap.comp_apply] using
      (LinearMap.congr_fun hAA x).symm.trans ((congrArg pA h).trans (LinearMap.congr_fun hAA y))
  have hf2 : Function.Injective f2 := eDS.symm.injective.comp fun x y h ↦ by
    simpa [LinearMap.comp_apply] using
      (LinearMap.congr_fun hBB x).symm.trans ((congrArg pB h).trans (LinearMap.congr_fun hBB y))
  have hNA : ∀ i : A, IsProjFreeDimZeroIndec k hσ hτ hστ (N i.1) := fun i ↦ by
    rcases hN i.1 with h | h | h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
      Or.inr (Or.inr (Or.inr h)), absurd h i.2]
  have eA : LinearMap.range f1 ≃ₗ[k[G]] ⨁ i : A, N i.1 := (LinearEquiv.ofInjective f1 hf1).symm
  have eB : LinearMap.range f2 ≃ₗ[k[G]] (B →₀ k[G]) :=
    (LinearEquiv.ofInjective f2 hf2).symm.trans ((DFinsupp.mapRange.linearEquiv fun j : B ↦
      j.2.some).trans ((DirectSum.linearEquivFunOnFintype k[G] B (fun _ ↦ RegMod k G)).trans
        (Finsupp.linearEquivFunOnFinite k[G] k[G] B).symm))
  refine ⟨LinearMap.range f1, LinearMap.range f2, ⟨Submodule.disjoint_def.mpr ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun p _ ↦ ?_)⟩, ?_, ?_, Module.Projective.of_equiv eB.symm⟩
  · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have ha : (pA.comp toA) a = (pA.comp toB) b := by
      simpa [f1, f2] using congrArg (pA ∘ₗ eDS.toLinearMap) hb.symm
    rw [hAA, hAB] at ha; simp at ha; simp [ha]
  · rw [← eDS.symm_apply_apply p]
    induction eDS p using DirectSum.induction_on with
    | zero => simp
    | of i y =>
      by_cases h : isReg i
      · exact Submodule.mem_sup_right ⟨DirectSum.lof k[G] B (fun b ↦ N b.1) ⟨i, h⟩ y,
          by simp [f2, toB]; rfl⟩
      · exact Submodule.mem_sup_left ⟨DirectSum.lof k[G] A (fun a ↦ N a.1) ⟨i, h⟩ y,
          by simp [f1, toA]; rfl⟩
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · exact (isPermModule_of_directSum_dim0 k hσ hτ hστ (fun i : A ↦ (hNA i).isDimZeroIndec)
      (LinearEquiv.refl k[G] _)).of_linearEquiv eA.symm
  · refine (isProjFree_of_ab_eq_zero hσ hτ hστ fun x ↦ ?_).of_linearEquiv eA.symm
    induction x using DirectSum.induction_on with
    | zero => exact smul_zero _
    | of i y =>
      change (aGen k σ * bGen k τ) • DirectSum.lof k[G] A (fun j ↦ N j.1) i y = 0
      rw [← LinearMap.map_smul, (hNA i).ab_eq_zero, map_zero]
    | add _ _ hx hy => rw [smul_add, hx, hy, add_zero]

end ProjectiveFreePerm

section RemarkPfHom

/-- The `k`-subspace `ker(a) + ker(a + b) + ker(b)` of a `k[G]`-module `N` (Remark 4.1). -/
noncomputable def kleinThreeKerSpace (k : Type*) {G : Type*} [Field k] [Group G] (σ τ : G)
    (N : Type*) [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N] :
    Submodule k N :=
  LinearMap.ker (aActionMap k σ N) ⊔ LinearMap.ker (abSumActionMap k σ τ N) ⊔
    LinearMap.ker (bActionMap k τ N)

theorem kleinThreeKerSpace_map_eq {k G M N : Type*} [Field k] [Group G] (σ τ : G)
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (e : M ≃ₗ[k[G]] N) :
    Submodule.map (e.restrictScalars k).toLinearMap (kleinThreeKerSpace k σ τ M) =
      kleinThreeKerSpace k σ τ N := by
  have hker : ∀ {fM : M →ₗ[k] M} {fN : N →ₗ[k] N}, (∀ m, fN (e m) = e (fM m)) →
      Submodule.map (e.restrictScalars k).toLinearMap (LinearMap.ker fM) = LinearMap.ker fN := by
    intro fM fN hf; ext y; rw [Submodule.mem_map, LinearMap.mem_ker]; constructor
    · rintro ⟨x, hx, rfl⟩; change fN (e x) = 0; rw [hf, LinearMap.mem_ker.mp hx, map_zero]
    · intro hy; refine ⟨e.symm y, LinearMap.mem_ker.mpr ?_, e.apply_symm_apply y⟩
      exact e.injective (by rw [← hf, e.apply_symm_apply, hy, map_zero])
  simp only [kleinThreeKerSpace, Submodule.map_sup]
  refine congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) (hker ?_) (hker ?_)) (hker ?_) <;>
    intro m <;> simp [e.map_smul]

theorem kleinThreeKerSpace_transport_top {k G M N : Type*} [Field k] [Group G] (σ τ : G)
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (e : M ≃ₗ[k[G]] N) (hM : kleinThreeKerSpace k σ τ M = ⊤) :
    kleinThreeKerSpace k σ τ N = ⊤ := by
  rw [← kleinThreeKerSpace_map_eq σ τ e, hM, Submodule.map_top,
    LinearMap.range_eq_top.mpr (e.restrictScalars k).surjective]

private lemma kleinThreeKerSpace_eq_top_of_degen {k G N : Type*} [Field k] [CharP k 2]
    [Group G] {σ τ : G} (hdeg : ¬ (σ ≠ 1 ∧ τ ≠ 1 ∧ σ ≠ τ))
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N] :
    kleinThreeKerSpace k σ τ N = ⊤ := by
  rw [kleinThreeKerSpace]; by_cases hσ : σ = 1
  · subst hσ; have h : LinearMap.ker (aActionMap k (1 : G) N) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      rw [LinearMap.mem_ker, aActionMap_apply, aGen_def, ← MonoidAlgebra.one_def,
        monoidAlgebra_add_self, zero_smul]
    simp [h]
  · by_cases hτ : τ = 1
    · subst hτ; have h : LinearMap.ker (bActionMap k (1 : G) N) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
        rw [LinearMap.mem_ker, bActionMap_apply, bGen_def, ← MonoidAlgebra.one_def,
          monoidAlgebra_add_self, zero_smul]
      simp [h]
    · have hστ : σ = τ := by tauto
      subst hστ; have h : LinearMap.ker (abSumActionMap k σ σ N) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
        rw [LinearMap.mem_ker, abSumActionMap_apply, aGen_def, bGen_def,
          show (MonoidAlgebra.single σ (1 : k) + 1) + (MonoidAlgebra.single σ (1 : k) + 1) = 0 from
            monoidAlgebra_add_self k _, zero_smul]
      simp [h]

private lemma asModuleEquiv_smul {k G E X : Type*} [Field k] [Group G] [AddCommGroup E]
    [Module k E] [AddCommGroup X] [Module k X] [Module k[G] X] (e : X ≃ₗ[k] E) (g : k[G])
    (op : E →ₗ[k] E) (h : ∀ p, g • e.symm p = e.symm (op p)) (x : X) :
    e (g • x) = op (e x) := by
  conv_lhs => rw [← e.symm_apply_apply x, h]; exact e.apply_symm_apply _

private lemma ePolyMod_ker_iff {k G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ} (f : k[X]) (n : ℕ)
    (x : EPolyMod k hσ hτ hστ f n) :
    let e := (ePolyModRep k hσ hτ hστ f n).asModuleEquiv
    (aActionMap k σ _ x = 0 ↔ (e x).1 = 0) ∧
    (bActionMap k τ _ x = 0 ↔ AdjoinRoot.root (f ^ n) * (e x).1 = 0) ∧
    (abSumActionMap k σ τ _ x = 0 ↔ (AdjoinRoot.root (f ^ n) + 1) * (e x).1 = 0) := by
  intro e
  have ha := asModuleEquiv_smul e _ (ePolyAOp k f n)
    (fun p ↦ mkKleinRep_aGen_smul _ _ _ _ _ _ _ _ _ p) x
  have hb := asModuleEquiv_smul e _ (ePolyBOp k f n)
    (fun p ↦ mkKleinRep_bGen_smul _ _ _ _ _ _ _ _ _ p) x
  refine ⟨?_, ?_, ?_⟩
  · rw [aActionMap_apply, ← e.map_eq_zero_iff, ha, ePolyAOp_apply]; simp
  · rw [bActionMap_apply, ← e.map_eq_zero_iff, hb, ePolyBOp_apply]; simp
  · rw [abSumActionMap_apply, ← e.map_eq_zero_iff, add_smul, map_add, ha, hb, ePolyAOp_apply,
      ePolyBOp_apply, Prod.mk_add_mk, add_zero]
    simp [show (e x).1 + AdjoinRoot.root (f ^ n) * (e x).1 =
      (AdjoinRoot.root (f ^ n) + 1) * (e x).1 by ring]

private lemma isProjFreeDimZeroIndec_mem_kleinThreeKerSpace {k G N : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    {M : Type*} [AddCommGroup M] [Module k[G] M] (hM : IsProjFreeDimZeroIndec k hσ hτ hστ M)
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (ψ : M →ₗ[k[G]] N) (y : M) : ψ y ∈ kleinThreeKerSpace k σ τ N := by
  rcases hM with h | h | h | h <;> obtain ⟨e⟩ := h
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left (LinearMap.mem_ker.mpr ?_))
    rw [aActionMap_apply, ← ψ.map_smul, show aGen k σ • y = 0 from e.injective (by simp), map_zero]
  · refine Submodule.mem_sup_right (LinearMap.mem_ker.mpr ?_)
    have h0 : bGen k τ • e y = 0 := by
      have hk := (ePolyMod_ker_iff (hσ := hσ) (hτ := hτ) (hστ := hστ) Polynomial.X 1 (e y)).2.1
      rw [bActionMap_apply] at hk; refine hk.mpr ?_
      have hr : AdjoinRoot.root ((Polynomial.X : k[X]) ^ 1) = 0 := by
        rw [← AdjoinRoot.mk_X, AdjoinRoot.mk_eq_zero]; exact ⟨1, by ring⟩
      rw [hr, zero_mul]
    rw [bActionMap_apply, ← ψ.map_smul, show bGen k τ • y = 0 from e.injective (by simpa using h0),
      map_zero]
  · refine Submodule.mem_sup_left (Submodule.mem_sup_right (LinearMap.mem_ker.mpr ?_))
    have h0 : (aGen k σ + bGen k τ) • e y = 0 := by
      have hk :=
        (ePolyMod_ker_iff (hσ := hσ) (hτ := hτ) (hστ := hστ) (Polynomial.X + 1) 1 (e y)).2.2
      rw [abSumActionMap_apply] at hk; refine hk.mpr ?_
      have hr : AdjoinRoot.root ((Polynomial.X + 1 : k[X]) ^ 1) + 1 = 0 := by
        rw [← AdjoinRoot.mk_X, ← map_one (AdjoinRoot.mk _), ← map_add, AdjoinRoot.mk_eq_zero]
        exact ⟨1, by ring⟩
      rw [hr, zero_mul]
    rw [abSumActionMap_apply, ← ψ.map_smul,
      show (aGen k σ + bGen k τ) • y = 0 from e.injective (by simpa using h0), map_zero]
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left (LinearMap.mem_ker.mpr ?_))
    let eq := (eInfModRep k hσ hτ hστ 1).asModuleEquiv
    have h0 : aGen k σ • e y = 0 := eq.injective <| by
      rw [asModuleEquiv_smul eq _ (eInfAOp k 1)
        (fun p ↦ mkKleinRep_aGen_smul _ _ _ _ _ _ _ _ _ p) (e y), eInfAOp_apply, map_zero]
      ext r <;> simp
    rw [aActionMap_apply, ← ψ.map_smul, show aGen k σ • y = 0 from e.injective (by simpa using h0),
      map_zero]

/-- **Remark 4.1 (`rem:pfhom`)**: any `k[V₄]`-linear map out of a projective-free permutation module
`P` has image contained in `ker(a) + ker(a + b) + ker(b)`. -/
theorem range_le_kleinThreeKerSpace_of_isProjFree {k G P N : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G}
    [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (hPerm : IsPermModule k G P) (hPF : IsProjFree k G P) (φ : P →ₗ[k[G]] N) :
    LinearMap.range (φ.restrictScalars k) ≤ kleinThreeKerSpace k σ τ N := by
  classical
  by_cases h : σ ≠ 1 ∧ τ ≠ 1 ∧ σ ≠ τ
  · rcases h with ⟨hσ, hτ, hστ⟩
    obtain ⟨n, M, _, _, _, _, hM, ⟨e⟩⟩ := (isProjFree_perm_iff_directSum k hσ hτ hστ hPerm).mp hPF
    rintro _ ⟨p, rfl⟩; change φ p ∈ kleinThreeKerSpace k σ τ N; rw [← e.symm_apply_apply p]
    induction e p using DirectSum.induction_on with
    | zero => simp
    | of i y =>
      exact isProjFreeDimZeroIndec_mem_kleinThreeKerSpace hσ hτ hστ (hM i)
        (φ.comp (e.symm.toLinearMap.comp (DirectSum.lof k[G] (Fin n) M i))) y
    | add _ _ hx₁ hx₂ => rw [map_add, map_add]; exact Submodule.add_mem _ hx₁ hx₂
  · rw [kleinThreeKerSpace_eq_top_of_degen h]; exact le_top

/-- Corollary of Remark 4.1: if a projective-free permutation module surjects onto `N`, then
`ker(a) + ker(a + b) + ker(b) = N`. -/
theorem kleinThreeKerSpace_eq_top_of_surj_projFree {k G P N : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G}
    [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (hPerm : IsPermModule k G P) (hPF : IsProjFree k G P)
    {φ : P →ₗ[k[G]] N} (hφ : Function.Surjective φ) : kleinThreeKerSpace k σ τ N = ⊤ :=
  eq_top_iff.mpr fun n _ ↦ let ⟨p, hp⟩ := hφ n
    hp ▸ range_le_kleinThreeKerSpace_of_isProjFree hPerm hPF φ ⟨p, rfl⟩

/-- Remark 4.1 (`rem:pfhom`) for the trivial module: `ker(a) + ker(a+b) + ker(b) = k`. -/
theorem kleinThreeKerSpace_trivialMod (k G : Type*) [Field k] [CharP k 2] [Group G] (σ τ : G) :
    kleinThreeKerSpace k σ τ (TrivialMod k G) = ⊤ := by
  have hker : LinearMap.ker (aActionMap k σ (TrivialMod k G)) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ by rw [LinearMap.mem_ker, aActionMap_apply]; simp
  simp [kleinThreeKerSpace, hker]

private lemma span_ne_top_of_linearMap {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    {S : Set M} (φ : M →ₗ[k] k) (hS : ∀ s ∈ S, φ s = 0) {x : M} (hx : φ x ≠ 0) :
    Submodule.span k S ≠ ⊤ := fun htop ↦ hx <|
  Submodule.span_induction (p := fun y _ ↦ φ y = 0) hS (map_zero φ)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) (htop ▸ Submodule.mem_top)

/-- Remark 4.1 (`rem:pfhom`) for the regular module: `ker(a) + ker(a+b) + ker(b) = ⟨a, b⟩`. -/
theorem kleinThreeKerSpace_regMod (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ) :
    kleinThreeKerSpace k σ τ (RegMod k G) =
      Submodule.span k {aGen k σ, bGen k τ, aGen k σ * bGen k τ} := by
  let B := kleinBasis k hσ hτ hστ
  let S := Submodule.span k ({aGen k σ, bGen k τ, aGen k σ * bGen k τ} : Set (RegMod k G))
  have hmem : ∀ c₁ c₂ c₃ : k, c₁ • aGen k σ + c₂ • bGen k τ + c₃ • (aGen k σ * bGen k τ) ∈ S :=
    fun c₁ c₂ c₃ ↦ S.add_mem (S.add_mem (S.smul_mem _ (Submodule.subset_span (by simp)))
      (S.smul_mem _ (Submodule.subset_span (by simp))))
      (S.smul_mem _ (Submodule.subset_span (by simp)))
  have hba : bGen k τ * (aGen k σ * bGen k τ) = 0 := by
    rw [← mul_assoc, ← aGen_mul_bGen_comm, mul_assoc, bGen_sq, mul_zero]
  have haa : aGen k σ * (aGen k σ * bGen k τ) = 0 := by rw [← mul_assoc, aGen_sq, zero_mul]
  have ha_mul : ∀ c : Fin 4 → k, aGen k σ *
      (c 0 • 1 + c 1 • aGen k σ + c 2 • bGen k τ + c 3 • (aGen k σ * bGen k τ)) =
      c 0 • B 1 + c 2 • B 3 := fun c ↦ by
    rw [mul_add, mul_add, mul_add, mul_smul_comm, mul_one, mul_smul_comm, aGen_sq, smul_zero,
      add_zero, mul_smul_comm, mul_smul_comm, haa, smul_zero, add_zero]; simp [B]
  have hb_mul : ∀ c : Fin 4 → k, bGen k τ *
      (c 0 • 1 + c 1 • aGen k σ + c 2 • bGen k τ + c 3 • (aGen k σ * bGen k τ)) =
      c 0 • B 2 + c 1 • B 3 := fun c ↦ by
    rw [mul_add, mul_add, mul_add, mul_smul_comm, mul_one, mul_smul_comm, ← aGen_mul_bGen_comm,
      mul_smul_comm, bGen_sq, smul_zero, add_zero, mul_smul_comm, hba, smul_zero, add_zero]
    simp [B]
  refine le_antisymm (sup_le (sup_le ?_ ?_) ?_) (Submodule.span_le.mpr ?_)
  · intro x hx; obtain ⟨c, rfl, -⟩ := klein_basis_decomp k hσ hτ hστ x
    have hax := LinearMap.mem_ker.mp hx; rw [aActionMap_apply, smul_eq_mul, ha_mul] at hax
    have hc0 : c 0 = 0 := by simpa [B.coord_apply] using congrArg (B.coord 1) hax
    rw [hc0, zero_smul, zero_add]; exact hmem _ _ _
  · intro x hx; obtain ⟨c, rfl, -⟩ := klein_basis_decomp k hσ hτ hστ x
    have hx' := LinearMap.mem_ker.mp hx
    rw [abSumActionMap_apply, smul_eq_mul, add_mul, ha_mul, hb_mul] at hx'
    have hc0 : c 0 = 0 := by simpa [B.coord_apply] using congrArg (B.coord 1) hx'
    rw [hc0, zero_smul, zero_add]; exact hmem _ _ _
  · intro x hx; obtain ⟨c, rfl, -⟩ := klein_basis_decomp k hσ hτ hστ x
    have hbx := LinearMap.mem_ker.mp hx; rw [bActionMap_apply, smul_eq_mul, hb_mul] at hbx
    have hc0 : c 0 = 0 := by simpa [B.coord_apply] using congrArg (B.coord 2) hbx
    rw [hc0, zero_smul, zero_add]; exact hmem _ _ _
  · rintro y (rfl | rfl | rfl)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (by simp [aGen_sq]))
    · exact Submodule.mem_sup_right (by simp [bGen_sq])
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (by
        rw [LinearMap.mem_ker, aActionMap_apply, smul_eq_mul, haa]))

theorem kleinThreeKerSpace_regMod_ne_top (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ) :
    kleinThreeKerSpace k σ τ (RegMod k G) ≠ ⊤ := by
  rw [kleinThreeKerSpace_regMod k hσ hτ hστ]; let B := kleinBasis k hσ hτ hστ
  refine span_ne_top_of_linearMap (B.coord 0) ?_ (x := (1 : k[G])) ?_
  · rintro y (rfl | rfl | rfl)
    · rw [show aGen k σ = B 1 from by simp [B], B.coord_apply, B.repr_self]; simp
    · rw [show bGen k τ = B 2 from by simp [B], B.coord_apply, B.repr_self]; simp
    · rw [show aGen k σ * bGen k τ = B 3 from by simp [B], B.coord_apply, B.repr_self]; simp
  · rw [show (1 : k[G]) = B 0 from by simp [B], B.coord_apply, B.repr_self]; simp

end RemarkPfHom

section PropositionsKer

variable (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

omit [Group G] [IsKleinFour G] in
private lemma charTwo_eq_of_add_eq_zero {M : Type*} [AddCommGroup M] [Module k M] {x y : M}
    (h : x + y = 0) : x = y := by
  calc x = x + (y + y) := by rw [charTwo_add_self_smul k, add_zero]
    _ = (x + y) + y := (add_assoc _ _ _).symm
    _ = y := by rw [h, zero_add]

omit [CharP k 2] [Group G] [IsKleinFour G] in
private lemma poly_X_add_one_props :
    (Polynomial.X + 1 : k[X]).Monic ∧ Irreducible (Polynomial.X + 1 : k[X]) ∧
      (Polynomial.X + 1 : k[X]).natDegree = 1 := by
  rw [← Polynomial.C_1]
  exact ⟨Polynomial.monic_X_add_C 1,
    Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C 1),
    Polynomial.natDegree_X_add_C 1⟩

omit [CharP k 2] [Group G] [IsKleinFour G] in
private lemma isUnit_adjoinRoot_mk_of_not_dvd {f g : k[X]} (hf : Irreducible f)
    (hdvd : ¬ f ∣ g) (n : ℕ) : IsUnit (AdjoinRoot.mk (f ^ n) g) := by
  obtain ⟨a, b, hab⟩ := (hf.coprime_iff_not_dvd.mpr hdvd).pow_left (m := n)
  have hinv : AdjoinRoot.mk (f ^ n) b * AdjoinRoot.mk (f ^ n) g = 1 := by
    simpa [map_add, map_mul, AdjoinRoot.mk_self] using congrArg (AdjoinRoot.mk (f ^ n)) hab
  exact ⟨⟨AdjoinRoot.mk (f ^ n) g, AdjoinRoot.mk (f ^ n) b,
    (mul_comm (AdjoinRoot.mk (f ^ n) g) _).trans hinv, hinv⟩, rfl⟩

omit [CharP k 2] [Group G] [IsKleinFour G] in
private lemma adjoinRoot_degOne_pow_ann {p : k[X]} (hp : p.Monic) (hdeg : p.natDegree = 1)
    {n : ℕ} (hn : 1 ≤ n) (u : AdjoinRoot (p ^ n)) (hu : AdjoinRoot.mk (p ^ n) p * u = 0) :
    ∃ c : k, u = c • AdjoinRoot.mk (p ^ n) (p ^ (n - 1)) := by
  induction u using AdjoinRoot.induction_on with | ih q =>
  rw [← map_mul, AdjoinRoot.mk_eq_zero,
    show p ^ n = p * p ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel hn]] at hu
  obtain ⟨h, rfl⟩ := (mul_dvd_mul_iff_left hp.ne_zero).mp hu
  have h1 : p ≠ 1 := fun h1 ↦ by simp [h1] at hdeg
  have hlt : (h %ₘ p).natDegree < 1 := by
    simpa [hdeg] using Polynomial.natDegree_modByMonic_lt h hp h1
  let c : k := (h %ₘ p).coeff 0
  have hc : h %ₘ p = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  refine ⟨c, ?_⟩
  rw [show p ^ (n - 1) * h = p ^ (n - 1) * (h %ₘ p + p * (h /ₘ p)) by
      rw [Polynomial.modByMonic_add_div h p], hc, mul_add,
    show p ^ (n - 1) * (p * (h /ₘ p)) = p ^ n * (h /ₘ p) by
      rw [← mul_assoc, mul_comm (p ^ (n - 1)) p, ← pow_succ', Nat.sub_add_cancel hn]]
  simp [map_add, map_mul, AdjoinRoot.mk_self, mul_comm, AdjoinRoot.mk_C, Algebra.smul_def]

omit [Group G] [IsKleinFour G] in
private lemma poly_X_add_one_eq_sum_gamma {n : ℕ} (hn : 1 ≤ n) :
    let γ : Fin n → k := fun i ↦ ∑ j : Fin (i.val + 1), ((Polynomial.X + 1 : k[X]) ^ n).coeff j.val
    (∑ i : Fin n, Polynomial.C (γ i) * Polynomial.X ^ i.val) =
      (Polynomial.X + 1 : k[X]) ^ (n - 1) := by
  intro γ; let f : k[X] := Polynomial.X + 1
  have hmul : f * f ^ (n - 1) = f ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have hcoeff : ∀ j : ℕ, (f ^ (n - 1)).coeff j = ∑ l : Fin (j + 1), (f ^ n).coeff l.val := by
    intro j; induction j with
    | zero =>
      have hc := congrArg (fun p : k[X] ↦ p.coeff 0) hmul
      dsimp [f] at hc; simp [add_mul] at hc; simpa using hc
    | succ j ih =>
      have hc := congrArg (fun p : k[X] ↦ p.coeff (j + 1)) hmul; dsimp [f] at hc
      simp only [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul] at hc
      have hsum : (∑ l : Fin (j + 2), (f ^ n).coeff l.val) =
          (∑ l : Fin (j + 1), (f ^ n).coeff l.val) + (f ^ n).coeff (j + 1) := by
        rw [Fin.sum_univ_castSucc (n := j + 1) (fun l : Fin (j + 2) ↦ (f ^ n).coeff l.val)]; rfl
      rw [hsum, ← ih] at *
      have hc' : (f ^ (n - 1)).coeff (j + 1) + (f ^ (n - 1)).coeff j = (f ^ n).coeff (j + 1) := by
        dsimp [f]; simpa [add_comm] using hc
      calc (f ^ (n - 1)).coeff (j + 1)
          = ((f ^ (n - 1)).coeff (j + 1) + (f ^ (n - 1)).coeff j) + (f ^ (n - 1)).coeff j := by
              rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = (f ^ (n - 1)).coeff j + (f ^ n).coeff (j + 1) := by rw [hc', add_comm]
  have hdeg : (f ^ (n - 1)).natDegree < n := by
    rw [(poly_X_add_one_props k).1.natDegree_pow, (poly_X_add_one_props k).2.2]; omega
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (f ^ (n - 1)) hdeg,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i.val]

omit [CharP k 2] [Group G] [IsKleinFour G] in
private lemma prod_zero_fst_mem_span {X J ι : Type*} [AddCommGroup X] [Module k X]
    [Finite ι] [DecidableEq ι] (e : X ≃ₗ[k] (J → k) × (ι → k)) (v : ι → X)
    (hv : ∀ j, e (v j) = (0, Pi.single j 1)) (x : X) (hx : (e x).1 = 0) :
    x ∈ Submodule.span k (Set.range v) := by
  let _ := Fintype.ofFinite ι
  have hx' : x = ∑ j, (e x).2 j • v j := e.injective <| by
    rw [map_sum]; simp_rw [map_smul, hv]; ext r
    · simp [Prod.fst_sum, hx]
    · simp [Prod.snd_sum, Pi.single_apply]
  rw [hx']
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma ePolyMod_snd_mem_span {f : k[X]} (hf : f.Monic) (n : ℕ) (q : AdjoinRoot (f ^ n)) :
    (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.symm (0, q) ∈
      Submodule.span k (Set.range (ePolyV k hσ hτ hστ (f := f) (n := n))) := by
  let e := (ePolyModRep k hσ hτ hστ f n).asModuleEquiv
  let PB := AdjoinRoot.powerBasis' (hf.pow n)
  have hmk : e.symm (0, q) = ∑ i : Fin (f ^ n).natDegree,
      PB.basis.repr q i • ePolyV k hσ hτ hστ i := e.injective <| by
    rw [e.apply_symm_apply, map_sum]; simp_rw [map_smul]; apply Prod.ext
    · rw [Prod.fst_sum]; refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
      rw [Prod.smul_fst, show e (ePolyV k hσ hτ hστ i) = (0, AdjoinRoot.root (f ^ n) ^ i.val)
        from e.apply_symm_apply _, smul_zero]
    · rw [Prod.snd_sum]; conv_lhs => rw [← PB.basis.sum_repr q]
      simp only [Prod.smul_snd]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show e (ePolyV k hσ hτ hστ i) = (0, AdjoinRoot.root (f ^ n) ^ i.val)
        from e.apply_symm_apply _, PB.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  rw [hmk]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma ePolyMod_fst_zero_mem {f : k[X]} (hf : f.Monic) (n : ℕ)
    {S : Submodule k (EPolyMod k hσ hτ hστ f n)}
    (hV : Set.range (ePolyV k hσ hτ hστ (f := f) (n := n)) ⊆ (S : Set _))
    (x : EPolyMod k hσ hτ hστ f n)
    (h1 : ((ePolyModRep k hσ hτ hστ f n).asModuleEquiv x).1 = 0) : x ∈ S := by
  let e := (ePolyModRep k hσ hτ hστ f n).asModuleEquiv
  rw [← e.symm_apply_apply x, show e x = (0, (e x).2) from Prod.ext h1 rfl]
  exact Submodule.span_le.mpr hV (ePolyMod_snd_mem_span k hσ hτ hστ hf n _)

private lemma ePolyBasis_coord_u_v {f : k[X]} (hf : f.Monic) (n : ℕ)
    (s : Fin (f ^ n).natDegree ⊕ Fin (f ^ n).natDegree) (i : Fin (f ^ n).natDegree) :
    ((ePolyBasis k hσ hτ hστ hf n).coord s (ePolyU k hσ hτ hστ i) =
      if s = Sum.inl i then 1 else 0) ∧
    ((ePolyBasis k hσ hτ hστ hf n).coord s (ePolyV k hσ hτ hστ i) =
      if s = Sum.inr i then 1 else 0) :=
  ⟨by rw [← ePolyBasis_inl (hf := hf), Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]; simp [eq_comm],
   by rw [← ePolyBasis_inr (hf := hf), Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]; simp [eq_comm]⟩

/-- **Proposition 4.2 (`prop:mker`)**: for `M_{2n+1}`,
`ker(a) + ker(a+b) + ker(b) = span_k {v_0, ..., v_n}`. -/
theorem prop_mker (n : ℕ) :
    kleinThreeKerSpace k σ τ (MMod k hσ hτ hστ n) =
      Submodule.span k (Set.range (mV k hσ hτ hστ (n := n))) := by
  let e := (mModRep k hσ hτ hστ n).asModuleEquiv
  have ha : ∀ x, e (aGen k σ • x) = mAOp k n (e x) :=
    asModuleEquiv_smul e _ (mAOp k n) (fun p ↦ mkKleinRep_aGen_smul _ _ _ _ _ _ _ _ _ p)
  have hb : ∀ x, e (bGen k τ • x) = mBOp k n (e x) :=
    asModuleEquiv_smul e _ (mBOp k n) (fun p ↦ mkKleinRep_bGen_smul _ _ _ _ _ _ _ _ _ p)
  have hmem := prod_zero_fst_mem_span k e (mV k hσ hτ hστ (n := n)) fun _ ↦ e.apply_symm_apply _
  refine le_antisymm (sup_le (sup_le ?_ ?_) ?_) (Submodule.span_le.mpr ?_)
  · intro x hx; apply hmem; ext i
    have h0 := congrArg e (LinearMap.mem_ker.mp hx)
    rw [aActionMap_apply, ha, map_zero] at h0
    have h0' : Fin.snoc (α := fun _ ↦ k) (e x).1 0 = 0 := congrArg Prod.snd h0
    simpa using congrFun h0' i.castSucc
  · intro x hx; apply hmem
    have hx' := LinearMap.mem_ker.mp hx
    rw [abSumActionMap_apply, add_smul, ← e.map_eq_zero_iff, map_add, ha, hb] at hx'
    have h0 : Fin.snoc (α := fun _ ↦ k) (e x).1 0 + Fin.cons (α := fun _ ↦ k) 0 (e x).1 = 0 :=
      congrArg Prod.snd hx'
    have hind : ∀ (m : ℕ) (hm : m < n), (e x).1 ⟨m, hm⟩ = 0 := fun m ↦ by
      induction m with
      | zero =>
        intro hm; have hc := congrFun h0 (⟨0, hm⟩ : Fin n).castSucc
        rwa [Pi.add_apply, Fin.snoc_castSucc, show (⟨0, hm⟩ : Fin n).castSucc = (0 : Fin (n + 1))
          from rfl, Fin.cons_zero, add_zero, Pi.zero_apply] at hc
      | succ m ih =>
        intro hm; have hc := congrFun h0 ⟨m + 1, by omega⟩
        rwa [Pi.add_apply, show (⟨m + 1, by omega⟩ : Fin (n + 1)) = (⟨m + 1, hm⟩ : Fin n).castSucc
          from rfl, Fin.snoc_castSucc, show (⟨m + 1, hm⟩ : Fin n).castSucc =
          (⟨m, by omega⟩ : Fin n).succ from rfl, Fin.cons_succ, ih (by omega), add_zero] at hc
    ext i; exact hind i.val i.isLt
  · intro x hx; apply hmem; ext i
    have h0 := congrArg e (LinearMap.mem_ker.mp hx)
    rw [bActionMap_apply, hb, map_zero] at h0
    have h0' : Fin.cons (α := fun _ ↦ k) 0 (e x).1 = 0 := congrArg Prod.snd h0
    simpa using congrFun h0' i.succ
  · rintro _ ⟨j, rfl⟩; exact Submodule.mem_sup_left (Submodule.mem_sup_left (by simp))

theorem kleinThreeKerSpace_mMod_ne_top {n : ℕ} (hn : 1 ≤ n) :
    kleinThreeKerSpace k σ τ (MMod k hσ hτ hστ n) ≠ ⊤ := by
  rw [prop_mker]; let B := mBasis k hσ hτ hστ n
  refine span_ne_top_of_linearMap (B.coord (Sum.inl ⟨0, hn⟩)) ?_ (x := mU k hσ hτ hστ ⟨0, hn⟩) ?_
  · rintro _ ⟨j, rfl⟩; rw [B.coord_apply, ← mBasis_inr, B.repr_self]; simp
  · rw [B.coord_apply, ← mBasis_inl, B.repr_self]; simp

/-- **Proposition 4.3 (`prop:wker`)**: for `W_{2n+1}`,
`ker(a) + ker(a+b) + ker(b) = span_k ({v_1, ..., v_n} ∪ {u_0, ∑ u_i, u_n})`. -/
theorem prop_wker (n : ℕ) :
    kleinThreeKerSpace k σ τ (WMod k hσ hτ hστ n) =
      Submodule.span k (Set.range (wV k hσ hτ hστ (n := n)) ∪
        {wU k hσ hτ hστ 0, ∑ i : Fin (n + 1), wU k hσ hτ hστ i,
         wU k hσ hτ hστ (Fin.last n)}) := by
  let e := (wModRep k hσ hτ hστ n).asModuleEquiv
  let S := Submodule.span k (Set.range (wV k hσ hτ hστ (n := n)) ∪
    {wU k hσ hτ hστ 0, ∑ i : Fin (n + 1), wU k hσ hτ hστ i, wU k hσ hτ hστ (Fin.last n)})
  have ha : ∀ x, e (aGen k σ • x) = wAOp k n (e x) :=
    asModuleEquiv_smul e _ (wAOp k n) (fun p ↦ mkKleinRep_aGen_smul _ _ _ _ _ _ _ _ _ p)
  have hb : ∀ x, e (bGen k τ • x) = wBOp k n (e x) :=
    asModuleEquiv_smul e _ (wBOp k n) (fun p ↦ mkKleinRep_bGen_smul _ _ _ _ _ _ _ _ _ p)
  have hv : ∀ x, (e x).1 = 0 → x ∈ S := fun x hx ↦ Submodule.span_mono Set.subset_union_left
    (prod_zero_fst_mem_span k e (wV k hσ hτ hστ (n := n)) (fun _ ↦ e.apply_symm_apply _) x hx)
  have hsplit : ∀ (x z : WMod k hσ hτ hστ n) (c : k), (e x).1 = c • (e z).1 → z ∈ S → x ∈ S :=
    fun x z c hxz hz ↦ by
      rw [← sub_add_cancel x (c • z)]; exact S.add_mem (hv _ (by simp [hxz])) (S.smul_mem c hz)
  refine le_antisymm (sup_le (sup_le ?_ ?_) ?_) (Submodule.span_le.mpr ?_)
  · intro x hx
    have hsucc : ∀ j : Fin n, (e x).1 j.succ = 0 := fun j ↦ by
      have h0 : (fun j : Fin n ↦ (e x).1 j.succ) = 0 := by
        simpa [ha, wAOp_apply] using congrArg e (LinearMap.mem_ker.mp hx)
      exact congrFun h0 j
    refine hsplit x (wU k hσ hτ hστ 0) ((e x).1 0) ?_ (Submodule.subset_span (Or.inr (by simp)))
    rw [show e (wU k hσ hτ hστ 0) = (Pi.single 0 1, 0) from e.apply_symm_apply _]
    ext i; exact Fin.cases (by simp) (fun j ↦ by simp [hsucc j]) i
  · intro x hx
    have hstep : ∀ j : Fin n, (e x).1 j.succ = (e x).1 j.castSucc := fun j ↦ by
      have h0 : (e ((aGen k σ + bGen k τ) • x)).2 j = 0 := by
        have := LinearMap.mem_ker.mp hx; rw [abSumActionMap_apply] at this; simp [this]
      rw [add_smul, map_add, ha, hb, wAOp_apply, wBOp_apply] at h0
      exact charTwo_eq_of_add_eq_zero k h0
    have hconst : ∀ (m : ℕ) (hm : m < n + 1), (e x).1 ⟨m, hm⟩ = (e x).1 0 := fun m ↦ by
      induction m with | zero => intro _; rfl | succ m ih =>
        intro hm; exact (hstep ⟨m, by omega⟩).trans (ih (by omega))
    refine hsplit x (∑ i : Fin (n + 1), wU k hσ hτ hστ i) ((e x).1 0) ?_
      (Submodule.subset_span (Or.inr (by simp)))
    have hsum1 : (e (∑ i : Fin (n + 1), wU k hσ hτ hστ i)).1 = 1 := by
      rw [map_sum, Prod.fst_sum]; ext i
      simp [show ∀ j, e (wU k hσ hτ hστ j) = (Pi.single j 1, 0) from fun _ ↦ e.apply_symm_apply _]
    ext i; rw [Pi.smul_apply, hsum1, Pi.one_apply, smul_eq_mul, mul_one, hconst i.val i.isLt]
  · intro x hx
    have hcast : ∀ j : Fin n, (e x).1 j.castSucc = 0 := fun j ↦ by
      have h0 : (fun j : Fin n ↦ (e x).1 j.castSucc) = 0 := by
        simpa [hb, wBOp_apply] using congrArg e (LinearMap.mem_ker.mp hx)
      exact congrFun h0 j
    refine hsplit x (wU k hσ hτ hστ (Fin.last n)) ((e x).1 (Fin.last n)) ?_
      (Submodule.subset_span (Or.inr (by simp)))
    rw [show e (wU k hσ hτ hστ (Fin.last n)) = (Pi.single (Fin.last n) 1, 0) from
      e.apply_symm_apply _]
    ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp [hcast j, Fin.castSucc_ne_last]) i
  · rintro _ (⟨j, rfl⟩ | rfl | rfl | rfl)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (by simp))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (by simp))
    · refine Submodule.mem_sup_left (Submodule.mem_sup_right (LinearMap.mem_ker.mpr ?_))
      rw [abSumActionMap_apply, add_smul, Finset.smul_sum, Finset.smul_sum, Fin.sum_univ_succ,
        Fin.sum_univ_castSucc]; simp [charTwo_add_self_smul k]
    · exact Submodule.mem_sup_right (by simp)

theorem kleinThreeKerSpace_wMod_ne_top {n : ℕ} (hn : 3 ≤ n) :
    kleinThreeKerSpace k σ τ (WMod k hσ hτ hστ n) ≠ ⊤ := by
  rw [prop_wker]; let B := wBasis k hσ hτ hστ n
  let φ : WMod k hσ hτ hστ n →ₗ[k] k :=
    B.coord (Sum.inl ⟨1, by omega⟩) - B.coord (Sum.inl ⟨2, by omega⟩)
  have hU : ∀ r i : Fin (n + 1), B.coord (Sum.inl r) (wU k hσ hτ hστ i) =
      if r = i then 1 else 0 := fun r i ↦ by
    rw [← wBasis_inl, B.coord_apply, B.repr_self, Finsupp.single_apply]; simp [eq_comm]
  have hV : ∀ r (j : Fin n), B.coord (Sum.inl r) (wV k hσ hτ hστ j) = 0 := fun r j ↦ by
    rw [← wBasis_inr, B.coord_apply, B.repr_self, Finsupp.single_apply]; simp
  have h1 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := Fin.ext_iff.ne.mpr (by simp; omega)
  have h2 : (⟨2, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := Fin.ext_iff.ne.mpr (by simp; omega)
  refine span_ne_top_of_linearMap φ ?_ (x := wU k hσ hτ hστ ⟨1, by omega⟩) ?_
  · rintro _ (⟨j, rfl⟩ | rfl | rfl | rfl)
    · simp [φ, hV]
    · simp [φ, hU, Fin.ext_iff]
    · simp [φ, LinearMap.sub_apply, map_sum, hU]
    · simp [φ, hU, h1, h2]
  · simp [φ, hU, Fin.ext_iff]

/-- **Proposition 4.4 (`prop:etker`)**: for `E_{t,n}` (`n ≥ 1`),
`ker(a) + ker(a+b) + ker(b) = span_k ({v_0, ..., v_{n-1}} ∪ {u_{n-1}})`. -/
theorem prop_etker {n : ℕ} (hn : 1 ≤ n) :
    kleinThreeKerSpace k σ τ (EPolyMod k hσ hτ hστ Polynomial.X n) =
      Submodule.span k (Set.range (ePolyV k hσ hτ hστ (f := Polynomial.X) (n := n)) ∪
        {ePolyU k hσ hτ hστ ⟨n - 1, by rw [Polynomial.natDegree_X_pow]; omega⟩}) := by
  let e := (ePolyModRep k hσ hτ hστ Polynomial.X n).asModuleEquiv
  let lastIdx : Fin ((Polynomial.X : k[X]) ^ n).natDegree :=
    ⟨n - 1, by rw [Polynomial.natDegree_X_pow]; omega⟩
  let S := Submodule.span k
    (Set.range (ePolyV k hσ hτ hστ (f := Polynomial.X) (n := n)) ∪ {ePolyU k hσ hτ hστ lastIdx})
  have hmem := ePolyMod_fst_zero_mem k hσ hτ hστ Polynomial.monic_X n (S := S)
    (fun _ hx ↦ Submodule.subset_span (Or.inl hx))
  have hdvd : ¬ (Polynomial.X : k[X]) ∣ Polynomial.X + 1 := fun ⟨q, hq⟩ ↦ by
    have := congrArg (Polynomial.eval 0) hq; simp at this
  have hu1 : IsUnit (AdjoinRoot.root ((Polynomial.X : k[X]) ^ n) + 1) := by
    rw [← AdjoinRoot.mk_X, ← map_one (AdjoinRoot.mk _), ← map_add]
    exact isUnit_adjoinRoot_mk_of_not_dvd k Polynomial.irreducible_X hdvd n
  refine le_antisymm (sup_le (sup_le ?_ ?_) ?_) (Submodule.span_le.mpr ?_)
  · intro x hx; exact hmem x ((ePolyMod_ker_iff Polynomial.X n x).1.mp (LinearMap.mem_ker.mp hx))
  · intro x hx; exact hmem x (hu1.mul_right_eq_zero.mp
      ((ePolyMod_ker_iff Polynomial.X n x).2.2.mp (LinearMap.mem_ker.mp hx)))
  · intro x hx
    have hbx := (ePolyMod_ker_iff Polynomial.X n x).2.1.mp (LinearMap.mem_ker.mp hx)
    rw [← AdjoinRoot.mk_X] at hbx
    obtain ⟨c, hc⟩ := adjoinRoot_degOne_pow_ann k Polynomial.monic_X Polynomial.natDegree_X hn _ hbx
    have huL : (e (ePolyU k hσ hτ hστ lastIdx)).1 =
        AdjoinRoot.mk ((Polynomial.X : k[X]) ^ n) (Polynomial.X ^ (n - 1)) := by
      rw [show e (ePolyU k hσ hτ hστ lastIdx) = (AdjoinRoot.root _ ^ lastIdx.val, 0) from
        e.apply_symm_apply _]; simp [lastIdx, map_pow, AdjoinRoot.mk_X]
    have hdiff : (e (x - c • ePolyU k hσ hτ hστ lastIdx)).1 = 0 := by
      rw [map_sub, map_smul, Prod.fst_sub, Prod.smul_fst, hc, huL, sub_self]
    rw [← sub_add_cancel x (c • ePolyU k hσ hτ hστ lastIdx)]
    exact S.add_mem (hmem _ hdiff) (S.smul_mem c (Submodule.subset_span (Or.inr rfl)))
  · rintro _ (⟨i, rfl⟩ | rfl)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (by simp))
    · refine Submodule.mem_sup_right (LinearMap.mem_ker.mpr ?_)
      have hm : 0 < ((Polynomial.X : k[X]) ^ n).natDegree := by
        rw [Polynomial.natDegree_X_pow]; exact hn
      have hidx : (⟨n - 1, by rw [Polynomial.natDegree_X_pow]; omega⟩ :
          Fin ((Polynomial.X : k[X]) ^ n).natDegree) =
          ⟨((Polynomial.X : k[X]) ^ n).natDegree - 1, Nat.sub_lt hm zero_lt_one⟩ :=
        Fin.ext (by simp)
      rw [bActionMap_apply, hidx, ePolyMod_bGen_u_last k hσ hτ hστ Polynomial.monic_X hm]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hj : j.val < n := calc
          j.val < ((Polynomial.X : k[X]) ^ n).natDegree := j.isLt
          _ = n := Polynomial.natDegree_X_pow n
        simp [Polynomial.coeff_X_pow, hj.ne]

theorem kleinThreeKerSpace_et_ne_top {n : ℕ} (hn : 2 ≤ n) :
    kleinThreeKerSpace k σ τ (EPolyMod k hσ hτ hστ Polynomial.X n) ≠ ⊤ := by
  rw [prop_etker k hσ hτ hστ (by omega)]
  have h0 : 0 < ((Polynomial.X : k[X]) ^ n).natDegree := by rw [Polynomial.natDegree_X_pow]; omega
  let B := ePolyBasis k hσ hτ hστ Polynomial.monic_X n
  have hUV := ePolyBasis_coord_u_v k hσ hτ hστ Polynomial.monic_X n (Sum.inl ⟨0, h0⟩)
  have hne : (⟨0, h0⟩ : Fin ((Polynomial.X : k[X]) ^ n).natDegree) ≠
      ⟨n - 1, by rw [Polynomial.natDegree_X_pow]; omega⟩ := Fin.ext_iff.ne.mpr (by simp; omega)
  refine span_ne_top_of_linearMap (B.coord (Sum.inl ⟨0, h0⟩)) ?_
    (x := ePolyU k hσ hτ hστ ⟨0, h0⟩) ?_
  · rintro _ (⟨j, rfl⟩ | rfl)
    · exact (hUV j).2
    · simp [B, (hUV _).1, hne]
  · simp [B, (hUV _).1]

/-- **Proposition 4.5 (`prop:eiker`)**: for `E_{∞,n}` (`n ≥ 1`),
`ker(a) + ker(a+b) + ker(b) = span_k ({v_0, ..., v_{n-1}} ∪ {u_0})`. -/
theorem prop_eiker {n : ℕ} (hn : 1 ≤ n) :
    kleinThreeKerSpace k σ τ (EInfMod k hσ hτ hστ n) =
      Submodule.span k (Set.range (eInfV k hσ hτ hστ (n := n)) ∪ {eInfU k hσ hτ hστ ⟨0, hn⟩}) := by
  let e := (eInfModRep k hσ hτ hστ n).asModuleEquiv
  let S := Submodule.span k (Set.range (eInfV k hσ hτ hστ (n := n)) ∪ {eInfU k hσ hτ hστ ⟨0, hn⟩})
  have ha : ∀ x, e (aGen k σ • x) = eInfAOp k n (e x) :=
    asModuleEquiv_smul e _ (eInfAOp k n) (fun p ↦ mkKleinRep_aGen_smul _ _ _ _ _ _ _ _ _ p)
  have hb : ∀ x, e (bGen k τ • x) = eInfBOp k n (e x) :=
    asModuleEquiv_smul e _ (eInfBOp k n) (fun p ↦ mkKleinRep_bGen_smul _ _ _ _ _ _ _ _ _ p)
  have hv : ∀ x, (e x).1 = 0 → x ∈ S := fun x hx ↦ Submodule.span_mono Set.subset_union_left
    (prod_zero_fst_mem_span k e (eInfV k hσ hτ hστ (n := n)) (fun _ ↦ e.apply_symm_apply _) x hx)
  refine le_antisymm (sup_le (sup_le ?_ ?_) ?_) (Submodule.span_le.mpr ?_)
  · intro x hx
    have hpos : ∀ (j : ℕ) (hj : j + 1 < n), (e x).1 ⟨j + 1, hj⟩ = 0 := fun j hj ↦ by
      have h0 : (fun j : Fin n ↦ if h : j.val + 1 < n then (e x).1 ⟨j.val + 1, h⟩ else 0) = 0 := by
        simpa [ha, eInfAOp_apply] using congrArg e (LinearMap.mem_ker.mp hx)
      simpa [hj] using congrFun h0 ⟨j, by omega⟩
    let u0 := eInfU k hσ hτ hστ ⟨0, hn⟩; let c := (e x).1 ⟨0, hn⟩
    have hu : e u0 = (Pi.single ⟨0, hn⟩ 1, 0) := e.apply_symm_apply _
    have hdiff : (e (x - c • u0)).1 = 0 := funext fun i ↦ by
      rw [map_sub, map_smul, Prod.fst_sub, Prod.smul_fst, hu]; dsimp only
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · have hi : i = ⟨0, hn⟩ := Fin.ext hi0; simp [hi, c]
      · have hne : i ≠ ⟨0, hn⟩ := Fin.ext_iff.ne.mpr (by simp; omega)
        have hij : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [Pi.single_eq_of_ne hne, mul_zero, sub_zero, hij, hpos]
    rw [← sub_add_cancel x (c • u0)]
    exact S.add_mem (hv _ hdiff) (S.smul_mem c (Submodule.subset_span (Or.inr rfl)))
  · intro x hx; apply hv
    have h0 : (e ((aGen k σ + bGen k τ) • x)).2 = 0 := by
      have := LinearMap.mem_ker.mp hx; rw [abSumActionMap_apply] at this; simp [this]
    rw [add_smul, map_add, ha, hb, eInfAOp_apply, eInfBOp_apply] at h0
    have hdown : ∀ d : ℕ, ∀ hd : d < n, (e x).1 ⟨n - 1 - d, by omega⟩ = 0 := fun d ↦ by
      induction d with
      | zero =>
        intro hd; have hc := congrFun h0 ⟨n - 1, by omega⟩
        simp only [Prod.snd_add, Pi.add_apply, Pi.zero_apply] at hc
        split_ifs at hc with h
        · omega
        · simpa using hc
      | succ d ih =>
        intro hd; have hc := congrFun h0 ⟨n - 1 - (d + 1), by omega⟩
        simp only [Prod.snd_add, Pi.add_apply, Pi.zero_apply] at hc
        split_ifs at hc with hlt
        · rw [show (⟨(n - 1 - (d + 1)) + 1, hlt⟩ : Fin n) = ⟨n - 1 - d, by omega⟩ from
            Fin.ext (by simp; omega), ih (by omega), zero_add] at hc; exact hc
        · omega
    ext i; have := hdown (n - 1 - i.val) (by omega)
    rwa [show (⟨n - 1 - (n - 1 - i.val), _⟩ : Fin n) = i from Fin.ext (by simp; omega)] at this
  · intro x hx; apply hv; ext i
    have h0 : (e x).1 = 0 := by simpa [hb, eInfBOp_apply] using congrArg e (LinearMap.mem_ker.mp hx)
    exact congrFun h0 i
  · rintro _ (⟨i, rfl⟩ | rfl)
    · exact Submodule.mem_sup_right (by simp)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (by simp))

theorem kleinThreeKerSpace_einf_ne_top {n : ℕ} (hn : 2 ≤ n) :
    kleinThreeKerSpace k σ τ (EInfMod k hσ hτ hστ n) ≠ ⊤ := by
  rw [prop_eiker k hσ hτ hστ (by omega)]; let B := eInfBasis k hσ hτ hστ n
  refine span_ne_top_of_linearMap (B.coord (Sum.inl ⟨1, hn⟩)) ?_ (x := eInfU k hσ hτ hστ ⟨1, hn⟩) ?_
  · rintro _ (⟨j, rfl⟩ | rfl)
    · rw [B.coord_apply, ← eInfBasis_inr, B.repr_self]; simp
    · rw [B.coord_apply, ← eInfBasis_inl, B.repr_self]; simp [Fin.ext_iff]
  · rw [B.coord_apply, ← eInfBasis_inl, B.repr_self]; simp

/-- **Proposition 4.6 (`prop:et1ker`)**: for `E_{(t+1),n}` (`n ≥ 1`),
`ker(a) + ker(a+b) + ker(b) = span_k ({v_0, ..., v_{n-1}} ∪ {∑ γ_i u_i})`. -/
theorem prop_et1ker {n : ℕ} (hn : 1 ≤ n) :
    let γ : Fin ((Polynomial.X + 1 : k[X]) ^ n).natDegree → k :=
      fun i ↦ ∑ j : Fin (i.val + 1), ((Polynomial.X + 1 : k[X]) ^ n).coeff j.val
    kleinThreeKerSpace k σ τ (EPolyMod k hσ hτ hστ (Polynomial.X + 1) n) =
      Submodule.span k (Set.range (ePolyV k hσ hτ hστ (f := Polynomial.X + 1) (n := n)) ∪
        {∑ i, γ i • ePolyU k hσ hτ hστ i}) := by
  intro γ; obtain ⟨hf, hirr, hfd⟩ := poly_X_add_one_props k
  have hdeg : ((Polynomial.X + 1 : k[X]) ^ n).natDegree = n := by
    rw [hf.natDegree_pow, hfd, mul_one]
  let e := (ePolyModRep k hσ hτ hστ (Polynomial.X + 1) n).asModuleEquiv
  let uSum := ∑ i, γ i • ePolyU k hσ hτ hστ i
  let S := Submodule.span k
    (Set.range (ePolyV k hσ hτ hστ (f := Polynomial.X + 1) (n := n)) ∪ {uSum})
  have hmem := ePolyMod_fst_zero_mem k hσ hτ hστ hf n (S := S)
    (fun _ hx ↦ Submodule.subset_span (Or.inl hx))
  have hndvd : ¬ (Polynomial.X + 1 : k[X]) ∣ Polynomial.X := fun ⟨q, hq⟩ ↦ by
    have h1 := congrArg (Polynomial.eval (1 : k)) hq; simp [CharTwo.add_self_eq_zero] at h1
  have hux : IsUnit (AdjoinRoot.root ((Polynomial.X + 1 : k[X]) ^ n)) := by
    rw [← AdjoinRoot.mk_X]; exact isUnit_adjoinRoot_mk_of_not_dvd k hirr hndvd n
  have huSum_eq : (e uSum).1 = AdjoinRoot.mk ((Polynomial.X + 1 : k[X]) ^ n)
      ((Polynomial.X + 1 : k[X]) ^ (n - 1)) := by
    have hl : (e uSum).1 = ∑ i : Fin ((Polynomial.X + 1 : k[X]) ^ n).natDegree,
        γ i • AdjoinRoot.root ((Polynomial.X + 1 : k[X]) ^ n) ^ i.val := by
      rw [show uSum = ∑ i, γ i • ePolyU k hσ hτ hστ i from rfl, map_sum, Prod.fst_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Prod.smul_fst, show e (ePolyU k hσ hτ hστ i) =
        (AdjoinRoot.root ((Polynomial.X + 1 : k[X]) ^ n) ^ i.val, 0) from e.apply_symm_apply _]
    rw [hl, ← poly_X_add_one_eq_sum_gamma k hn, map_sum]
    refine Fintype.sum_equiv (finCongr hdeg) _ _ fun i ↦ ?_
    rw [finCongr_apply, Fin.val_cast, Algebra.smul_def, map_mul, map_pow, AdjoinRoot.mk_C,
      AdjoinRoot.mk_X]; rfl
  refine le_antisymm (sup_le (sup_le ?_ ?_) ?_) (Submodule.span_le.mpr ?_)
  · intro x hx; exact hmem x ((ePolyMod_ker_iff _ n x).1.mp (LinearMap.mem_ker.mp hx))
  · intro x hx
    have hab := (ePolyMod_ker_iff (Polynomial.X + 1) n x).2.2.mp (LinearMap.mem_ker.mp hx)
    rw [← AdjoinRoot.mk_X, ← map_one (AdjoinRoot.mk _), ← map_add] at hab
    obtain ⟨c, hc⟩ := adjoinRoot_degOne_pow_ann k hf hfd hn _ hab
    have hdiff : (e (x - c • uSum)).1 = 0 := by
      rw [map_sub, map_smul, Prod.fst_sub, Prod.smul_fst, hc, huSum_eq, sub_self]
    rw [← sub_add_cancel x (c • uSum)]
    exact S.add_mem (hmem _ hdiff) (S.smul_mem c (Submodule.subset_span (Or.inr rfl)))
  · intro x hx; exact hmem x (hux.mul_right_eq_zero.mp
      ((ePolyMod_ker_iff _ n x).2.1.mp (LinearMap.mem_ker.mp hx)))
  · rintro _ (⟨i, rfl⟩ | rfl)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (by simp))
    · refine Submodule.mem_sup_left (Submodule.mem_sup_right (LinearMap.mem_ker.mpr ?_))
      rw [(ePolyMod_ker_iff _ n uSum).2.2, huSum_eq, ← AdjoinRoot.mk_X,
        ← map_one (AdjoinRoot.mk _), ← map_add, ← map_mul, ← pow_succ', Nat.sub_add_cancel hn,
        AdjoinRoot.mk_self]

theorem kleinThreeKerSpace_et1_ne_top {n : ℕ} (hn : 2 ≤ n) :
    kleinThreeKerSpace k σ τ (EPolyMod k hσ hτ hστ (Polynomial.X + 1) n) ≠ ⊤ := by
  rw [prop_et1ker k hσ hτ hστ (by omega)]; obtain ⟨hf, _, hfd⟩ := poly_X_add_one_props k
  have hdeg : ((Polynomial.X + 1 : k[X]) ^ n).natDegree = n := by
    rw [hf.natDegree_pow, hfd, mul_one]
  let B := ePolyBasis k hσ hτ hστ hf n; let m := ((Polynomial.X + 1 : k[X]) ^ n).natDegree
  have hm : 0 < m := by omega
  let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  let φ : EPolyMod k hσ hτ hστ (Polynomial.X + 1) n →ₗ[k] k :=
    B.coord (Sum.inl ⟨0, hm⟩) - B.coord (Sum.inl lastIdx)
  have hUV0 := ePolyBasis_coord_u_v k hσ hτ hστ hf n (Sum.inl ⟨0, hm⟩)
  have hUVL := ePolyBasis_coord_u_v k hσ hτ hστ hf n (Sum.inl lastIdx)
  have hne : (⟨0, hm⟩ : Fin m) ≠ lastIdx := Fin.ext_iff.ne.mpr (by dsimp [lastIdx]; omega)
  refine span_ne_top_of_linearMap φ ?_ (x := ePolyU k hσ hτ hστ ⟨0, hm⟩) ?_
  · rintro _ (⟨j, rfl⟩ | rfl)
    · simp [φ, B, (hUV0 j).2, (hUVL j).2]
    · have hev : ((Polynomial.X + 1 : k[X]) ^ n).eval 1 = 0 := by
        simp [CharTwo.add_self_eq_zero, zero_pow (by omega : n ≠ 0)]
      have htop : ((Polynomial.X + 1 : k[X]) ^ n).coeff m = 1 := (hf.pow n).coeff_natDegree
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, htop] at hev
      have hsum_one : ∑ i : Fin m, ((Polynomial.X + 1 : k[X]) ^ n).coeff i.val = 1 :=
        charTwo_eq_of_add_eq_zero k (by simpa [m, Fin.sum_univ_eq_sum_range] using hev)
      have heq :
          (∑ j : Fin (lastIdx.val + 1), ((Polynomial.X + 1 : k[X]) ^ n).coeff j.val) = 1 := by
        rw [Fin.sum_univ_eq_sum_range, show lastIdx.val + 1 = m by dsimp [lastIdx]; omega,
          ← Fin.sum_univ_eq_sum_range]; exact hsum_one
      have hc0 : ((Polynomial.X + 1 : k[X]) ^ n).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]; simp
      have h0 : B.coord (Sum.inl ⟨0, hm⟩) (∑ i : Fin m,
          (∑ j : Fin (i.val + 1), ((Polynomial.X + 1 : k[X]) ^ n).coeff j.val) •
            ePolyU k hσ hτ hστ i) = 1 := by
        rw [map_sum, Finset.sum_eq_single ⟨0, hm⟩
          (fun i _ hi ↦ by simp [B, (hUV0 i).1, hi.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [B, (hUV0 _).1, hc0]
      have hL : B.coord (Sum.inl lastIdx) (∑ i : Fin m,
          (∑ j : Fin (i.val + 1), ((Polynomial.X + 1 : k[X]) ^ n).coeff j.val) •
            ePolyU k hσ hτ hστ i) = 1 := by
        rw [map_sum, Finset.sum_eq_single lastIdx
          (fun i _ hi ↦ by simp [B, (hUVL i).1, hi.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [B, (hUVL _).1, heq]
      rw [LinearMap.sub_apply, h0, hL, sub_self]
  · simp [φ, B, (hUV0 _).1, (hUVL _).1, hne.symm]

/-- **Proposition 4.7 (`prop:efker`)**: for `E_{f,n}` (`f` monic irreducible, `f ∉ {t, t+1}`),
`ker(a) + ker(a+b) + ker(b) = span_k {v_0, ..., v_{m-1}}`. -/
theorem prop_efker {f : k[X]} (hf : f.Monic) (hf_irr : Irreducible f)
    (hfx : f ≠ Polynomial.X) (hfx1 : f ≠ Polynomial.X + 1) (n : ℕ) :
    kleinThreeKerSpace k σ τ (EPolyMod k hσ hτ hστ f n) =
      Submodule.span k (Set.range (ePolyV k hσ hτ hστ (f := f) (n := n))) := by
  obtain ⟨hm1, hi1, _⟩ := poly_X_add_one_props k
  have hmem := ePolyMod_fst_zero_mem k hσ hτ hστ hf n Submodule.subset_span
  have hnx : ¬ f ∣ Polynomial.X := fun hd ↦ hfx (Polynomial.eq_of_monic_of_associated
    hf Polynomial.monic_X (hf_irr.associated_of_dvd Polynomial.irreducible_X hd))
  have hnx1 : ¬ f ∣ Polynomial.X + 1 := fun hd ↦ hfx1 (Polynomial.eq_of_monic_of_associated
    hf hm1 (hf_irr.associated_of_dvd hi1 hd))
  have hu0 : IsUnit (AdjoinRoot.root (f ^ n)) := by
    rw [← AdjoinRoot.mk_X]; exact isUnit_adjoinRoot_mk_of_not_dvd k hf_irr hnx n
  have hu1 : IsUnit (AdjoinRoot.root (f ^ n) + 1) := by
    rw [← AdjoinRoot.mk_X, ← map_one (AdjoinRoot.mk _), ← map_add]
    exact isUnit_adjoinRoot_mk_of_not_dvd k hf_irr hnx1 n
  refine le_antisymm (sup_le (sup_le ?_ ?_) ?_) (Submodule.span_le.mpr ?_)
  · intro x hx; exact hmem x ((ePolyMod_ker_iff f n x).1.mp (LinearMap.mem_ker.mp hx))
  · intro x hx; exact hmem x (hu1.mul_right_eq_zero.mp
      ((ePolyMod_ker_iff f n x).2.2.mp (LinearMap.mem_ker.mp hx)))
  · intro x hx; exact hmem x (hu0.mul_right_eq_zero.mp
      ((ePolyMod_ker_iff f n x).2.1.mp (LinearMap.mem_ker.mp hx)))
  · rintro _ ⟨i, rfl⟩; exact Submodule.mem_sup_left (Submodule.mem_sup_left (by simp))

theorem kleinThreeKerSpace_ef_ne_top {f : k[X]} (hf : f.Monic) (hf_irr : Irreducible f)
    (hfx : f ≠ Polynomial.X) (hfx1 : f ≠ Polynomial.X + 1) {n : ℕ} (hn : 1 ≤ n) :
    kleinThreeKerSpace k σ τ (EPolyMod k hσ hτ hστ f n) ≠ ⊤ := by
  rw [prop_efker k hσ hτ hστ hf hf_irr hfx hfx1 n]
  have hm : 0 < (f ^ n).natDegree := by
    rw [hf.natDegree_pow]; exact Nat.mul_pos hn hf_irr.natDegree_pos
  let B := ePolyBasis k hσ hτ hστ hf n
  have hUV := ePolyBasis_coord_u_v k hσ hτ hστ hf n (Sum.inl ⟨0, hm⟩)
  refine span_ne_top_of_linearMap (B.coord (Sum.inl ⟨0, hm⟩)) ?_
    (x := ePolyU k hσ hτ hστ ⟨0, hm⟩) ?_
  · rintro _ ⟨j, rfl⟩; exact (hUV j).2
  · simp [B, (hUV _).1]

end PropositionsKer

section TheoremPfSub

/-- Predicate characterizing `{k, E_t, E_{t+1}, E_∞, M_3, M_5}` (indecomposable submodules of
projective-free permutation `k[V₄]`-modules, Theorem 4.8). -/
def IsPfSubIndec (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    (M : Type*) [AddCommGroup M] [Module k[G] M] : Prop :=
  Nonempty (M ≃ₗ[k[G]] TrivialMod k G) ∨ Nonempty (M ≃ₗ[k[G]] EMod k hσ hτ hστ Polynomial.X) ∨
  Nonempty (M ≃ₗ[k[G]] EMod k hσ hτ hστ (Polynomial.X + 1)) ∨
  Nonempty (M ≃ₗ[k[G]] EInfMod k hσ hτ hστ 1) ∨
  Nonempty (M ≃ₗ[k[G]] MMod k hσ hτ hστ 1) ∨ Nonempty (M ≃ₗ[k[G]] MMod k hσ hτ hστ 2)

lemma IsPfSubIndec.of_linearEquiv {k G M N : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ}
    [AddCommGroup M] [Module k[G] M] [AddCommGroup N] [Module k[G] N]
    (hM : IsPfSubIndec k hσ hτ hστ M) (e : M ≃ₗ[k[G]] N) : IsPfSubIndec k hσ hτ hστ N := by
  rcases hM with h | h | h | h | h | h <;> obtain ⟨e'⟩ := h
  exacts [Or.inl ⟨e.symm.trans e'⟩, Or.inr (Or.inl ⟨e.symm.trans e'⟩),
    Or.inr (Or.inr (Or.inl ⟨e.symm.trans e'⟩)),
    Or.inr (Or.inr (Or.inr (Or.inl ⟨e.symm.trans e'⟩))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.symm.trans e'⟩)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.symm.trans e'⟩))))]

theorem IsPfSubIndec.isIndecomposableModule {k G M : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ}
    [AddCommGroup M] [Module k[G] M] (hM : IsPfSubIndec k hσ hτ hστ M) :
    TauCeti.IsIndecomposableModule k[G] M := by
  rcases hM with h | h | h | h | h | h <;> obtain ⟨e⟩ := h
  exacts [(trivialMod_indecomposable k G).of_linearEquiv e.symm,
    (ePolyMod_indecomposable k hσ hτ hστ Polynomial.irreducible_X le_rfl).of_linearEquiv e.symm,
    (ePolyMod_indecomposable k hσ hτ hστ (poly_X_add_one_props k).2.1 le_rfl).of_linearEquiv e.symm,
    (eInfMod_indecomposable k hσ hτ hστ le_rfl).of_linearEquiv e.symm,
    (mMod_indecomposable k hσ hτ hστ le_rfl).of_linearEquiv e.symm,
    (mMod_indecomposable k hσ hτ hστ (by omega)).of_linearEquiv e.symm]

private theorem dual_equiv_of_dualMod_equiv {k G M N : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] [FiniteDimensional k M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (e₁ : DualMod k G M ≃ₗ[k[G]] N) (e₂ : DualMod k G N ≃ₗ[k[G]] N) : Nonempty (M ≃ₗ[k[G]] N) :=
  ⟨(dualDualEquiv k G M).trans ((dualMapEquiv e₁.symm).trans e₂)⟩

/-- **Theorem 4.8 (`thm:pfsub`, indecomposable case)**: every indecomposable submodule of a
projective-free permutation `k[V₄]`-module is isomorphic to `k`, `E_t`, `E_{t+1}`, `E_∞`, `M_3`,
or `M_5`. -/
theorem thm_pfsub_indec {k G P : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    (hPerm : IsPermModule k G P) (hPF : IsProjFree k G P)
    (M : Submodule k[G] P) (hIndec : TauCeti.IsIndecomposableModule k[G] M) :
    IsPfSubIndec k hσ hτ hστ M := by
  let _ : FiniteDimensional k P := hPerm.finiteDimensional
  let _ : FiniteDimensional k M :=
    Module.Finite.of_injective (M.subtype.restrictScalars k) Subtype.val_injective
  let _ : FiniteDimensional k (DualMod k G M) := (dualModEquiv k G M).symm.finiteDimensional
  obtain ⟨eP⟩ := isPermModule_dualEquivSelf hPerm
  have hPermD : IsPermModule k G (DualMod k G P) := hPerm.of_linearEquiv eP.symm
  have hPFD : IsProjFree k G (DualMod k G P) := hPF.of_linearEquiv eP.symm
  have hTop : kleinThreeKerSpace k σ τ (DualMod k G M) = ⊤ :=
    kleinThreeKerSpace_eq_top_of_surj_projFree hPermD hPFD
      (dualMap_surjective_of_injective (φ := M.subtype) Subtype.val_injective)
  let eId : @LinearEquiv k[G] k[G] _ _ (RingHom.id k[G]) (RingHom.id k[G]) _ _
      (DualMod k G M) (DualMod k G M)
      (Representation.ofModule' (k := k) (G := G) M).dual.instAddCommMonoidAsModule
      AddCommGroup.toAddCommMonoid
      (Representation.ofModule' (k := k) (G := G) M).dual.instModuleMonoidAlgebraAsModule
      inferInstance :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rcases klein_isClassifiedIndec_of_isIndecomposable hσ hτ hστ
      (((isIndecomposableModule_dual_iff k G M).mpr hIndec).of_linearEquiv eId) with
      h | h | ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩ | ⟨f, hf, hfi, n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩
  · obtain ⟨e⟩ := h; exact absurd (kleinThreeKerSpace_transport_top σ τ e hTop)
      (kleinThreeKerSpace_regMod_ne_top k hσ hτ hστ)
  · obtain ⟨e⟩ := h; obtain ⟨eD⟩ := dualMod_trivialMod k G
    exact Or.inl (dual_equiv_of_dualMod_equiv e eD)
  · exact absurd (kleinThreeKerSpace_transport_top σ τ e hTop)
      (kleinThreeKerSpace_mMod_ne_top k hσ hτ hστ hn)
  · by_cases h3 : 3 ≤ n
    · exact absurd (kleinThreeKerSpace_transport_top σ τ e hTop)
        (kleinThreeKerSpace_wMod_ne_top k hσ hτ hστ h3)
    · rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
      · obtain ⟨eD⟩ := dualMod_wMod k hσ hτ hστ 1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(dualDualEquiv k G M).trans
          ((dualMapEquiv e.symm).trans eD)⟩))))
      · obtain ⟨eD⟩ := dualMod_wMod k hσ hτ hστ 2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(dualDualEquiv k G M).trans
          ((dualMapEquiv e.symm).trans eD)⟩))))
  · by_cases hfx : f = Polynomial.X
    · subst hfx; by_cases h2 : 2 ≤ n
      · exact absurd (kleinThreeKerSpace_transport_top σ τ e hTop)
          (kleinThreeKerSpace_et_ne_top k hσ hτ hστ h2)
      · obtain rfl : n = 1 := by omega
        obtain ⟨eD⟩ := dualMod_ePolyMod k hσ hτ hστ Polynomial.monic_X (n := 1) (by simp)
        exact Or.inr (Or.inl (dual_equiv_of_dualMod_equiv e eD))
    · by_cases hfx1 : f = Polynomial.X + 1
      · subst hfx1; by_cases h2 : 2 ≤ n
        · exact absurd (kleinThreeKerSpace_transport_top σ τ e hTop)
            (kleinThreeKerSpace_et1_ne_top k hσ hτ hστ h2)
        · obtain rfl : n = 1 := by omega
          obtain ⟨hm, _, hfd⟩ := poly_X_add_one_props k
          obtain ⟨eD⟩ := dualMod_ePolyMod k hσ hτ hστ hm
            (by rw [pow_one, hfd]; exact zero_lt_one)
          exact Or.inr (Or.inr (Or.inl (dual_equiv_of_dualMod_equiv e eD)))
      · exact absurd (kleinThreeKerSpace_transport_top σ τ e hTop)
          (kleinThreeKerSpace_ef_ne_top k hσ hτ hστ hf hfi hfx hfx1 hn)
  · by_cases h2 : 2 ≤ n
    · exact absurd (kleinThreeKerSpace_transport_top σ τ e hTop)
        (kleinThreeKerSpace_einf_ne_top k hσ hτ hστ h2)
    · obtain rfl : n = 1 := by omega
      obtain ⟨eD⟩ := dualMod_eInfMod k hσ hτ hστ 1
      exact Or.inr (Or.inr (Or.inr (Or.inl (dual_equiv_of_dualMod_equiv e eD))))

/-- **Theorem 4.8 (`thm:pfsub`, direct-sum decomposition)**: every submodule of a projective-free
permutation `k[V₄]`-module decomposes as a finite direct sum of modules in
`{k, E_t, E_{t+1}, E_∞, M_3, M_5}`. -/
theorem thm_pfsub {k G : Type*} {P : Type w} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    (hPerm : IsPermModule k G P) (hPF : IsProjFree k G P) (M : Submodule k[G] P) :
    ∃ (n : ℕ) (N : Fin n → Type w) (_ : ∀ i, AddCommGroup (N i))
      (_ : ∀ i, Module k (N i)) (_ : ∀ i, Module k[G] (N i))
      (_ : ∀ i, IsScalarTower k k[G] (N i)),
      (∀ i, IsPfSubIndec k hσ hτ hστ (N i)) ∧ Nonempty (M ≃ₗ[k[G]] ⨁ i, N i) := by
  classical
  let _ : FiniteDimensional k P := hPerm.finiteDimensional
  let _ : FiniteDimensional k M :=
    Module.Finite.of_injective (M.subtype.restrictScalars k) Subtype.val_injective
  let _ : IsArtinian k[G] M := isArtinian_of_finiteDimensional
  obtain ⟨s, hsIndec, ⟨eDS⟩⟩ :=
    TauCeti.exists_linearEquiv_directSum_isIndecomposableModule (A := k[G]) (M := M)
  let eFin : s ≃ Fin s.card := s.equivFin
  let N : Fin s.card → Type w := fun i ↦ ((eFin.symm i).1 : Submodule k[G] M)
  refine ⟨s.card, N, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun i ↦ ?_, ⟨eDS.trans (DirectSum.lequivCongrLeft k[G] eFin)⟩⟩
  let Q : Submodule k[G] M := (eFin.symm i).1; let Q' : Submodule k[G] P := Q.map M.subtype
  have eQ : Q ≃ₗ[k[G]] Q' := Submodule.equivMapOfInjective M.subtype Subtype.val_injective Q
  exact (thm_pfsub_indec hσ hτ hστ hPerm hPF Q'
    ((hsIndec Q (eFin.symm i).2).of_linearEquiv eQ)).of_linearEquiv eQ.symm

end TheoremPfSub

section ClosingEmbeddings

variable (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

omit [CharP k 2] [IsKleinFour G] in
private lemma smul_comm_kg {X : Type*} [AddCommGroup X] [Module k X] [Module k[G] X]
    [IsScalarTower k k[G] X] (g : k[G]) (r : k) (x : X) : g • (r • x) = r • (g • x) := by
  calc g • (r • x) = g • ((r • (1 : k[G])) • x) := by rw [smul_assoc, one_smul]
    _ = (g * (r • (1 : k[G]))) • x := by rw [← mul_smul]
    _ = (r • (g * 1)) • x := by rw [mul_smul_comm]
    _ = r • (g • x) := by rw [mul_one, smul_assoc]

/-- Helper lifting a basis map out of `MMod n` that intertwines `a` and `b` to `k[G]`-linearity. -/
noncomputable def mBasisLinearMapKG {N : Type*} [AddCommGroup N] [Module k N]
    [Module k[G] N] [IsScalarTower k k[G] N] (n : ℕ) (φ : Fin n ⊕ Fin (n + 1) → N)
    (ha : ∀ x, ((mBasis k hσ hτ hστ n).constr k φ) (aGen k σ • mBasis k hσ hτ hστ n x) =
      aGen k σ • φ x)
    (hb : ∀ x, ((mBasis k hσ hτ hστ n).constr k φ) (bGen k τ • mBasis k hσ hτ hστ n x) =
      bGen k τ • φ x) : MMod k hσ hτ hστ n →ₗ[k[G]] N :=
  let B := mBasis k hσ hτ hστ n; let f := B.constr k φ
  have ha' : ∀ m, f (aGen k σ • m) = aGen k σ • f m := fun m ↦ by
    rw [← B.sum_repr m, map_sum, Finset.smul_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_comm_kg, f.map_smul, ha x, f.map_smul, B.constr_basis, smul_comm_kg]
  have hb' : ∀ m, f (bGen k τ • m) = bGen k τ • f m := fun m ↦ by
    rw [← B.sum_repr m, map_sum, Finset.smul_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_comm_kg, f.map_smul, hb x, f.map_smul, B.constr_basis, smul_comm_kg]
  linearMapKG_of_aGen_bGen k hσ hτ hστ f ha' hb'

lemma mBasisLinearMapKG_apply {N : Type*} [AddCommGroup N] [Module k N]
    [Module k[G] N] [IsScalarTower k k[G] N] (n : ℕ) (φ : Fin n ⊕ Fin (n + 1) → N)
    (ha : ∀ x, ((mBasis k hσ hτ hστ n).constr k φ) (aGen k σ • mBasis k hσ hτ hστ n x) =
      aGen k σ • φ x)
    (hb : ∀ x, ((mBasis k hσ hτ hστ n).constr k φ) (bGen k τ • mBasis k hσ hτ hστ n x) =
      bGen k τ • φ x) (x : Fin n ⊕ Fin (n + 1)) :
    mBasisLinearMapKG k hσ hτ hστ n φ ha hb (mBasis k hσ hτ hστ n x) = φ x := by
  dsimp [mBasisLinearMapKG]; rw [linearMapKG_of_aGen_bGen_apply, Module.Basis.constr_basis]

private lemma ePolyBasis_coord_apply_u_v {f : k[X]} (hf : f.Monic) (n : ℕ)
    (s : Fin (f ^ n).natDegree ⊕ Fin (f ^ n).natDegree) (i : Fin (f ^ n).natDegree) :
    ((ePolyBasis k hσ hτ hστ hf n).repr (ePolyU k hσ hτ hστ i) s =
      if s = Sum.inl i then 1 else 0) ∧
    ((ePolyBasis k hσ hτ hστ hf n).repr (ePolyV k hσ hτ hστ i) s =
      if s = Sum.inr i then 1 else 0) := by
  have h := ePolyBasis_coord_u_v k hσ hτ hστ hf n s i
  simpa only [Module.Basis.coord_apply] using h

/-- Explicit embedding `M₃ →ₗ[k[G]] E_t × E_∞` (Closing Remark of Section 4.A). -/
noncomputable def mModOne_embed_et_einf :
    MMod k hσ hτ hστ 1 →ₗ[k[G]] (EMod k hσ hτ hστ Polynomial.X × EInfMod k hσ hτ hστ 1) :=
  let w1 := ePolyU k hσ hτ hστ (f := Polynomial.X) ⟨0, by simp⟩
  let x1 := ePolyV k hσ hτ hστ (f := Polynomial.X) ⟨0, by simp⟩
  let w2 := eInfU k hσ hτ hστ ⟨0, zero_lt_one⟩; let y2 := eInfV k hσ hτ hστ ⟨0, zero_lt_one⟩
  let φ : Fin 1 ⊕ Fin (1 + 1) → EMod k hσ hτ hστ Polynomial.X × EInfMod k hσ hτ hστ 1 := fun
    | Sum.inl _ => (w1, w2) | Sum.inr 0 => (x1, 0) | Sum.inr 1 => (0, y2)
  mBasisLinearMapKG k hσ hτ hστ 1 φ
    (fun x ↦ by
      rcases x with i | j
      · fin_cases i; dsimp [φ]
        rw [mBasis_inl, mMod_aGen_u, ← mBasis_inr, Module.Basis.constr_basis]; dsimp [φ]
        simp [w1, x1, w2, (eInfMod_aGen_u_zero k hσ hτ hστ zero_lt_one).symm]
      · fin_cases j <;>
        { dsimp [φ]; rw [mBasis_inr, mMod_aGen_v, map_zero]
          ext <;> simp [x1, y2, ePolyMod_aGen_v, eInfMod_aGen_v] })
    (fun x ↦ by
      rcases x with i | j
      · fin_cases i; dsimp [φ]
        rw [mBasis_inl, mMod_bGen_u, ← mBasis_inr, Module.Basis.constr_basis]; dsimp [φ]
        simp [w1, w2, y2]
      · fin_cases j <;>
        { dsimp [φ]; rw [mBasis_inr, mMod_bGen_v, map_zero]
          ext <;> simp [x1, y2, ePolyMod_bGen_v, eInfMod_bGen_v] })

theorem mModOne_embed_et_einf_injective :
    Function.Injective (mModOne_embed_et_einf k hσ hτ hστ) := by
  rw [injective_iff_map_eq_zero]; intro m hm
  let B := mBasis k hσ hτ hστ 1; let c := B.repr m
  rw [← B.sum_repr m, map_sum, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two] at hm
  simp only [B, LinearMap.map_smul_of_tower, mModOne_embed_et_einf, mBasisLinearMapKG_apply] at hm
  let Be := ePolyBasis k hσ hτ hστ Polynomial.monic_X 1; let Bi := eInfBasis k hσ hτ hστ 1
  have hUV0 := ePolyBasis_coord_apply_u_v k hσ hτ hστ Polynomial.monic_X 1 (Sum.inl ⟨0, by simp⟩)
  have hUV1 := ePolyBasis_coord_apply_u_v k hσ hτ hστ Polynomial.monic_X 1 (Sum.inr ⟨0, by simp⟩)
  have hc0 : c (Sum.inl 0) = 0 := by
    simpa [Be, c, (hUV0 _).1, (hUV0 _).2] using
      congrArg (fun p ↦ Be.coord (Sum.inl ⟨0, by simp⟩) p.1) hm
  have hc1 : c (Sum.inr 0) = 0 := by
    simpa [Be, c, (hUV1 _).1, (hUV1 _).2] using
      congrArg (fun p ↦ Be.coord (Sum.inr ⟨0, by simp⟩) p.1) hm
  have hc2 : c (Sum.inr 1) = 0 := by
    simpa [Bi, c, Bi.coord_apply, ← eInfBasis_inl, ← eInfBasis_inr] using
      congrArg (fun p ↦ Bi.coord (Sum.inr 0) p.2) hm
  rw [← B.sum_repr m, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
  simp [c, hc0, hc1, hc2]

/-- Explicit embedding `M₅ →ₗ[k[G]] E_t × E_{t+1} × E_∞` (Closing Remark of Section 4.A). -/
noncomputable def mModTwo_embed_et_et1_einf :
    MMod k hσ hτ hστ 2 →ₗ[k[G]]
      (EMod k hσ hτ hστ Polynomial.X × EMod k hσ hτ hστ (Polynomial.X + 1) ×
        EInfMod k hσ hτ hστ 1) :=
  let w1 := ePolyU k hσ hτ hστ (f := Polynomial.X) ⟨0, by simp⟩
  let x1 := ePolyV k hσ hτ hστ (f := Polynomial.X) ⟨0, by simp⟩
  have h0 : 0 < ((Polynomial.X + 1 : k[X]) ^ 1).natDegree := by
    rw [pow_one, (poly_X_add_one_props k).2.2]; exact zero_lt_one
  let w2 := ePolyU k hσ hτ hστ (f := Polynomial.X + 1) ⟨0, h0⟩
  let x2 := ePolyV k hσ hτ hστ (f := Polynomial.X + 1) ⟨0, h0⟩
  let w3 := eInfU k hσ hτ hστ ⟨0, zero_lt_one⟩; let y3 := eInfV k hσ hτ hστ ⟨0, zero_lt_one⟩
  let φ : Fin 2 ⊕ Fin (2 + 1) → EMod k hσ hτ hστ Polynomial.X ×
      EMod k hσ hτ hστ (Polynomial.X + 1) × EInfMod k hσ hτ hστ 1 := fun
    | Sum.inl 0 => (w1, w2, 0) | Sum.inl 1 => (0, w2, w3)
    | Sum.inr 0 => (x1, x2, 0) | Sum.inr 1 => (0, x2, 0) | Sum.inr 2 => (0, x2, y3)
  mBasisLinearMapKG k hσ hτ hστ 2 φ
    (fun x ↦ by
      rcases x with i | j
      · fin_cases i
        · dsimp [φ]; rw [mBasis_inl, mMod_aGen_u, ← mBasis_inr, Module.Basis.constr_basis]
          dsimp [φ]; simp [w1, x1, w2, x2]
        · dsimp [φ]; rw [mBasis_inl, mMod_aGen_u, ← mBasis_inr, Module.Basis.constr_basis]
          dsimp [φ]; simp [w2, x2, w3, (eInfMod_aGen_u_zero k hσ hτ hστ zero_lt_one).symm]
      · fin_cases j <;>
        { dsimp [φ]; rw [mBasis_inr, mMod_aGen_v, map_zero]
          ext <;> simp [x1, x2, y3, ePolyMod_aGen_v, eInfMod_aGen_v] })
    (fun x ↦ by
      rcases x with i | j
      · fin_cases i <;>
        { dsimp [φ]; rw [mBasis_inl, mMod_bGen_u, ← mBasis_inr, Module.Basis.constr_basis]
          dsimp [φ]; simp [w1, w2, x2, w3, y3] }
      · fin_cases j <;>
        { dsimp [φ]; rw [mBasis_inr, mMod_bGen_v, map_zero]
          ext <;> simp [x1, x2, y3, ePolyMod_bGen_v, eInfMod_bGen_v] })

theorem mModTwo_embed_et_et1_einf_injective :
    Function.Injective (mModTwo_embed_et_et1_einf k hσ hτ hστ) := by
  rw [injective_iff_map_eq_zero]; intro m hm
  let B := mBasis k hσ hτ hστ 2; let c := B.repr m
  obtain ⟨hm1, _, hfd⟩ := poly_X_add_one_props k
  have h0 : 0 < ((Polynomial.X + 1 : k[X]) ^ 1).natDegree := by rw [pow_one, hfd]; exact zero_lt_one
  rw [← B.sum_repr m, map_sum, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three] at hm
  simp only [B, LinearMap.map_smul_of_tower, mModTwo_embed_et_et1_einf, mBasisLinearMapKG_apply]
    at hm
  let Be := ePolyBasis k hσ hτ hστ Polynomial.monic_X 1; let Bi := eInfBasis k hσ hτ hστ 1
  let Be1 := ePolyBasis k hσ hτ hστ hm1 1
  have hUV0 := ePolyBasis_coord_apply_u_v k hσ hτ hστ Polynomial.monic_X 1 (Sum.inl ⟨0, by simp⟩)
  have hUV2 := ePolyBasis_coord_apply_u_v k hσ hτ hστ Polynomial.monic_X 1 (Sum.inr ⟨0, by simp⟩)
  have hUV3 := ePolyBasis_coord_apply_u_v k hσ hτ hστ hm1 1 (Sum.inr ⟨0, h0⟩)
  have hc0 : c (Sum.inl 0) = 0 := by
    simpa [Be, c, (hUV0 _).1, (hUV0 _).2] using
      congrArg (fun p ↦ Be.coord (Sum.inl ⟨0, by simp⟩) p.1) hm
  have hc2 : c (Sum.inr 0) = 0 := by
    simpa [Be, c, (hUV2 _).1, (hUV2 _).2] using
      congrArg (fun p ↦ Be.coord (Sum.inr ⟨0, by simp⟩) p.1) hm
  have hc1 : c (Sum.inl 1) = 0 := by
    simpa [Bi, c, Bi.coord_apply, ← eInfBasis_inl, ← eInfBasis_inr] using
      congrArg (fun p ↦ Bi.coord (Sum.inl 0) p.2.2) hm
  have hc4 : c (Sum.inr 2) = 0 := by
    simpa [Bi, c, Bi.coord_apply, ← eInfBasis_inl, ← eInfBasis_inr] using
      congrArg (fun p ↦ Bi.coord (Sum.inr 0) p.2.2) hm
  have hc3 : c (Sum.inr 1) = 0 := by
    simpa [B, Be1, c, (hUV3 _).1, (hUV3 _).2, hc0, hc1, hc2, hc4] using
      congrArg (fun p ↦ Be1.coord (Sum.inr ⟨0, h0⟩) p.2.1) hm
  rw [← B.sum_repr m, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three]
  simp [c, hc0, hc1, hc2, hc3, hc4]

end ClosingEmbeddings

end Papers.arxiv_2507_11469
