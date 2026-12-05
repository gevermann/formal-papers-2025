module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a010.GrassmannCounting

import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section C.1: Claim C.1 and `MainHypothesis → SideConditionConjecture`

This module formalizes Claim C.1 and Section C.1 of Khot–Minzer–Safra (Theory of Computing 2025,
`toc-v021a010`), proving that Hypothesis 2.5 (`MainHypothesis`) implies Hypothesis 2.12
(`SideConditionConjecture`) for linear side conditions of rank `r ≤ n / 3`.

## Main results

* `Papers.«toc-v021a010».card_preimage_proj_subspace` (Claim C.1).
* `Papers.«toc-v021a010».mainHypothesis_implies_sideConditionHypothesis` (§C.1).
-/

public section

namespace Papers.toc_v021a010

open Finset
open scoped BigOperators

/-! ### Section C.1: Claim C.1 and `MainHypothesis → SideConditionConjecture` -/

/-- Projection of a subspace `Q ≤ 𝔽₂ⁿ` onto a complement `W` along `H`: `(Q ⊔ H) ⊓ W`. -/
@[expose] def projToCompl {n : ℕ} (H W : Submodule (ZMod 2) (F2Vec n))
    (Q : Submodule (ZMod 2) (F2Vec n)) : Submodule (ZMod 2) W :=
  ((Q ⊔ H) ⊓ W).comap W.subtype

/-- Bijection between linear maps `Q₀ →ₗ[ZMod 2] H` and `q`-subspaces `Q ≤ 𝔽₂ⁿ` disjoint from `H`
whose projection `(Q ⊔ H) ⊓ W` equals `Q₀`. -/
private noncomputable def graphEquivProjFiber {n q : ℕ}
    {H W : Submodule (ZMod 2) (F2Vec n)} (hHW : IsCompl H W)
    (Q₀ : GrassmannVertex (ZMod 2) W q) :
    (Q₀.1 →ₗ[ZMod 2] H) ≃
      {Q : GrassmannVertex (ZMod 2) (F2Vec n) q //
        Disjoint Q.1 H ∧ projToCompl H W Q.1 = Q₀.1} := by
  let emb (φ : Q₀.1 →ₗ[ZMod 2] H) : Q₀.1 →ₗ[ZMod 2] F2Vec n :=
    { toFun := fun x => (x.1 : F2Vec n) + (φ x : F2Vec n)
      map_add' := fun x y => by simp [add_add_add_comm]
      map_smul' := fun c x => by simp [smul_add] }
  have hemb_inj (φ : Q₀.1 →ₗ[ZMod 2] H) : Function.Injective (emb φ) := by
    intro x y hxy
    have hdiff : ((x.1 : F2Vec n) - (y.1 : F2Vec n)) = (φ y : F2Vec n) - (φ x : F2Vec n) := by
      have h1 : (x.1 : F2Vec n) + (φ x : F2Vec n) = (y.1 : F2Vec n) + (φ y : F2Vec n) := hxy
      rw [sub_eq_sub_iff_add_eq_add]
      simpa [add_comm] using h1
    have hmemW : (x.1 : F2Vec n) - (y.1 : F2Vec n) ∈ W := W.sub_mem x.1.2 y.1.2
    have hmemH : (x.1 : F2Vec n) - (y.1 : F2Vec n) ∈ H := hdiff ▸ H.sub_mem (φ y).2 (φ x).2
    have h0 : (x.1 : F2Vec n) - (y.1 : F2Vec n) = 0 :=
      (Submodule.mem_bot _).1 (hHW.disjoint.le_bot ⟨hmemH, hmemW⟩)
    exact Subtype.ext (Subtype.ext (sub_eq_zero.1 h0))
  have hgraph_disj (φ : Q₀.1 →ₗ[ZMod 2] H) : Disjoint (LinearMap.range (emb φ)) H := by
    rw [Submodule.disjoint_def]
    rintro v ⟨x, rfl⟩ hvH
    have hxH : (x.1 : F2Vec n) ∈ H := by
      have := H.sub_mem hvH (φ x).2
      simpa [emb] using this
    have hx0 : (x.1 : F2Vec n) = 0 := (Submodule.mem_bot _).1 (hHW.disjoint.le_bot ⟨hxH, x.1.2⟩)
    have hx_zero : x = 0 := Subtype.ext (Subtype.ext hx0)
    simp [emb, hx_zero]
  have hgraph_proj (φ : Q₀.1 →ₗ[ZMod 2] H) : projToCompl H W (LinearMap.range (emb φ)) = Q₀.1 := by
    ext ⟨w, hw⟩
    simp only [projToCompl, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_inf,
      hw, and_true, Submodule.mem_sup, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, h, hh, hsum⟩
      have hdiff : w - (x.1 : F2Vec n) = (φ x : F2Vec n) + h := by
        have h1 : (x.1 : F2Vec n) + (φ x : F2Vec n) + h = w := hsum
        rw [sub_eq_iff_eq_add]
        rw [← h1]; abel
      have hmemW : w - (x.1 : F2Vec n) ∈ W := W.sub_mem hw x.1.2
      have hmemH : w - (x.1 : F2Vec n) ∈ H := hdiff ▸ H.add_mem (φ x).2 hh
      have h0 : w - (x.1 : F2Vec n) = 0 :=
        (Submodule.mem_bot _).1 (hHW.disjoint.le_bot ⟨hmemH, hmemW⟩)
      have hwx : (⟨w, hw⟩ : W) = x.1 := Subtype.ext (sub_eq_zero.1 h0)
      exact hwx ▸ x.2
    · intro hQ₀
      refine ⟨(emb φ) ⟨⟨w, hw⟩, hQ₀⟩, ⟨⟨⟨w, hw⟩, hQ₀⟩, rfl⟩, -(φ ⟨⟨w, hw⟩, hQ₀⟩ : F2Vec n),
        H.neg_mem (φ _).2, ?_⟩
      simp [emb]
  -- Inverse: given `Q` with `Disjoint Q H` and `projToCompl H W Q = Q₀`, each `x ∈ Q₀` has a unique
  -- lift `x + h ∈ Q` with `h ∈ H`.
  have hexists_lift (Q : GrassmannVertex (ZMod 2) (F2Vec n) q)
      (hdisj : Disjoint Q.1 H) (hproj : projToCompl H W Q.1 = Q₀.1) (x : Q₀.1) :
      ∃! h : H, (x.1 : F2Vec n) + (h : F2Vec n) ∈ Q.1 := by
    have hx_mem : x.1 ∈ projToCompl H W Q.1 := by rw [hproj]; exact x.2
    simp only [projToCompl, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_inf,
      Submodule.mem_sup] at hx_mem
    obtain ⟨⟨v, hvQ, h', hh', hsum⟩, _⟩ := hx_mem
    refine ⟨⟨-h', H.neg_mem hh'⟩, ?_, ?_⟩
    · have hv_eq : (x.1 : F2Vec n) + (-h') = v := by rw [← hsum]; abel
      change (x.1 : F2Vec n) + (-h') ∈ Q.1
      rw [hv_eq]; exact hvQ
    · rintro ⟨h₁, hh₁⟩ h1
      apply Subtype.ext
      have h2 : (x.1 : F2Vec n) + (-h') ∈ Q.1 := by
        have hv_eq : (x.1 : F2Vec n) + (-h') = v := by rw [← hsum]; abel
        rw [hv_eq]; exact hvQ
      have hdiff : h₁ - (-h') ∈ Q.1 := by
        have heq : h₁ - (-h') = ((x.1 : F2Vec n) + h₁) - ((x.1 : F2Vec n) + (-h')) := by abel
        rw [heq]
        exact Q.1.sub_mem h1 h2
      have hdiffH : h₁ - (-h') ∈ H := H.sub_mem hh₁ (H.neg_mem hh')
      exact sub_eq_zero.1 ((Submodule.mem_bot _).1 (hdisj.le_bot ⟨hdiff, hdiffH⟩))
  refine
    { toFun := fun φ =>
        ⟨⟨LinearMap.range (emb φ), by rw [LinearMap.finrank_range_of_inj (hemb_inj φ), Q₀.2]⟩,
          hgraph_disj φ, hgraph_proj φ⟩
      invFun := fun Q =>
        { toFun := fun x => Classical.choose (hexists_lift Q.1 Q.2.1 Q.2.2 x)
          map_add' := fun x y => by
            set hx_val := Classical.choose (hexists_lift Q.1 Q.2.1 Q.2.2 x)
            set hy_val := Classical.choose (hexists_lift Q.1 Q.2.1 Q.2.2 y)
            have hx := (Classical.choose_spec (hexists_lift Q.1 Q.2.1 Q.2.2 x)).1
            have hy := (Classical.choose_spec (hexists_lift Q.1 Q.2.1 Q.2.2 y)).1
            have hsum : ((x + y).1 : F2Vec n) + ((hx_val + hy_val : H) : F2Vec n) ∈ Q.1.1 := by
              have heq : ((x + y).1 : F2Vec n) + ((hx_val + hy_val : H) : F2Vec n) =
                  ((x.1 : F2Vec n) + (hx_val : F2Vec n)) +
                  ((y.1 : F2Vec n) + (hy_val : F2Vec n)) := by
                change ((x.1 : F2Vec n) + (y.1 : F2Vec n)) +
                  ((hx_val : F2Vec n) + (hy_val : F2Vec n)) = _
                abel
              rw [heq]
              exact Q.1.1.add_mem hx hy
            exact ((Classical.choose_spec (hexists_lift Q.1 Q.2.1 Q.2.2 (x + y))).2 _ hsum).symm
          map_smul' := fun c x => by
            set hx_val := Classical.choose (hexists_lift Q.1 Q.2.1 Q.2.2 x)
            have hx := (Classical.choose_spec (hexists_lift Q.1 Q.2.1 Q.2.2 x)).1
            have hsm : ((c • x).1 : F2Vec n) + ((c • hx_val : H) : F2Vec n) ∈ Q.1.1 := by
              have heq : ((c • x).1 : F2Vec n) + ((c • hx_val : H) : F2Vec n) =
                  c • ((x.1 : F2Vec n) + (hx_val : F2Vec n)) := by
                change c • (x.1 : F2Vec n) + c • (hx_val : F2Vec n) = _
                rw [smul_add]
              rw [heq]
              exact Q.1.1.smul_mem c hx
            exact ((Classical.choose_spec (hexists_lift Q.1 Q.2.1 Q.2.2 (c • x))).2 _ hsm).symm }
      left_inv := fun φ => by
        apply LinearMap.ext; intro x
        have hmem : (x.1 : F2Vec n) + (φ x : F2Vec n) ∈ LinearMap.range (emb φ) := ⟨x, rfl⟩
        have hspec := Classical.choose_spec
          (hexists_lift ⟨LinearMap.range (emb φ), by
            rw [LinearMap.finrank_range_of_inj (hemb_inj φ), Q₀.2]⟩
            (hgraph_disj φ) (hgraph_proj φ) x)
        exact (hspec.2 (φ x) hmem).symm
      right_inv := fun Q => by
        apply Subtype.ext
        apply Subtype.ext
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · rintro v ⟨x, rfl⟩
          exact (Classical.choose_spec (hexists_lift Q.1 Q.2.1 Q.2.2 x)).1
        · rw [LinearMap.finrank_range_of_inj (hemb_inj _), Q₀.2, Q.1.2] }

private theorem mem_graphEquivProjFiber_iff {n q : ℕ}
    {H W : Submodule (ZMod 2) (F2Vec n)} (hHW : IsCompl H W)
    (Q₀ : GrassmannVertex (ZMod 2) W q) (φ : Q₀.1 →ₗ[ZMod 2] H) (v : F2Vec n) :
    v ∈ (graphEquivProjFiber hHW Q₀ φ).1.1 ↔
      ∃ x : Q₀.1, (x.1 : F2Vec n) + (φ x : F2Vec n) = v :=
  Iff.rfl

private theorem graphEquivProjFiber_le_iff {n q ℓ : ℕ}
    {H W : Submodule (ZMod 2) (F2Vec n)} (hHW : IsCompl H W)
    (Q : GrassmannVertex (ZMod 2) (F2Vec n) q) (hQdisj : Disjoint Q.1 H)
    (Q₀ : GrassmannVertex (ZMod 2) W q) (hQ₀ : Q₀.1 = projToCompl H W Q.1)
    (L₀ : GrassmannVertex (ZMod 2) W ℓ) (hQ₀L₀ : Q₀.1 ≤ L₀.1)
    (φ : L₀.1 →ₗ[ZMod 2] H) :
    Q.1 ≤ (graphEquivProjFiber hHW L₀ φ).1.1 ↔
      φ.comp (Submodule.inclusion hQ₀L₀) =
        (graphEquivProjFiber hHW Q₀).symm ⟨Q, hQdisj, hQ₀.symm⟩ := by
  set φQ : Q₀.1 →ₗ[ZMod 2] H := (graphEquivProjFiber hHW Q₀).symm ⟨Q, hQdisj, hQ₀.symm⟩
  set incl : Q₀.1 →ₗ[ZMod 2] L₀.1 := Submodule.inclusion hQ₀L₀
  have hQeq : (graphEquivProjFiber hHW Q₀ φQ).1 = Q :=
    congrArg Subtype.val ((graphEquivProjFiber hHW Q₀).apply_symm_apply ⟨Q, hQdisj, hQ₀.symm⟩)
  constructor
  · intro hle
    apply LinearMap.ext; intro x
    have hxQ : (x.1 : F2Vec n) + (φQ x : F2Vec n) ∈ Q.1 := by
      rw [← hQeq, mem_graphEquivProjFiber_iff]
      exact ⟨x, rfl⟩
    have hxL := (mem_graphEquivProjFiber_iff hHW L₀ φ _).1 (hle hxQ)
    obtain ⟨y, hy⟩ := hxL
    have hdiff : (x.1 : F2Vec n) - (y.1 : F2Vec n) = (φ y : F2Vec n) - (φQ x : F2Vec n) := by
      rw [sub_eq_sub_iff_add_eq_add]
      simpa [add_comm] using hy.symm
    have hmemW : (x.1 : F2Vec n) - (y.1 : F2Vec n) ∈ W := W.sub_mem x.1.2 y.1.2
    have hmemH : (x.1 : F2Vec n) - (y.1 : F2Vec n) ∈ H := hdiff ▸ H.sub_mem (φ y).2 (φQ x).2
    have h0 : (x.1 : F2Vec n) - (y.1 : F2Vec n) = 0 :=
      (Submodule.mem_bot _).1 (hHW.disjoint.le_bot ⟨hmemH, hmemW⟩)
    have hxy : y = incl x := Subtype.ext (Subtype.ext (sub_eq_zero.1 h0).symm)
    subst hxy
    have hφeq : (φ (incl x) : F2Vec n) = (φQ x : F2Vec n) :=
      sub_eq_zero.1 (hdiff.symm.trans h0)
    exact Subtype.ext hφeq
  · intro hres v hvQ
    rw [← hQeq, mem_graphEquivProjFiber_iff] at hvQ
    obtain ⟨x, rfl⟩ := hvQ
    rw [mem_graphEquivProjFiber_iff]
    refine ⟨incl x, ?_⟩
    have h1 : φ (incl x) = φQ x := congrArg (fun f => f x) hres
    simp [incl, h1]

private theorem restrictMap_surjective {n : ℕ}
    {H W : Submodule (ZMod 2) (F2Vec n)} {Q₀ L₀ : Submodule (ZMod 2) W} (hQ₀L₀ : Q₀ ≤ L₀) :
    Function.Surjective (fun φ : L₀ →ₗ[ZMod 2] H => φ.comp (Submodule.inclusion hQ₀L₀)) := by
  intro ψ
  set incl : Q₀ →ₗ[ZMod 2] L₀ := Submodule.inclusion hQ₀L₀
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range incl)
  have hinj : Function.Injective incl := Submodule.inclusion_injective hQ₀L₀
  let e := LinearEquiv.ofInjective incl hinj
  refine ⟨ψ.comp (e.symm.toLinearMap.comp (Submodule.projectionOnto _ _ hC)), ?_⟩
  apply LinearMap.ext; intro x
  change ψ (e.symm (Submodule.projectionOnto _ _ hC (incl x))) = ψ x
  rw [Submodule.projectionOnto_apply_of_mem_left hC (LinearMap.mem_range_self incl x)]
  have he : (⟨incl x, LinearMap.mem_range_self incl x⟩ : LinearMap.range incl) = e x := rfl
  rw [he, e.symm_apply_apply]

/-- **Claim C.1**: given a complement `W` of an `r`-dimensional subspace `H ≤ 𝔽₂ⁿ`, every
`q`-subspace `Q₀ ≤ W` has the exact same number `2 ^ (r * q)` of preimages `Q ∈ G(𝔽₂ⁿ, q)`
satisfying `Disjoint Q H` and `(Q ⊔ H) ⊓ W = Q₀`. Hence for uniform `Q` conditioned on
`Q ∩ H = {0}`, `(Q ⊔ H) ⊓ W` is uniformly distributed on `G(W, q)`. -/
theorem card_preimage_proj_subspace {n r q : ℕ}
    {H W : Submodule (ZMod 2) (F2Vec n)} (hHW : IsCompl H W)
    (hr : Module.finrank (ZMod 2) H = r) (Q₀ : GrassmannVertex (ZMod 2) W q)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec n) q)]
    [DecidablePred fun Q : GrassmannVertex (ZMod 2) (F2Vec n) q =>
      Disjoint Q.1 H ∧ projToCompl H W Q.1 = Q₀.1] :
    (Finset.univ.filter fun Q : GrassmannVertex (ZMod 2) (F2Vec n) q =>
      Disjoint Q.1 H ∧ projToCompl H W Q.1 = Q₀.1).card = 2 ^ (r * q) := by
  classical
  have : Finite (Q₀.1 →ₗ[ZMod 2] H) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ := Fintype.ofFinite (Q₀.1 →ₗ[ZMod 2] H)
  rw [← Fintype.card_subtype, ← Fintype.card_congr (graphEquivProjFiber hHW Q₀)]
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Module.finrank_linearMap, Q₀.2, hr,
    mul_comm]

/-- Number of extensions of a linear map `φQ : Q₀ →ₗ[ZMod 2] H` to `L₀ →ₗ[ZMod 2] H` (for
`Q₀ ≤ L₀`) equals `2 ^ (finrank H * (finrank L₀ - finrank Q₀))`. -/
private theorem card_linearMap_restrict_eq {V H : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] [AddCommGroup H] [Module (ZMod 2) H] [Finite H]
    {Q₀ L₀ : Submodule (ZMod 2) V} (hQ₀L₀ : Q₀ ≤ L₀) (φQ : Q₀ →ₗ[ZMod 2] H)
    [Fintype (L₀ →ₗ[ZMod 2] H)]
    [DecidablePred fun φ : L₀ →ₗ[ZMod 2] H => φ.comp (Submodule.inclusion hQ₀L₀) = φQ] :
    (Finset.univ.filter fun φ : L₀ →ₗ[ZMod 2] H =>
      φ.comp (Submodule.inclusion hQ₀L₀) = φQ).card =
      2 ^ (Module.finrank (ZMod 2) H *
        (Module.finrank (ZMod 2) L₀ - Module.finrank (ZMod 2) Q₀)) := by
  classical
  let _ := Fintype.ofFinite V
  let incl : Q₀ →ₗ[ZMod 2] L₀ := Submodule.inclusion hQ₀L₀
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range incl)
  have hinj : Function.Injective incl := Submodule.inclusion_injective hQ₀L₀
  let e := LinearEquiv.ofInjective incl hinj
  have hC_rk : Module.finrank (ZMod 2) C =
      Module.finrank (ZMod 2) L₀ - Module.finrank (ZMod 2) Q₀ := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range incl) C
    rw [hC.sup_eq_top, hC.disjoint.eq_bot, finrank_top, finrank_bot, add_zero,
      LinearMap.finrank_range_of_inj hinj] at hmod
    omega
  have : Finite (C →ₗ[ZMod 2] H) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have _ : Fintype (C →ₗ[ZMod 2] H) := Fintype.ofFinite (C →ₗ[ZMod 2] H)
  let extEquiv : {φ : L₀ →ₗ[ZMod 2] H // φ.comp incl = φQ} ≃ (C →ₗ[ZMod 2] H) :=
    { toFun := fun φ => φ.1.comp C.subtype
      invFun := fun ψ =>
        ⟨φQ.comp (e.symm.toLinearMap.comp (Submodule.projectionOnto _ _ hC)) +
            ψ.comp (Submodule.projectionOnto _ _ hC.symm), by
          apply LinearMap.ext; intro x
          change φQ (e.symm (Submodule.projectionOnto _ _ hC (incl x))) +
            ψ (Submodule.projectionOnto _ _ hC.symm (incl x)) = φQ x
          have hmem : incl x ∈ LinearMap.range incl := LinearMap.mem_range_self incl x
          have hp : Submodule.projectionOnto _ _ hC (incl x) = e x :=
            (Submodule.projectionOnto_apply_of_mem_left hC hmem).trans
              (Subtype.ext (LinearEquiv.ofInjective_apply (f := incl) (h := hinj) x).symm)
          have hz : Submodule.projectionOnto _ _ hC.symm (incl x) = 0 :=
            (Submodule.projectionOnto_apply_eq_zero_iff hC.symm).2 hmem
          rw [hp, hz, map_zero, add_zero, e.symm_apply_apply]⟩
      left_inv := fun φ => by
        apply Subtype.ext; apply LinearMap.ext; intro v
        have hv : v ∈ LinearMap.range incl ⊔ C := hC.sup_eq_top ▸ Submodule.mem_top
        obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hv
        obtain ⟨x, rfl⟩ := ha
        change (φQ (e.symm (Submodule.projectionOnto _ _ hC (incl x + c))) +
          φ.1 (C.subtype (Submodule.projectionOnto _ _ hC.symm (incl x + c)))) =
          φ.1 (incl x + c)
        rw [map_add, map_add, map_add, map_add, map_add, map_add]
        have hmem : incl x ∈ LinearMap.range incl := LinearMap.mem_range_self incl x
        have hp1 : Submodule.projectionOnto _ _ hC (incl x) = e x :=
          (Submodule.projectionOnto_apply_of_mem_left hC hmem).trans
            (Subtype.ext (LinearEquiv.ofInjective_apply (f := incl) (h := hinj) x).symm)
        have hp2 : Submodule.projectionOnto _ _ hC c = 0 :=
          (Submodule.projectionOnto_apply_eq_zero_iff hC).2 hc
        have hp3 : Submodule.projectionOnto _ _ hC.symm (incl x) = 0 :=
          (Submodule.projectionOnto_apply_eq_zero_iff hC.symm).2 hmem
        have hp4 : Submodule.projectionOnto _ _ hC.symm c = ⟨c, hc⟩ :=
          Submodule.projectionOnto_apply_of_mem_left hC.symm hc
        rw [hp1, hp2, hp3, hp4, e.symm_apply_apply, map_zero, map_zero, map_zero, map_zero,
          add_zero, zero_add]
        have hφx : φQ x = φ.1 (incl x) := (congrArg (fun f => f x) φ.2).symm
        rw [hφx, Submodule.coe_subtype, ← map_add]
      right_inv := fun ψ => by
        apply LinearMap.ext; intro c
        change φQ (e.symm (Submodule.projectionOnto _ _ hC (c : L₀))) +
          ψ (Submodule.projectionOnto _ _ hC.symm (c : L₀)) = ψ c
        rw [Submodule.projectionOnto_apply_right hC c,
          Submodule.projectionOnto_apply_left hC.symm c,
          map_zero, map_zero, zero_add] }
  rw [← Fintype.card_subtype, Fintype.card_congr extEquiv,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Module.finrank_linearMap, hC_rk, mul_comm]

/-- Relative version of Claim C.1 inside `Zoom_Q`: given `Q` with `Disjoint Q H` and
`Q₀ = (Q ⊔ H) ⊓ W`, every `L₀ ∈ G(W, ℓ)` containing `Q₀` has the exact same number
`2 ^ (r * (ℓ - q))` of preimages `L ∈ G(𝔽₂ⁿ, ℓ)` satisfying `Q ≤ L`, `Disjoint L H`, and
`(L ⊔ H) ⊓ W = L₀`. -/
private theorem card_preimage_proj_zoom {n r q ℓ : ℕ}
    {H W : Submodule (ZMod 2) (F2Vec n)} (hHW : IsCompl H W)
    (hr : Module.finrank (ZMod 2) H = r)
    (Q : GrassmannVertex (ZMod 2) (F2Vec n) q) (hQdisj : Disjoint Q.1 H)
    (_hqℓ : q ≤ ℓ)
    (L₀ : GrassmannVertex (ZMod 2) W ℓ) (hQ₀L₀ : projToCompl H W Q.1 ≤ L₀.1)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec n) ℓ)]
    [DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
      Q.1 ≤ L.1 ∧ Disjoint L.1 H ∧ projToCompl H W L.1 = L₀.1] :
    (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
      Q.1 ≤ L.1 ∧ Disjoint L.1 H ∧ projToCompl H W L.1 = L₀.1).card = 2 ^ (r * (ℓ - q)) := by
  classical
  -- Under `graphEquivProjFiber hHW L₀`, `L = graph(φ)` contains `Q` iff `φ` extends the unique
  -- linear map `φ_Q : Q₀ →ₗ H` whose graph is `Q`! The affine space of extensions has size
  -- `2^(r(ℓ-q))`.
  have hQ₀_rk : Module.finrank (ZMod 2) (projToCompl H W Q.1) = q := by
    have hsup_eq : (Q.1 ⊔ H) ⊔ W = ⊤ := by
      rw [sup_assoc, hHW.sup_eq_top, sup_top_eq]
    have hmod1 := Submodule.finrank_sup_add_finrank_inf_eq Q.1 H
    rw [hQdisj.eq_bot, finrank_bot, add_zero, Q.2, hr] at hmod1
    have hmod2 := Submodule.finrank_sup_add_finrank_inf_eq (Q.1 ⊔ H) W
    have hr_le : r ≤ n := by
      rw [← hr]
      exact (Submodule.finrank_le H).trans (by rw [Module.finrank_fin_fun])
    have hW_rk : Module.finrank (ZMod 2) W = n - r := by
      have := Submodule.finrank_sup_add_finrank_inf_eq H W
      rw [hHW.sup_eq_top, hHW.disjoint.eq_bot, finrank_top, finrank_bot, add_zero, hr,
        Module.finrank_fin_fun] at this
      omega
    rw [hsup_eq, finrank_top, hmod1, hW_rk, Module.finrank_fin_fun] at hmod2
    have hmap : (projToCompl H W Q.1).map W.subtype = (Q.1 ⊔ H) ⊓ W :=
      Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact inf_le_right)
    rw [← finrank_map_of_injective (Submodule.injective_subtype W), hmap]
    omega
  let Q₀ : GrassmannVertex (ZMod 2) W q := ⟨projToCompl H W Q.1, hQ₀_rk⟩
  let φQ : Q₀.1 →ₗ[ZMod 2] H := (graphEquivProjFiber hHW Q₀).symm ⟨Q, hQdisj, rfl⟩
  let incl : Q₀.1 →ₗ[ZMod 2] L₀.1 := Submodule.inclusion hQ₀L₀
  have hiff (φ : L₀.1 →ₗ[ZMod 2] H) :
      Q.1 ≤ (graphEquivProjFiber hHW L₀ φ).1.1 ↔ φ.comp incl = φQ :=
    graphEquivProjFiber_le_iff hHW Q hQdisj Q₀ rfl L₀ hQ₀L₀ φ
  have : Finite (L₀.1 →ₗ[ZMod 2] H) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have _ : Fintype (L₀.1 →ₗ[ZMod 2] H) := Fintype.ofFinite (L₀.1 →ₗ[ZMod 2] H)
  have hcard_bij :
      (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
        Q.1 ≤ L.1 ∧ Disjoint L.1 H ∧ projToCompl H W L.1 = L₀.1).card =
      (Finset.univ.filter fun φ : L₀.1 →ₗ[ZMod 2] H => φ.comp incl = φQ).card := by
    refine Finset.card_bij
      (fun L hL => (graphEquivProjFiber hHW L₀).symm
        ⟨L, (Finset.mem_filter.1 hL).2.2.1, (Finset.mem_filter.1 hL).2.2.2⟩)
      (fun L hL => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
        rw [← hiff]
        have heq := (graphEquivProjFiber hHW L₀).apply_symm_apply ⟨L, hL.2.1, hL.2.2⟩
        rw [heq]; exact hL.1)
      (fun L₁ hL₁ L₂ hL₂ h => by
        have := (graphEquivProjFiber hHW L₀).symm.injective h
        exact congrArg Subtype.val this)
      (fun φ hφ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
        let L := graphEquivProjFiber hHW L₀ φ
        refine ⟨L.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hiff φ).2 hφ, L.2.1, L.2.2⟩, ?_⟩
        exact (graphEquivProjFiber hHW L₀).symm_apply_apply φ)
  rw [hcard_bij]
  trans 2 ^ (Module.finrank (ZMod 2) H *
      (Module.finrank (ZMod 2) L₀.1 - Module.finrank (ZMod 2) Q₀.1))
  · convert card_linearMap_restrict_eq hQ₀L₀ φQ
  · rw [hr, L₀.2, Q₀.2]

/-- Helper for Section C.1: pulling back a good zoomed `q`-subspace from `W ≅ 𝔽₂^{n-r}` to `𝔽₂ⁿ`
with a global functional respecting the side condition `sc`, losing at most a factor `1 / 2`. -/
private theorem pull_good_zoom_with_side {n r q ℓ : ℕ} (hqℓ : q ≤ ℓ)
    (hr : 3 * r ≤ n) (hn_ℓ : 3 * (ℓ + 3) ≤ n) {C : ℝ} (hC0 : 0 < C)
    (sc : SideCondition n r) (W : Submodule (ZMod 2) (F2Vec n))
    (hHW : IsCompl sc.subspace W) (hr_rk : Module.finrank (ZMod 2) sc.subspace = r)
    (hW_rk : Module.finrank (ZMod 2) W = n - r)
    (eW : W ≃ₗ[ZMod 2] F2Vec (n - r))
    (S : Finset (SideGrassmannVertex n r ℓ sc))
    (F : (U : SideGrassmannVertex n r ℓ sc) → Finset (U.1 →ₗ[ZMod 2] ZMod 2))
    (liftSide : GrassmannVertex (ZMod 2) (F2Vec (n - r)) ℓ ≃ SideGrassmannVertex n r ℓ sc)
    (hlift_val : ∀ L, (liftSide L).1 = (L.1.map eW.symm.toLinearMap).map W.subtype ⊔ sc.subspace)
    (S' : Finset (GrassmannVertex (ZMod 2) (F2Vec (n - r)) ℓ))
    (F' : (L' : GrassmannVertex (ZMod 2) (F2Vec (n - r)) ℓ) → Finset (L'.1 →ₗ[ZMod 2] ZMod 2))
    (hS'_mem : ∀ L', L' ∈ S' → liftSide L' ∈ S)
    (hF'_mem : ∀ L' (g : F2Vec (n - r) →ₗ[ZMod 2] ZMod 2) (g' : F2Vec n →ₗ[ZMod 2] ZMod 2),
      L' ∈ S' → (∀ w : W, g' (w : F2Vec n) = g (eW w)) →
      GlobalRespectsSideCondition sc g' →
      g.domRestrict L'.1 ∈ F' L' → g'.domRestrict (liftSide L').1 ∈ F (liftSide L'))
    (Q : GrassmannVertex (ZMod 2) (F2Vec n) q) (hQdisj : Disjoint Q.1 sc.subspace)
    (hQgood : ∃ g : F2Vec (n - r) →ₗ[ZMod 2] ZMod 2,
      C ≤ zoomAgreement ((projToCompl sc.subspace W Q.1).map eW.toLinearMap) S' F' g) :
    ∃ g' : F2Vec n →ₗ[ZMod 2] ZMod 2,
      GlobalRespectsSideCondition sc g' ∧ C / 2 ≤ sideZoomAgreement sc Q.1 S F g' := by
  classical
  set H := sc.subspace
  obtain ⟨g, hg⟩ := hQgood
  -- Unique extension `g' : F2Vec n →ₗ ZMod 2` equal to `g ∘ eW` on `W` and respecting `sc` on `H`.
  let bH : Module.Basis (Fin r) (ZMod 2) H := Module.Basis.span sc.linearIndependent
  let gH : H →ₗ[ZMod 2] ZMod 2 := bH.constr (ZMod 2) sc.vals
  have hgH (i : Fin r) : gH ⟨sc.vecs i, Submodule.subset_span ⟨i, rfl⟩⟩ = sc.vals i := by
    have hbi : bH i = ⟨sc.vecs i, Submodule.subset_span ⟨i, rfl⟩⟩ :=
      Module.Basis.span_apply sc.linearIndependent i
    rw [← hbi, Module.Basis.constr_basis]
  let g' : F2Vec n →ₗ[ZMod 2] ZMod 2 :=
    gH.comp (Submodule.projectionOnto H W hHW) +
    (g.comp eW.toLinearMap).comp (Submodule.projectionOnto W H hHW.symm)
  have hg'_sc : GlobalRespectsSideCondition sc g' := fun i => by
    have hiH : sc.vecs i ∈ H := Submodule.subset_span ⟨i, rfl⟩
    simp only [g', LinearMap.add_apply, LinearMap.comp_apply]
    have h1 : Submodule.projectionOnto H W hHW (sc.vecs i) = ⟨sc.vecs i, hiH⟩ :=
      Submodule.projectionOnto_apply_of_mem_left hHW hiH
    have h2 : Submodule.projectionOnto W H hHW.symm (sc.vecs i) = 0 :=
      Submodule.projectionOnto_apply_right hHW.symm ⟨sc.vecs i, hiH⟩
    rw [h1, h2, map_zero, map_zero, add_zero, hgH i]
  have hg'_W (w : W) : g' (w : F2Vec n) = g (eW w) := by
    simp only [g', LinearMap.add_apply, LinearMap.comp_apply]
    have h1 : Submodule.projectionOnto H W hHW (w : F2Vec n) = 0 :=
      Submodule.projectionOnto_apply_right hHW w
    have h2 : Submodule.projectionOnto W H hHW.symm (w : F2Vec n) = w :=
      Submodule.projectionOnto_apply_left hHW.symm w
    rw [h1, h2, map_zero, zero_add]
    rfl
  refine ⟨g', hg'_sc, ?_⟩
  set Q₀ : Submodule (ZMod 2) W := projToCompl H W Q.1
  set Q' : Submodule (ZMod 2) (F2Vec (n - r)) := Q₀.map eW.toLinearMap
  have hQ₀_rk : Module.finrank (ZMod 2) Q₀ = q := by
    have hmod1 := Submodule.finrank_sup_add_finrank_inf_eq Q.1 H
    rw [hQdisj.eq_bot, finrank_bot, add_zero, Q.2, hr_rk] at hmod1
    have hmod2 := Submodule.finrank_sup_add_finrank_inf_eq (Q.1 ⊔ H) W
    have hsup_top : (Q.1 ⊔ H) ⊔ W = ⊤ := by rw [sup_assoc, hHW.sup_eq_top, sup_top_eq]
    rw [hsup_top, finrank_top, hmod1, hW_rk, Module.finrank_fin_fun] at hmod2
    have hmap : Q₀.map W.subtype = (Q.1 ⊔ H) ⊓ W :=
      Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact inf_le_right)
    rw [← finrank_map_of_injective (Submodule.injective_subtype W), hmap]
    omega
  have hQ'_rk : Module.finrank (ZMod 2) Q' = q := by
    rw [finrank_map_of_injective eW.injective, hQ₀_rk]
  let GoodL' := Finset.univ.filter fun L' : GrassmannVertex (ZMod 2) (F2Vec (n - r)) ℓ =>
    Q' ≤ L'.1 ∧ L' ∈ S' ∧ g.domRestrict L'.1 ∈ F' L'
  let AllL' := Finset.univ.filter fun L' : GrassmannVertex (ZMod 2) (F2Vec (n - r)) ℓ => Q' ≤ L'.1
  let GoodL := Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
    Q.1 ≤ L.1 ∧ ∃ (U : SideGrassmannVertex n r ℓ sc),
      U.1 = L.1 ⊔ H ∧ U ∈ S ∧ g'.domRestrict U.1 ∈ F U
  let AllL := Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => Q.1 ≤ L.1
  have hnum_ge : GoodL'.card * 2 ^ (r * (ℓ - q)) ≤ GoodL.card := by
    let fib (L' : GrassmannVertex (ZMod 2) (F2Vec (n - r)) ℓ) :=
      Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
        Q.1 ≤ L.1 ∧ Disjoint L.1 H ∧ projToCompl H W L.1 = L'.1.map eW.symm.toLinearMap
    have hsub : GoodL'.biUnion fib ⊆ GoodL := by
      intro L hL
      obtain ⟨L', hL', hLf⟩ := Finset.mem_biUnion.1 hL
      simp only [GoodL', Finset.mem_filter, Finset.mem_univ, true_and] at hL'
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hLf
      simp only [GoodL, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hLf.1, liftSide L', ?_, hS'_mem L' hL'.2.1,
        hF'_mem L' g g' hL'.2.1 hg'_W hg'_sc hL'.2.2⟩
      have h1 : (L'.1.map eW.symm.toLinearMap).map W.subtype = ((L.1 ⊔ H) ⊓ W) := by
        rw [← hLf.2.2, projToCompl,
          Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact inf_le_right)]
      rw [hlift_val L', h1]
      apply le_antisymm
      · exact sup_le inf_le_left le_sup_right
      · intro x hx
        obtain ⟨h, hhH, w, hwW, rfl⟩ :=
          Submodule.mem_sup.1 (hHW.sup_eq_top ▸ Submodule.mem_top (x := x))
        have hw_in : w ∈ L.1 ⊔ H := by
          have : w = (h + w) - h := by abel
          rw [this]
          exact Submodule.sub_mem _ hx (Submodule.mem_sup_right hhH)
        exact Submodule.add_mem _ (Submodule.mem_sup_right hhH)
          (Submodule.mem_sup_left ⟨hw_in, hwW⟩)
    have hdisj_fib : (GoodL' : Set _).PairwiseDisjoint fib := by
      intro L₁ _ L₂ _ hne
      change Disjoint (fib L₁) (fib L₂)
      rw [Finset.disjoint_left]
      intro L hL₁ hL₂
      have h1 := (Finset.mem_filter.1 hL₁).2.2.2
      have h2 := (Finset.mem_filter.1 hL₂).2.2.2
      apply hne
      apply Subtype.ext
      have hmap := congrArg (fun M => M.map eW.toLinearMap) (h1.symm.trans h2)
      have h1' : L₁.1 = (L₁.1.map eW.symm.toLinearMap).map eW.toLinearMap := by ext x; simp
      have h2' : L₂.1 = (L₂.1.map eW.symm.toLinearMap).map eW.toLinearMap := by ext x; simp
      rw [h1', h2', hmap]
    calc GoodL'.card * 2 ^ (r * (ℓ - q))
        = ∑ L' ∈ GoodL', (fib L').card := by
            rw [← smul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun L' hL' => ?_
            let L₀ : GrassmannVertex (ZMod 2) W ℓ :=
              ⟨L'.1.map eW.symm.toLinearMap, by
                rw [finrank_map_of_injective eW.symm.injective, L'.2]⟩
            have hQ₀L₀ : Q₀ ≤ L₀.1 := by
              intro w hw
              have hw' : eW w ∈ Q' := ⟨w, hw, rfl⟩
              have hwL : eW w ∈ L'.1 := (Finset.mem_filter.1 hL').2.1 hw'
              exact ⟨eW w, hwL, eW.symm_apply_apply w⟩
            exact (card_preimage_proj_zoom hHW hr_rk Q hQdisj hqℓ L₀ hQ₀L₀).symm
      _ = (GoodL'.biUnion fib).card := (Finset.card_biUnion hdisj_fib).symm
      _ ≤ GoodL.card := Finset.card_le_card hsub
  have hall_disj :
      AllL'.card * 2 ^ (r * (ℓ - q)) =
        (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
          Q.1 ≤ L.1 ∧ Disjoint L.1 H).card := by
    let fib (L' : GrassmannVertex (ZMod 2) (F2Vec (n - r)) ℓ) :=
      Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
        Q.1 ≤ L.1 ∧ Disjoint L.1 H ∧ projToCompl H W L.1 = L'.1.map eW.symm.toLinearMap
    have hunion :
        AllL'.biUnion fib =
          Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
            Q.1 ≤ L.1 ∧ Disjoint L.1 H := by
      ext L
      simp only [Finset.mem_biUnion, AllL', fib, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨hQL, hLdisj⟩
        have hL₀_rk : Module.finrank (ZMod 2) (projToCompl H W L.1) = ℓ := by
          have hmod1 := Submodule.finrank_sup_add_finrank_inf_eq L.1 H
          rw [hLdisj.eq_bot, finrank_bot, add_zero, L.2, hr_rk] at hmod1
          have hmod2 := Submodule.finrank_sup_add_finrank_inf_eq (L.1 ⊔ H) W
          have hsup_top : (L.1 ⊔ H) ⊔ W = ⊤ := by rw [sup_assoc, hHW.sup_eq_top, sup_top_eq]
          rw [hsup_top, finrank_top, hmod1, hW_rk, Module.finrank_fin_fun] at hmod2
          have hmap : (projToCompl H W L.1).map W.subtype = (L.1 ⊔ H) ⊓ W :=
            Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact inf_le_right)
          rw [← finrank_map_of_injective (Submodule.injective_subtype W), hmap]
          omega
        let L' : GrassmannVertex (ZMod 2) (F2Vec (n - r)) ℓ :=
          ⟨(projToCompl H W L.1).map eW.toLinearMap, by
            rw [finrank_map_of_injective eW.injective, hL₀_rk]⟩
        refine ⟨L', ?_, hQL, hLdisj, ?_⟩
        · exact Submodule.map_mono
            (Submodule.comap_mono (inf_le_inf_right W (sup_le_sup_right hQL H)))
        · ext w; simp [L']
    have hdisj_fib : (AllL' : Set _).PairwiseDisjoint fib := by
      intro L₁ _ L₂ _ hne
      change Disjoint (fib L₁) (fib L₂)
      rw [Finset.disjoint_left]
      intro L hL₁ hL₂
      have h1 := (Finset.mem_filter.1 hL₁).2.2.2
      have h2 := (Finset.mem_filter.1 hL₂).2.2.2
      apply hne; apply Subtype.ext
      have hmap := congrArg (fun M => M.map eW.toLinearMap) (h1.symm.trans h2)
      have h1' : L₁.1 = (L₁.1.map eW.symm.toLinearMap).map eW.toLinearMap := by ext x; simp
      have h2' : L₂.1 = (L₂.1.map eW.symm.toLinearMap).map eW.toLinearMap := by ext x; simp
      rw [h1', h2', hmap]
    rw [← hunion, Finset.card_biUnion hdisj_fib]
    calc AllL'.card * 2 ^ (r * (ℓ - q))
        = ∑ _L' ∈ AllL', 2 ^ (r * (ℓ - q)) := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ L' ∈ AllL', (fib L').card := by
            refine Finset.sum_congr rfl fun L' hL' => ?_
            let L₀ : GrassmannVertex (ZMod 2) W ℓ :=
              ⟨L'.1.map eW.symm.toLinearMap, by
                rw [finrank_map_of_injective eW.symm.injective, L'.2]⟩
            have hQ₀L₀ : Q₀ ≤ L₀.1 := by
              intro w hw
              exact ⟨eW w, (Finset.mem_filter.1 hL').2 ⟨w, hw, rfl⟩, eW.symm_apply_apply w⟩
            exact (card_preimage_proj_zoom hHW hr_rk Q hQdisj hqℓ L₀ hQ₀L₀).symm
  have hdisj_ratio : (1 / 2 : ℝ) * (AllL.card : ℝ) ≤
      ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
        Q.1 ≤ L.1 ∧ Disjoint L.1 H).card : ℝ) := by
    have hquot_rk : Module.finrank (ZMod 2) (F2Vec n ⧸ Q.1) = n - q := by
      have := Submodule.finrank_quotient_add_finrank Q.1
      rw [Module.finrank_fin_fun, Q.2] at this; omega
    let eQ : (F2Vec n ⧸ Q.1) ≃ₗ[ZMod 2] F2Vec (n - q) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [hquot_rk, Module.finrank_fin_fun])
    let Hbar : Submodule (ZMod 2) (F2Vec (n - q)) := (H.map Q.1.mkQ).map eQ.toLinearMap
    have hHbar_rk : Module.finrank (ZMod 2) Hbar = r := by
      rw [finrank_map_of_injective eQ.injective]
      have hinj : Function.Injective (Q.1.mkQ.domRestrict H) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro ⟨x, hxH⟩ hx
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero] at hx
        exact Subtype.ext ((Submodule.mem_bot _).1 (hQdisj.le_bot ⟨hx, hxH⟩))
      have hrg : LinearMap.range (Q.1.mkQ.domRestrict H) = H.map Q.1.mkQ := by
        ext y; simp [Submodule.mem_map]
      rw [← hrg, LinearMap.finrank_range_of_inj hinj, hr_rk]
    have hdens_bar := density_disjoint_grassmann_ge Hbar hHbar_rk (by omega : ℓ - q ≤ n - q)
    have hpow_le : (2 : ℝ) ^ ((r : ℤ) + ((ℓ - q : ℕ) : ℤ) - ((n - q : ℕ) : ℤ)) ≤ 1 / 2 := by
      have hexp : (r : ℤ) + ((ℓ - q : ℕ) : ℤ) - ((n - q : ℕ) : ℤ) ≤ -1 := by omega
      calc (2 : ℝ) ^ ((r : ℤ) + ((ℓ - q : ℕ) : ℤ) - ((n - q : ℕ) : ℤ))
          ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hexp
        _ = 1 / 2 := by norm_num
    have hhalf : (1 / 2 : ℝ) ≤ density (Finset.univ.filter fun
        M : GrassmannVertex (ZMod 2) (F2Vec (n - q)) (ℓ - q) => Disjoint M.1 Hbar) := by linarith
    let toBar : GrassmannVertex (ZMod 2) (F2Vec n ⧸ Q.1) (ℓ - q) ≃
        GrassmannVertex (ZMod 2) (F2Vec (n - q)) (ℓ - q) :=
      { toFun := fun M => ⟨M.1.map eQ.toLinearMap, by
          rw [finrank_map_of_injective eQ.injective, M.2]⟩
        invFun := fun M => ⟨M.1.map eQ.symm.toLinearMap, by
          rw [finrank_map_of_injective eQ.symm.injective, M.2]⟩
        left_inv := fun M => by ext x; simp
        right_inv := fun M => by ext x; simp }
    have hAllL_card :
        AllL.card = Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (n - q)) (ℓ - q)) := by
      rw [card_zoomSet Q.1 Q.2 hqℓ, Fintype.card_congr toBar]
    have hDisj_card :
        (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
          Q.1 ≤ L.1 ∧ Disjoint L.1 H).card =
        (Finset.univ.filter fun M : GrassmannVertex (ZMod 2) (F2Vec (n - q)) (ℓ - q) =>
          Disjoint M.1 Hbar).card := by
      let φ : {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ // Q.1 ≤ L.1} ≃
          GrassmannVertex (ZMod 2) (F2Vec (n - q)) (ℓ - q) :=
        { toFun := fun L =>
            ⟨(L.1.1.map Q.1.mkQ).map eQ.toLinearMap, by
              rw [finrank_map_of_injective eQ.injective]
              have hker : LinearMap.ker (Q.1.mkQ.domRestrict L.1.1) =
                  Q.1.comap L.1.1.subtype := by
                ext x; simp [Submodule.mem_comap]
              have hrange : LinearMap.range (Q.1.mkQ.domRestrict L.1.1) = L.1.1.map Q.1.mkQ := by
                ext y; simp [Submodule.mem_map]
              have hker_rk : Module.finrank (ZMod 2) (Q.1.comap L.1.1.subtype) = q := by
                have heq : (Q.1.comap L.1.1.subtype).map L.1.1.subtype = Q.1 :=
                  Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact L.2)
                rw [← finrank_map_of_injective (Submodule.injective_subtype L.1.1), heq, Q.2]
              have hrn := LinearMap.finrank_range_add_finrank_ker (Q.1.mkQ.domRestrict L.1.1)
              rw [hrange, hker, hker_rk, L.1.2] at hrn
              omega⟩
          invFun := fun M =>
            ⟨⟨(M.1.map eQ.symm.toLinearMap).comap Q.1.mkQ, by
              set L_M := (M.1.map eQ.symm.toLinearMap).comap Q.1.mkQ
              have hM0 : Module.finrank (ZMod 2) (M.1.map eQ.symm.toLinearMap) = ℓ - q := by
                rw [finrank_map_of_injective eQ.symm.injective, M.2]
              have hsurj : LinearMap.range (Q.1.mkQ.domRestrict L_M) =
                  M.1.map eQ.symm.toLinearMap := by
                ext y
                simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists]
                constructor
                · rintro ⟨x, hx, rfl⟩; exact hx
                · intro hy
                  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Q.1 y
                  exact ⟨x, hy, rfl⟩
              have hQle : Q.1 ≤ L_M := by
                intro x hx
                rw [Submodule.mem_comap, Submodule.mkQ_apply,
                  (Submodule.Quotient.mk_eq_zero Q.1).2 hx]
                exact Submodule.zero_mem _
              have hker : LinearMap.ker (Q.1.mkQ.domRestrict L_M) = Q.1.comap L_M.subtype := by
                ext x; simp [Submodule.mem_comap]
              have hker_rk : Module.finrank (ZMod 2) (Q.1.comap L_M.subtype) = q := by
                have heq : (Q.1.comap L_M.subtype).map L_M.subtype = Q.1 :=
                  Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hQle)
                rw [← finrank_map_of_injective (Submodule.injective_subtype L_M), heq, Q.2]
              have hrn := LinearMap.finrank_range_add_finrank_ker (Q.1.mkQ.domRestrict L_M)
              rw [hsurj, hker, hker_rk, hM0] at hrn
              omega⟩,
              fun x hx => by
                rw [Submodule.mem_comap, Submodule.mkQ_apply,
                  (Submodule.Quotient.mk_eq_zero Q.1).2 hx]
                exact Submodule.zero_mem _⟩
          left_inv := fun L => by
            apply Subtype.ext; apply Subtype.ext
            ext x
            simp only [Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_coe]
            constructor
            · rintro ⟨_, ⟨z, ⟨x', hx', rfl⟩, rfl⟩, hmk⟩
              have heq : Q.1.mkQ x' = Q.1.mkQ x := by simpa using hmk
              have hdiff : x - x' ∈ Q.1 :=
                (Submodule.Quotient.mk_eq_zero Q.1).1
                  (by rw [← Submodule.mkQ_apply, map_sub, heq, sub_self])
              have : x = x' + (x - x') := by abel
              rw [this]; exact L.1.1.add_mem hx' (L.2 hdiff)
            · intro hx
              exact ⟨eQ (Q.1.mkQ x), ⟨Q.1.mkQ x, ⟨x, hx, rfl⟩, rfl⟩, eQ.symm_apply_apply _⟩
          right_inv := fun M => by
            apply Subtype.ext
            ext y
            simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe]
            constructor
            · rintro ⟨_, ⟨x, ⟨y', hy', hxy⟩, rfl⟩, rfl⟩
              have : eQ (Q.1.mkQ x) = y' := by
                have := congrArg eQ hxy; simpa using this.symm
              exact this ▸ hy'
            · intro hy
              obtain ⟨x, hx⟩ := Submodule.mkQ_surjective Q.1 (eQ.symm y)
              exact ⟨Q.1.mkQ x, ⟨x, ⟨y, hy, hx.symm⟩, rfl⟩, by rw [hx, eQ.apply_symm_apply]⟩ }
      have hiff_disj (L : {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ // Q.1 ≤ L.1}) :
          Disjoint L.1.1 H ↔ Disjoint (φ L).1 Hbar := by
        constructor
        · intro hLdisj
          rw [Submodule.disjoint_def]
          rintro y hy1 hy2
          obtain ⟨z, ⟨x, hxL, rfl⟩, rfl⟩ := hy1
          obtain ⟨z', ⟨h, hhH, rfl⟩, hzz'⟩ := hy2
          have heqQ : Q.1.mkQ x = Q.1.mkQ h := eQ.injective hzz'.symm
          have hdiff : x - h ∈ Q.1 :=
            (Submodule.Quotient.mk_eq_zero Q.1).1
              (by rw [← Submodule.mkQ_apply, map_sub, heqQ, sub_self])
          have hhL : h ∈ L.1.1 := by
            have := L.1.1.sub_mem hxL (L.2 hdiff)
            simpa using this
          have hh0 : h = 0 := (Submodule.mem_bot _).1 (hLdisj.le_bot ⟨hhL, hhH⟩)
          rw [heqQ, hh0, map_zero, map_zero]
        · intro hMdisj
          rw [Submodule.disjoint_def]
          intro x hxL hxH
          have hy1 : eQ (Q.1.mkQ x) ∈ (φ L).1 := ⟨Q.1.mkQ x, ⟨x, hxL, rfl⟩, rfl⟩
          have hy2 : eQ (Q.1.mkQ x) ∈ Hbar := ⟨Q.1.mkQ x, ⟨x, hxH, rfl⟩, rfl⟩
          have hy0 : eQ (Q.1.mkQ x) = 0 := (Submodule.mem_bot _).1 (hMdisj.le_bot ⟨hy1, hy2⟩)
          have hxQ : x ∈ Q.1 :=
            (Submodule.Quotient.mk_eq_zero Q.1).1 (eQ.injective (by simpa using hy0))
          exact (Submodule.mem_bot _).1 (hQdisj.le_bot ⟨hxQ, hxH⟩)
      refine Finset.card_bij (fun L hL => φ ⟨L, (Finset.mem_filter.1 hL).2.1⟩)
        (fun L hL => Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (hiff_disj ⟨L, (Finset.mem_filter.1 hL).2.1⟩).1 (Finset.mem_filter.1 hL).2.2⟩)
        (fun L₁ hL₁ L₂ hL₂ h => congrArg Subtype.val (φ.injective h))
        (fun M hM => by
          let L := φ.symm M
          refine ⟨L.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, L.2,
            (hiff_disj L).2 (by simpa [L] using (Finset.mem_filter.1 hM).2)⟩, by simp [L]⟩)
    rw [density_eq_card_div] at hhalf
    rw [← hAllL_card, ← hDisj_card] at hhalf
    have hpos : (0 : ℝ) < AllL.card := by
      rw [hAllL_card]
      exact Nat.cast_pos.2 (card_grassmannVertex_pos (F := ZMod 2) (V := F2Vec (n - q))
        (by rw [Module.finrank_fin_fun]; omega))
    rwa [le_div_iff₀ hpos] at hhalf
  have hAllL_pos : (0 : ℝ) < AllL.card := by
    have h1 := card_zoomSet Q.1 Q.2 hqℓ
    have h2 : 0 < Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n ⧸ Q.1) (ℓ - q)) := by
      refine card_grassmannVertex_pos ?_
      have := Submodule.finrank_quotient_add_finrank Q.1
      rw [Module.finrank_fin_fun, Q.2] at this; omega
    exact Nat.cast_pos.2 (h1.symm ▸ h2)
  have hAllL'_pos : (0 : ℝ) < AllL'.card := by
    have h1 := card_zoomSet Q' hQ'_rk hqℓ
    have h2 : 0 < Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (n - r) ⧸ Q') (ℓ - q)) := by
      refine card_grassmannVertex_pos ?_
      have := Submodule.finrank_quotient_add_finrank Q'
      rw [Module.finrank_fin_fun, hQ'_rk] at this; omega
    exact Nat.cast_pos.2 (h1.symm ▸ h2)
  have hg_mul : C * (AllL'.card : ℝ) ≤ (GoodL'.card : ℝ) := by
    rw [zoomAgreement_eq_card_div] at hg
    rwa [le_div_iff₀ hAllL'_pos] at hg
  have hnum_real : (GoodL'.card : ℝ) * (2 : ℝ) ^ (r * (ℓ - q)) ≤ (GoodL.card : ℝ) := by
    exact_mod_cast hnum_ge
  have hall_real : (AllL'.card : ℝ) * (2 : ℝ) ^ (r * (ℓ - q)) =
      ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
        Q.1 ≤ L.1 ∧ Disjoint L.1 H).card : ℝ) := by exact_mod_cast hall_disj
  rw [sideZoomAgreement_eq_card_div]
  rw [le_div_iff₀ hAllL_pos]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (r * (ℓ - q)) := by positivity
  calc C / 2 * (AllL.card : ℝ) = C * ((1 / 2 : ℝ) * (AllL.card : ℝ)) := by ring
    _ ≤ C * ((AllL'.card : ℝ) * (2 : ℝ) ^ (r * (ℓ - q))) := by
          rw [hall_real]; exact mul_le_mul_of_nonneg_left hdisj_ratio hC0.le
    _ = (C * (AllL'.card : ℝ)) * (2 : ℝ) ^ (r * (ℓ - q)) := by ring
    _ ≤ (GoodL'.card : ℝ) * (2 : ℝ) ^ (r * (ℓ - q)) :=
          mul_le_mul_of_nonneg_right hg_mul hpow_pos.le
    _ ≤ (GoodL.card : ℝ) := hnum_real

/-- **Section C.1**: `MainHypothesis` (Hypothesis 2.5) implies `SideConditionConjecture`
(Hypothesis 2.12). -/
theorem mainHypothesis_implies_sideConditionHypothesis (hMain : MainHypothesis) :
    SideConditionConjecture := by
  classical
  intro j hj δ hδ
  obtain ⟨q, C, α, hC0, hC1, hα, ℓ₀, hMain_spec⟩ := hMain j hj δ hδ
  refine ⟨q, C / 2, fun ℓ => α ℓ / 2, by linarith, by linarith,
    fun ℓ => ⟨by linarith [(hα ℓ).1], by linarith [(hα ℓ).2]⟩, max ℓ₀ (q + 1), fun ℓ hℓ => ?_⟩
  have hℓ₀ : ℓ₀ ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hqℓ : q ≤ ℓ := by have := le_max_right ℓ₀ (q + 1); omega
  obtain ⟨n₀, hn_spec⟩ := hMain_spec ℓ hℓ₀
  -- Choose `n₁` large enough so that `n - r ≥ 2n/3 ≥ max n₀ (ℓ + 2)` and `2^(r + ℓ - n) ≤ 1/2`.
  refine ⟨max (3 * n₀) (3 * (ℓ + 3)), fun n hn r hr sc S F hSF => ?_⟩
  set H := sc.subspace
  have hr_rk : Module.finrank (ZMod 2) H = r :=
    (finrank_span_eq_card sc.linearIndependent).trans (Fintype.card_fin r)
  obtain ⟨W, hHW⟩ := Submodule.exists_isCompl H
  have hW_rk : Module.finrank (ZMod 2) W = n - r := by
    have := Submodule.finrank_sup_add_finrank_inf_eq H W
    rw [hHW.sup_eq_top, hHW.disjoint.eq_bot, finrank_top, finrank_bot, add_zero, hr_rk,
      Module.finrank_fin_fun] at this
    omega
  have hnr_ge : n₀ ≤ n - r := by
    have h1 : 3 * n₀ ≤ n := le_trans (le_max_left _ _) hn
    omega
  have hn_ℓ : 3 * (ℓ + 3) ≤ n := le_trans (le_max_right _ _) hn
  have hnr_ℓ : ℓ + 2 ≤ n - r := by omega
  have hdim_eq : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) (F2Vec (n - r)) := by
    rw [hW_rk, Module.finrank_fin_fun]
  let eW : W ≃ₗ[ZMod 2] F2Vec (n - r) := LinearEquiv.ofFinrankEq W (F2Vec (n - r)) hdim_eq
  let toW (L : Submodule (ZMod 2) (F2Vec (n - r))) : Submodule (ZMod 2) (F2Vec n) :=
    (L.map eW.symm.toLinearMap).map W.subtype
  have htoW_rk (L : Submodule (ZMod 2) (F2Vec (n - r))) :
      Module.finrank (ZMod 2) (toW L) = Module.finrank (ZMod 2) L := by
    dsimp only [toW]
    rw [finrank_map_of_injective (Submodule.injective_subtype W),
      finrank_map_of_injective eW.symm.injective]
  have htoW_leW (L : Submodule (ZMod 2) (F2Vec (n - r))) : toW L ≤ W := by
    rintro x ⟨y, _, rfl⟩; exact y.2
  have htoW_disj (L : Submodule (ZMod 2) (F2Vec (n - r))) : Disjoint (toW L) H :=
    hHW.disjoint.symm.mono_left (htoW_leW L)
  let liftSide : GrassmannVertex (ZMod 2) (F2Vec (n - r)) ℓ ≃ SideGrassmannVertex n r ℓ sc :=
    { toFun := fun L =>
        ⟨toW L.1 ⊔ H, le_sup_right, by
          have := Submodule.finrank_sup_add_finrank_inf_eq (toW L.1) H
          rw [(htoW_disj L.1).eq_bot, finrank_bot, add_zero, htoW_rk, L.2, hr_rk] at this
          exact this⟩
      invFun := fun U =>
        ⟨(projToCompl H W U.1).map eW.toLinearMap, by
          rw [finrank_map_of_injective eW.injective]
          have hUeq : U.1 ⊔ H = U.1 := sup_eq_left.2 U.2.1
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq U.1 W
          have hsup_top : U.1 ⊔ W = ⊤ := eq_top_iff.2 (hHW.sup_eq_top ▸ sup_le_sup_right U.2.1 W)
          rw [hsup_top, finrank_top, U.2.2, hW_rk, Module.finrank_fin_fun] at hmod
          have hmap : (projToCompl H W U.1).map W.subtype = U.1 ⊓ W := by
            rw [projToCompl, hUeq,
              Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact inf_le_right)]
          rw [← finrank_map_of_injective (Submodule.injective_subtype W), hmap]
          omega⟩
      left_inv := fun L => by
        apply Subtype.ext
        have hproj : projToCompl H W (toW L.1 ⊔ H) = L.1.map eW.symm.toLinearMap := by
          ext ⟨w, hw⟩
          simp only [projToCompl, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_inf,
            hw, and_true, sup_assoc, sup_idem, Submodule.mem_sup, toW, Submodule.mem_map]
          constructor
          · rintro ⟨_, ⟨⟨u, huW⟩, ⟨x, hxL, hxu⟩, rfl⟩, h, hh, hsum⟩
            have hdiff : w - u = h := by rw [← hsum]; abel
            have hmemW : w - u ∈ W := W.sub_mem hw huW
            have h0 : w - u = 0 :=
              (Submodule.mem_bot _).1 (hHW.disjoint.le_bot ⟨hdiff ▸ hh, hmemW⟩)
            have hwu : (⟨w, hw⟩ : W) = ⟨u, huW⟩ := Subtype.ext (sub_eq_zero.1 h0)
            exact hwu ▸ ⟨x, hxL, hxu⟩
          · rintro ⟨x, hxL, hxw⟩
            exact ⟨w, ⟨⟨w, hw⟩, ⟨x, hxL, hxw⟩, rfl⟩, 0, H.zero_mem, add_zero w⟩
        change (projToCompl H W (toW L.1 ⊔ H)).map eW.toLinearMap = L.1
        rw [hproj]
        ext x; simp
      right_inv := fun U => by
        apply Subtype.ext
        have hle : toW ((projToCompl H W U.1).map eW.toLinearMap) ⊔ H ≤ U.1 := by
          refine sup_le ?_ U.2.1
          rintro x ⟨y, ⟨z, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
          change (eW.symm (eW w) : F2Vec n) ∈ U.1
          rw [LinearEquiv.symm_apply_apply]
          rw [projToCompl, sup_eq_left.2 U.2.1] at hw
          exact (Submodule.mem_inf.1 hw).1
        refine Submodule.eq_of_le_of_finrank_eq hle ?_
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq
          (toW ((projToCompl H W U.1).map eW.toLinearMap)) H
        rw [(htoW_disj _).eq_bot, finrank_bot, add_zero, htoW_rk,
          finrank_map_of_injective eW.injective, hr_rk] at hmod
        have hmod2 := Submodule.finrank_sup_add_finrank_inf_eq U.1 W
        have hsup_top : U.1 ⊔ W = ⊤ := eq_top_iff.2 (hHW.sup_eq_top ▸ sup_le_sup_right U.2.1 W)
        rw [hsup_top, finrank_top, U.2.2, hW_rk, Module.finrank_fin_fun] at hmod2
        have hmap : (projToCompl H W U.1).map W.subtype = U.1 ⊓ W := by
          rw [projToCompl, sup_eq_left.2 U.2.1,
            Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact inf_le_right)]
        rw [← finrank_map_of_injective (Submodule.injective_subtype W), hmap] at hmod
        change Module.finrank (ZMod 2) ↥(toW ((projToCompl H W U.1).map eW.toLinearMap) ⊔ H) =
          Module.finrank (ZMod 2) ↥U.1
        rw [hmod, U.2.2]
        omega }
  let S' : Finset (GrassmannVertex (ZMod 2) (F2Vec (n - r)) ℓ) := S.map liftSide.symm.toEmbedding
  let restrictFunc (L : GrassmannVertex (ZMod 2) (F2Vec (n - r)) ℓ)
      (a : (liftSide L).1 →ₗ[ZMod 2] ZMod 2) : L.1 →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => a ⟨(eW.symm x.1 : F2Vec n),
        Submodule.mem_sup_left ⟨eW.symm x.1, ⟨x.1, x.2, rfl⟩, rfl⟩⟩
      map_add' := fun x y => by
        have hpt : (⟨(eW.symm (x + y).1 : F2Vec n),
            Submodule.mem_sup_left ⟨eW.symm (x + y).1, ⟨(x + y).1, (x + y).2, rfl⟩, rfl⟩⟩ :
            (liftSide L).1) =
            ⟨(eW.symm x.1 : F2Vec n), Submodule.mem_sup_left ⟨eW.symm x.1, ⟨x.1, x.2, rfl⟩, rfl⟩⟩ +
            ⟨(eW.symm y.1 : F2Vec n),
              Submodule.mem_sup_left ⟨eW.symm y.1, ⟨y.1, y.2, rfl⟩, rfl⟩⟩ := by
          ext; simp [map_add]
        exact (congrArg a hpt).trans (map_add a _ _)
      map_smul' := fun c x => by
        have hpt : (⟨(eW.symm (c • x).1 : F2Vec n),
            Submodule.mem_sup_left ⟨eW.symm (c • x).1, ⟨(c • x).1, (c • x).2, rfl⟩, rfl⟩⟩ :
            (liftSide L).1) =
            c • ⟨(eW.symm x.1 : F2Vec n),
              Submodule.mem_sup_left ⟨eW.symm x.1, ⟨x.1, x.2, rfl⟩, rfl⟩⟩ := by
          ext; simp [map_smul]
        exact (congrArg a hpt).trans (map_smul a c _) }
  let F' (L : GrassmannVertex (ZMod 2) (F2Vec (n - r)) ℓ) : Finset (L.1 →ₗ[ZMod 2] ZMod 2) :=
    (F (liftSide L)).image (restrictFunc L)
  have hrestrict_inj (L : GrassmannVertex (ZMod 2) (F2Vec (n - r)) ℓ)
      {a₁ a₂ : (liftSide L).1 →ₗ[ZMod 2] ZMod 2}
      (ha₁ : RespectsSideCondition sc (liftSide L).2.1 a₁)
      (ha₂ : RespectsSideCondition sc (liftSide L).2.1 a₂)
      (heq : restrictFunc L a₁ = restrictFunc L a₂) : a₁ = a₂ := by
    ext ⟨v, hv⟩
    obtain ⟨w, hw, h, hh, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨y, ⟨x, hxL, rfl⟩, rfl⟩ := hw
    have hw_eq : a₁ ⟨(eW.symm x : F2Vec n), Submodule.mem_sup_left ⟨eW.symm x, ⟨x, hxL, rfl⟩,
      rfl⟩⟩ =
        a₂ ⟨(eW.symm x : F2Vec n), Submodule.mem_sup_left ⟨eW.symm x, ⟨x, hxL, rfl⟩, rfl⟩⟩ :=
      congrArg (fun φ => φ ⟨x, hxL⟩) heq
    have hh_eq : a₁ ⟨h, (liftSide L).2.1 hh⟩ = a₂ ⟨h, (liftSide L).2.1 hh⟩ := by
      have hh' : h ∈ Submodule.span (ZMod 2) (Set.range sc.vecs) := hh
      rw [Submodule.mem_span_range_iff_exists_fun] at hh'
      obtain ⟨c, rfl⟩ := hh'
      have h1 : (⟨∑ i : Fin r, c i • sc.vecs i, (liftSide L).2.1
          (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,
            rfl⟩))⟩ :
          (liftSide L).1) =
          ∑ i : Fin r, c i • ⟨sc.vecs i, (liftSide L).2.1 (Submodule.subset_span ⟨i, rfl⟩)⟩ := by
        ext; simp
      rw [h1, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, ha₁ i, ha₂ i]
    have hsplit : (⟨(eW.symm x : F2Vec n) + h, hv⟩ : (liftSide L).1) =
        ⟨(eW.symm x : F2Vec n), Submodule.mem_sup_left ⟨eW.symm x, ⟨x, hxL, rfl⟩, rfl⟩⟩ +
        ⟨h, (liftSide L).2.1 hh⟩ := rfl
    change a₁ ⟨(eW.symm x : F2Vec n) + h, hv⟩ = a₂ ⟨(eW.symm x : F2Vec n) + h, hv⟩
    rw [hsplit, map_add, map_add, hw_eq, hh_eq]
  have hS'_mem : ∀ L', L' ∈ S' → liftSide L' ∈ S := by
    intro L' hL'
    obtain ⟨U, hUS, hUL⟩ := Finset.mem_map.1 hL'
    exact (by simpa using (congrArg liftSide hUL).symm : liftSide L' = U) ▸ hUS
  have hJD : IsGrassmannJDAssignment (n - r) ℓ j δ S' F' := by
    refine ⟨?_, ?_, ?_⟩
    · have hdens : density S' = density S := by
        rw [density_eq_card_div, density_eq_card_div]
        dsimp only [S']
        rw [Finset.card_map, Fintype.card_congr liftSide]
      rw [hdens]; exact hSF.1
    · intro L hL
      have hLS := hS'_mem L hL
      dsimp only [F']
      rw [Finset.card_image_of_injOn]
      · exact (hSF.2.1 _ hLS).1
      · intro a₁ ha₁ a₂ ha₂ heq
        exact hrestrict_inj L ((hSF.2.1 _ hLS).2 a₁ ha₁) ((hSF.2.1 _ hLS).2 a₂ ha₂) heq
    · intro L₁ hL₁ L₂ hL₂ hadj
      have hL₁S := hS'_mem L₁ hL₁
      have hL₂S := hS'_mem L₂ hL₂
      have hadj_side : (sideGrassmannGraph n r ℓ sc).Adj (liftSide L₁) (liftSide L₂) := by
        rw [grassmannGraph_adj] at hadj
        have hinf : (toW L₁.1 ⊔ H) ⊓ (toW L₂.1 ⊔ H) = toW (L₁.1 ⊓ L₂.1) ⊔ H := by
          apply le_antisymm
          · rintro v ⟨hv1, hv2⟩
            obtain ⟨w₁, ⟨y₁, ⟨x₁, hx₁, rfl⟩, rfl⟩, h₁, hh₁, rfl⟩ := Submodule.mem_sup.1 hv1
            obtain ⟨w₂, ⟨y₂, ⟨x₂, hx₂, rfl⟩, rfl⟩, h₂, hh₂, hsum⟩ := Submodule.mem_sup.1 hv2
            have hdiff : (eW.symm x₁ : F2Vec n) - (eW.symm x₂ : F2Vec n) = h₂ - h₁ := by
              change (eW.symm x₂ : F2Vec n) + h₂ = (eW.symm x₁ : F2Vec n) + h₁ at hsum
              rw [sub_eq_sub_iff_add_eq_add, ← hsum, add_comm]
            have hmemW : (eW.symm x₁ : F2Vec n) - (eW.symm x₂ : F2Vec n) ∈ W :=
              W.sub_mem (eW.symm x₁).2 (eW.symm x₂).2
            have h0 : (eW.symm x₁ : F2Vec n) - (eW.symm x₂ : F2Vec n) = 0 :=
              (Submodule.mem_bot _).1 (hHW.disjoint.le_bot ⟨hdiff ▸ H.sub_mem hh₂ hh₁, hmemW⟩)
            have hx12 : x₁ = x₂ := eW.symm.injective (Subtype.ext (sub_eq_zero.1 h0))
            exact Submodule.add_mem _
              (Submodule.mem_sup_left ⟨eW.symm x₁, ⟨x₁, ⟨hx₁, hx12 ▸ hx₂⟩, rfl⟩, rfl⟩)
              (Submodule.mem_sup_right hh₁)
          · exact le_inf (sup_le_sup_right (Submodule.map_mono (Submodule.map_mono inf_le_left)) H)
              (sup_le_sup_right (Submodule.map_mono (Submodule.map_mono inf_le_right)) H)
        change Module.finrank (ZMod 2) ↥((toW L₁.1 ⊔ H) ⊓ (toW L₂.1 ⊔ H)) + 1 = ℓ + r
        rw [hinf]
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq (toW (L₁.1 ⊓ L₂.1)) H
        rw [(htoW_disj _).eq_bot, finrank_bot, add_zero, htoW_rk, hr_rk] at hmod
        omega
      obtain ⟨a₁, ha₁, a₂, ha₂, hagree⟩ := hSF.2.2 _ hL₁S _ hL₂S hadj_side
      refine ⟨restrictFunc L₁ a₁, Finset.mem_image_of_mem _ ha₁,
        restrictFunc L₂ a₂, Finset.mem_image_of_mem _ ha₂, fun x hx₁ hx₂ => ?_⟩
      exact hagree (eW.symm x : F2Vec n)
        (Submodule.mem_sup_left ⟨eW.symm x, ⟨x, hx₁, rfl⟩, rfl⟩)
        (Submodule.mem_sup_left ⟨eW.symm x, ⟨x, hx₂, rfl⟩, rfl⟩)
  have hgoodW := hn_spec (n - r) hnr_ge S' F' hJD
  set GoodW := Finset.univ.filter fun Q' : GrassmannVertex (ZMod 2) (F2Vec (n - r)) q =>
    ∃ g : F2Vec (n - r) →ₗ[ZMod 2] ZMod 2, C ≤ zoomAgreement Q'.1 S' F' g
  have hF'_mem : ∀ L' (g : F2Vec (n - r) →ₗ[ZMod 2] ZMod 2) (g' : F2Vec n →ₗ[ZMod 2] ZMod 2),
      L' ∈ S' → (∀ w : W, g' (w : F2Vec n) = g (eW w)) → GlobalRespectsSideCondition sc g' →
      g.domRestrict L'.1 ∈ F' L' → g'.domRestrict (liftSide L').1 ∈ F (liftSide L') := by
    intro L' g g' hL' hg'_W hg'_sc hgF'
    obtain ⟨a, haF, haeq⟩ := Finset.mem_image.1 hgF'
    have ha_sc : RespectsSideCondition sc (liftSide L').2.1 a :=
      (hSF.2.1 _ (hS'_mem L' hL')).2 a haF
    have hg'_res : RespectsSideCondition sc (liftSide L').2.1 (g'.domRestrict (liftSide L').1) :=
      fun i => hg'_sc i
    have hreq : restrictFunc L' (g'.domRestrict (liftSide L').1) = restrictFunc L' a := by
      rw [haeq]
      ext ⟨x, hx⟩
      change g' (eW.symm x : F2Vec n) = g x
      rw [hg'_W (eW.symm x), LinearEquiv.apply_symm_apply]
    exact (hrestrict_inj L' hg'_res ha_sc hreq).symm ▸ haF
  set GoodQ := Finset.univ.filter fun Q : GrassmannVertex (ZMod 2) (F2Vec n) q =>
    ∃ g : F2Vec n →ₗ[ZMod 2] ZMod 2,
      GlobalRespectsSideCondition sc g ∧ C / 2 ≤ sideZoomAgreement sc Q.1 S F g
  set DisjQ := Finset.univ.filter fun Q : GrassmannVertex (ZMod 2) (F2Vec n) q => Disjoint Q.1 H
  let fibQ (Q' : GrassmannVertex (ZMod 2) (F2Vec (n - r)) q) :=
    Finset.univ.filter fun Q : GrassmannVertex (ZMod 2) (F2Vec n) q =>
      Disjoint Q.1 H ∧ projToCompl H W Q.1 = Q'.1.map eW.symm.toLinearMap
  have hfibQ_card (Q' : GrassmannVertex (ZMod 2) (F2Vec (n - r)) q) :
      (fibQ Q').card = 2 ^ (r * q) := by
    let Q₀ : GrassmannVertex (ZMod 2) W q :=
      ⟨Q'.1.map eW.symm.toLinearMap, by
        rw [finrank_map_of_injective eW.symm.injective, Q'.2]⟩
    exact card_preimage_proj_subspace hHW hr_rk Q₀
  have hfibQ_disj :
      (Set.univ : Set (GrassmannVertex (ZMod 2) (F2Vec (n - r)) q)).PairwiseDisjoint fibQ := by
    intro Q₁ _ Q₂ _ hne
    change Disjoint (fibQ Q₁) (fibQ Q₂)
    rw [Finset.disjoint_left]
    intro Q hQ₁ hQ₂
    have h1 := (Finset.mem_filter.1 hQ₁).2.2
    have h2 := (Finset.mem_filter.1 hQ₂).2.2
    apply hne; apply Subtype.ext
    have hmap := congrArg (fun M => M.map eW.toLinearMap) (h1.symm.trans h2)
    have h1' : Q₁.1 = (Q₁.1.map eW.symm.toLinearMap).map eW.toLinearMap := by ext x; simp
    have h2' : Q₂.1 = (Q₂.1.map eW.symm.toLinearMap).map eW.toLinearMap := by ext x; simp
    rw [h1', h2', hmap]
  have hGoodQ_ge : GoodW.card * 2 ^ (r * q) ≤ GoodQ.card := by
    have hsub : GoodW.biUnion fibQ ⊆ GoodQ := by
      intro Q hQ
      obtain ⟨Q', hQ'W, hQf⟩ := Finset.mem_biUnion.1 hQ
      simp only [fibQ, Finset.mem_filter, Finset.mem_univ, true_and] at hQf
      simp only [GoodW, Finset.mem_filter, Finset.mem_univ, true_and] at hQ'W
      have hproj_eq : (projToCompl H W Q.1).map eW.toLinearMap = Q'.1 := by
        rw [hQf.2]; ext x; simp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        pull_good_zoom_with_side hqℓ hr hn_ℓ hC0 sc W hHW hr_rk hW_rk eW S F liftSide
          (fun _ => rfl) S' F' hS'_mem hF'_mem Q hQf.1 (hproj_eq.symm ▸ hQ'W)⟩
    calc GoodW.card * 2 ^ (r * q)
        = ∑ Q' ∈ GoodW, (fibQ Q').card := by
            rw [← smul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_congr rfl fun Q' _ => (hfibQ_card Q').symm
      _ = (GoodW.biUnion fibQ).card :=
            (Finset.card_biUnion
              (fun a _ b _ h => hfibQ_disj (Set.mem_univ a) (Set.mem_univ b) h)).symm
      _ ≤ GoodQ.card := Finset.card_le_card hsub
  have hDisjQ_eq :
      Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (n - r)) q) * 2 ^ (r * q) = DisjQ.card := by
    have hunion : Finset.univ.biUnion fibQ = DisjQ := by
      ext Q
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fibQ, DisjQ, Finset.mem_filter]
      constructor
      · rintro ⟨_, h1, _⟩; exact h1
      · intro hQdisj
        have hQ₀_rk : Module.finrank (ZMod 2) (projToCompl H W Q.1) = q := by
          have hmod1 := Submodule.finrank_sup_add_finrank_inf_eq Q.1 H
          rw [hQdisj.eq_bot, finrank_bot, add_zero, Q.2, hr_rk] at hmod1
          have hmod2 := Submodule.finrank_sup_add_finrank_inf_eq (Q.1 ⊔ H) W
          have hsup_top : (Q.1 ⊔ H) ⊔ W = ⊤ := by rw [sup_assoc, hHW.sup_eq_top, sup_top_eq]
          rw [hsup_top, finrank_top, hmod1, hW_rk, Module.finrank_fin_fun] at hmod2
          have hmap : (projToCompl H W Q.1).map W.subtype = (Q.1 ⊔ H) ⊓ W :=
            Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact inf_le_right)
          rw [← finrank_map_of_injective (Submodule.injective_subtype W), hmap]
          omega
        refine ⟨⟨(projToCompl H W Q.1).map eW.toLinearMap, by
          rw [finrank_map_of_injective eW.injective, hQ₀_rk]⟩, hQdisj, ?_⟩
        ext w; simp
    rw [← hunion,
      Finset.card_biUnion (fun a _ b _ h => hfibQ_disj (Set.mem_univ a) (Set.mem_univ b) h)]
    calc Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (n - r)) q) * 2 ^ (r * q)
        = ∑ _Q' : GrassmannVertex (ZMod 2) (F2Vec (n - r)) q, 2 ^ (r * q) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = ∑ Q', (fibQ Q').card := Finset.sum_congr rfl fun Q' _ => (hfibQ_card Q').symm
  have hDisjQ_dens : (1 / 2 : ℝ) ≤ density DisjQ := by
    have h1 := density_disjoint_grassmann_ge H hr_rk (by omega : q ≤ n)
    have h2 : (2 : ℝ) ^ ((r + q : ℤ) - (n : ℤ)) ≤ 1 / 2 := by
      calc (2 : ℝ) ^ ((r + q : ℤ) - (n : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 2 := by norm_num
    linarith
  have hQ_tot_pos : (0 : ℝ) < Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) q) :=
    Nat.cast_pos.2 (card_grassmannVertex_pos (F := ZMod 2) (V := F2Vec n)
      (by rw [Module.finrank_fin_fun]; omega))
  have hQW_tot_pos : (0 : ℝ) < Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (n - r)) q) :=
    Nat.cast_pos.2 (card_grassmannVertex_pos (F := ZMod 2) (V := F2Vec (n - r))
      (by rw [Module.finrank_fin_fun]; omega))
  rw [setDensity_eq_density_filter] at hgoodW
  rw [setDensity_eq_density_filter]
  rw [density_eq_card_div] at hgoodW hDisjQ_dens ⊢
  rw [le_div_iff₀ hQW_tot_pos] at hgoodW
  rw [le_div_iff₀ hQ_tot_pos] at hDisjQ_dens ⊢
  have hGoodQ_real : (GoodW.card : ℝ) * (2 : ℝ) ^ (r * q) ≤ (GoodQ.card : ℝ) := by
    exact_mod_cast hGoodQ_ge
  have hDisjQ_real :
      (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (n - r)) q) : ℝ) * (2 : ℝ) ^ (r * q) =
        (DisjQ.card : ℝ) := by exact_mod_cast hDisjQ_eq
  calc α ℓ / 2 * (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) q) : ℝ)
      = α ℓ * ((1 / 2 : ℝ) * (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) q) : ℝ)) := by ring
    _ ≤ α ℓ * (DisjQ.card : ℝ) := mul_le_mul_of_nonneg_left hDisjQ_dens (hα ℓ).1.le
    _ = (α ℓ * (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec (n - r)) q) : ℝ)) *
          (2 : ℝ) ^ (r * q) := by
          rw [← hDisjQ_real]; ring
    _ ≤ (GoodW.card : ℝ) * (2 : ℝ) ^ (r * q) :=
          mul_le_mul_of_nonneg_right hgoodW (by positivity)
    _ ≤ (GoodQ.card : ℝ) := hGoodQ_real


end Papers.toc_v021a010
