module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Munch, Elena Xinyi Wang, Carola
   Wenk, "The Kinetic Hourglass Data Structure for Computing the Bottleneck Distance of Dynamic
   Data", arXiv:2505.04048, https://arxiv.org/abs/2505.04048. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04048.Matching

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 0-Dimensional Persistent Homology, Elder Rule, and Box Lemma

This module builds the unconditional 0-dimensional persistent homology engine needed for
Section 4 of Munch, Wang, and Wenk (`arXiv:2505.04048`), proved entirely
under standard Lean axioms:

- Lower-star sublevel graphs `sublevelGraph G f a` and persistent 0th Betti numbers
  `persistentBetti0 G f a b = |im(π₀(G_a) → π₀(G_b))|`,
- Linear-algebraic Box Lemma (`boxMult0_le_of_interleaved`) via `ℚ`-linear `H₀` functoriality,
- The Elder-rule 0-dimensional persistence pairing `dgm0VertexPairs G f ord` on any `f`-sorted
  vertex ordering `ord`, and the resulting finite persistence diagram `dgm0Finite G f`,
- Exact telescoping Box-Counting Theorem (`boxMult0_eq_countBox`) and tie-breaking order
  independence (`dgm0VertexPairs_map_perm`).
-/

public section

namespace Papers.arxiv_2505_04048

open SimpleGraph

/-! ## Sublevel Subgraphs and Persistent 0th Betti Numbers -/

/-- The sublevel vertex set `{v ∈ V | f v ≤ a}`. -/
def sublevelVerts {V : Type*} (f : V → ℝ) (a : ℝ) : Set V :=
  {v | f v ≤ a}

/-- The induced sublevel graph `G_a = G[{v | f v ≤ a}]`. -/
def sublevelGraph {V : Type*} (G : SimpleGraph V) (f : V → ℝ) (a : ℝ) :
    SimpleGraph {v : V // f v ≤ a} :=
  G.induce (sublevelVerts f a)

/-- The graph homomorphism `G_a →g G_b` for `a ≤ b`. -/
def sublevelHom {V : Type*} (G : SimpleGraph V) (f : V → ℝ) {a b : ℝ} (hab : a ≤ b) :
    sublevelGraph G f a →g sublevelGraph G f b where
  toFun v := ⟨v.1, v.2.trans hab⟩
  map_rel' h := h

/-- The induced map on connected components `π₀(G_a) → π₀(G_b)` for `a ≤ b`. -/
def sublevelPi0Map {V : Type*} (G : SimpleGraph V) (f : V → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (sublevelGraph G f a).ConnectedComponent → (sublevelGraph G f b).ConnectedComponent :=
  SimpleGraph.ConnectedComponent.map (sublevelHom G f hab)

theorem sublevelPi0Map_mk {V : Type*} (G : SimpleGraph V) (f : V → ℝ) {a b : ℝ} (hab : a ≤ b)
    (u : {v : V // f v ≤ a}) :
    sublevelPi0Map G f hab ((sublevelGraph G f a).connectedComponentMk u) =
      (sublevelGraph G f b).connectedComponentMk ⟨u.1, u.2.trans hab⟩ := by
  rfl

/-- The persistent 0th Betti number `β₀(a, b) = |im(π₀(G_a) → π₀(G_b))|` for `a ≤ b`. -/
noncomputable def persistentBetti0 {V : Type*} (G : SimpleGraph V) (f : V → ℝ)
    (a b : ℝ) (hab : a ≤ b) : ℕ :=
  (Set.range (sublevelPi0Map G f hab)).ncard

/-- The box multiplicity `μ_f((a₁, a₂] × (b₁, b₂])` from persistent 0th Betti numbers. -/
noncomputable def boxMult0 {V : Type*} (G : SimpleGraph V) (f : V → ℝ)
    (a₁ a₂ b₁ b₂ : ℝ) (ha : a₁ ≤ a₂) (hab : a₂ ≤ b₁) (hb : b₁ ≤ b₂) : ℤ :=
  (persistentBetti0 G f a₂ b₁ hab : ℤ) -
  (persistentBetti0 G f a₁ b₁ (ha.trans hab) : ℤ) -
  (persistentBetti0 G f a₂ b₂ (hab.trans hb) : ℤ) +
  (persistentBetti0 G f a₁ b₂ ((ha.trans hab).trans hb) : ℤ)

/-! ## Linear-Algebraic Box Lemma for `H₀` -/

/-- For any map `φ : α → β` between finite types, the `ℚ`-rank of `Finsupp.lmapDomain ℚ ℚ φ`
equals `(Set.range φ).ncard`. -/
private theorem finrank_range_mapDomain_eq_ncard {α β : Type*} [Finite α] [Finite β]
    (φ : α → β) :
    Module.finrank ℚ (LinearMap.range (Finsupp.lmapDomain ℚ ℚ φ)) = (Set.range φ).ncard := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hrange : LinearMap.range (Finsupp.lmapDomain ℚ ℚ φ) =
      Submodule.span ℚ ((fun b : β => Finsupp.single b (1 : ℚ)) '' Set.range φ) := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      rw [Finsupp.lmapDomain_apply]
      rw [← Finsupp.sum_single x]
      rw [Finsupp.mapDomain_sum]
      refine Submodule.sum_mem _ fun a _ => ?_
      dsimp only
      rw [Finsupp.mapDomain_single]
      have hsmul : Finsupp.single (φ a) (x a) = x a • Finsupp.single (φ a) (1 : ℚ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨φ a, ⟨a, rfl⟩, rfl⟩)
    · rw [Submodule.span_le]
      rintro y ⟨b, ⟨a, rfl⟩, rfl⟩
      exact ⟨Finsupp.single a 1, by simp [Finsupp.lmapDomain_apply]⟩
  rw [hrange]
  have hli : LinearIndependent ℚ (fun b : Set.range φ => Finsupp.single (b : β) (1 : ℚ)) := by
    have hall : LinearIndependent ℚ (fun b : β => Finsupp.single b (1 : ℚ)) :=
      Finsupp.linearIndependent_single_one ℚ β
    exact hall.comp (fun b : Set.range φ => (b : β)) Subtype.val_injective
  have himg : ((fun b : β => Finsupp.single b (1 : ℚ)) '' Set.range φ) =
      Set.range (fun b : Set.range φ => Finsupp.single (b : β) (1 : ℚ)) := by
    ext y; simp
  rw [himg, finrank_span_eq_card hli, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- For a linear map `g : C →ₗ[ℚ] D` and a subspace `W ≤ C` of a finite-dimensional `ℚ`-space,
`finrank(W) = finrank(g(W)) + finrank(W ⊓ ker g)`. -/
private theorem finrank_map_add_finrank_inf_ker {C D : Type*}
    [AddCommGroup C] [Module ℚ C] [Module.Finite ℚ C]
    [AddCommGroup D] [Module ℚ D]
    (g : C →ₗ[ℚ] D) (W : Submodule ℚ C) :
    Module.finrank ℚ (W.map g) + Module.finrank ℚ (W ⊓ LinearMap.ker g : Submodule ℚ C) =
      Module.finrank ℚ W := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (g.domRestrict W)
  have hr : LinearMap.range (g.domRestrict W) = W.map g := by
    ext y; simp [Submodule.mem_map]
  have hk_equiv : LinearMap.ker (g.domRestrict W) ≃ₗ[ℚ] (W ⊓ LinearMap.ker g : Submodule ℚ C) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hr, hk_equiv.finrank_eq] at h1
  exact h1

/-- Exact quotient-dimension formula for the alternating sum of ranks of a 4-space sequence
`A → B → C → D`. -/
private theorem box_rank_eq_finrank_quotient {A B C D : Type*}
    [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B]
    [AddCommGroup C] [Module ℚ C] [Module.Finite ℚ C]
    [AddCommGroup D] [Module ℚ D]
    (fAB : A →ₗ[ℚ] B) (fBC : B →ₗ[ℚ] C) (fCD : C →ₗ[ℚ] D) :
    let S : Submodule ℚ C := LinearMap.range fBC ⊓ LinearMap.ker fCD
    let T : Submodule ℚ C := LinearMap.range (fBC.comp fAB) ⊓ LinearMap.ker fCD
    ((Module.finrank ℚ (LinearMap.range fBC) : ℤ) -
      Module.finrank ℚ (LinearMap.range (fBC.comp fAB)) -
      Module.finrank ℚ (LinearMap.range (fCD.comp fBC)) +
      Module.finrank ℚ (LinearMap.range (fCD.comp (fBC.comp fAB)))) =
    (Module.finrank ℚ (S ⧸ T.comap S.subtype) : ℤ) := by
  intro S T
  have hTS : T ≤ S := by
    rintro x ⟨⟨a, rfl⟩, hker⟩
    exact ⟨⟨fAB a, rfl⟩, hker⟩
  have h1 := finrank_map_add_finrank_inf_ker fCD (LinearMap.range fBC)
  have h2 := finrank_map_add_finrank_inf_ker fCD (LinearMap.range (fBC.comp fAB))
  have hm1 : (LinearMap.range fBC).map fCD = LinearMap.range (fCD.comp fBC) :=
    (LinearMap.range_comp fBC fCD).symm
  have hm2 : (LinearMap.range (fBC.comp fAB)).map fCD =
      LinearMap.range (fCD.comp (fBC.comp fAB)) :=
    (LinearMap.range_comp (fBC.comp fAB) fCD).symm
  rw [hm1] at h1
  rw [hm2] at h2
  have hq := Submodule.finrank_quotient_add_finrank (T.comap S.subtype)
  have hcomap_equiv : (T.comap S.subtype : Submodule ℚ S) ≃ₗ[ℚ] T :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hTS y.2⟩, y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hcomap_equiv.finrank_eq] at hq
  have hS : Module.finrank ℚ S =
      Module.finrank ℚ (LinearMap.range fBC ⊓ LinearMap.ker fCD : Submodule ℚ C) := rfl
  have hT : Module.finrank ℚ T =
      Module.finrank ℚ (LinearMap.range (fBC.comp fAB) ⊓ LinearMap.ker fCD : Submodule ℚ C) := rfl
  omega

/-- Linear-algebraic **Box Lemma**: for an interleaved 8-space commutative chain
`W₁ → V₁ → V₂ → W₂ → W₃ → V₃ → V₄ → W₄`, the box multiplicity of `(V₁, V₂; V₃, V₄)` is at most
that of `(W₁, W₂; W₃, W₄)`. -/
private theorem box_lemma_finrank
    {W₁ V₁ V₂ W₂ W₃ V₃ V₄ W₄ : Type*}
    [AddCommGroup W₁] [Module ℚ W₁]
    [AddCommGroup V₁] [Module ℚ V₁]
    [AddCommGroup V₂] [Module ℚ V₂]
    [AddCommGroup W₂] [Module ℚ W₂]
    [AddCommGroup W₃] [Module ℚ W₃] [Module.Finite ℚ W₃]
    [AddCommGroup V₃] [Module ℚ V₃] [Module.Finite ℚ V₃]
    [AddCommGroup V₄] [Module ℚ V₄]
    [AddCommGroup W₄] [Module ℚ W₄]
    (a₁ : W₁ →ₗ[ℚ] V₁) (a₂ : V₁ →ₗ[ℚ] V₂) (a₃ : V₂ →ₗ[ℚ] W₂) (a₄ : W₂ →ₗ[ℚ] W₃)
    (a₅ : W₃ →ₗ[ℚ] V₃) (a₆ : V₃ →ₗ[ℚ] V₄) (a₇ : V₄ →ₗ[ℚ] W₄) :
    ((Module.finrank ℚ (LinearMap.range (a₅.comp (a₄.comp a₃))) : ℤ) -
      Module.finrank ℚ (LinearMap.range ((a₅.comp (a₄.comp a₃)).comp a₂)) -
      Module.finrank ℚ (LinearMap.range (a₆.comp (a₅.comp (a₄.comp a₃)))) +
      Module.finrank ℚ (LinearMap.range (a₆.comp ((a₅.comp (a₄.comp a₃)).comp a₂)))) ≤
    ((Module.finrank ℚ (LinearMap.range a₄) : ℤ) -
      Module.finrank ℚ (LinearMap.range (a₄.comp (a₃.comp (a₂.comp a₁)))) -
      Module.finrank ℚ (LinearMap.range ((a₇.comp (a₆.comp a₅)).comp a₄)) +
      Module.finrank ℚ
        (LinearMap.range ((a₇.comp (a₆.comp a₅)).comp (a₄.comp (a₃.comp (a₂.comp a₁)))))) := by
  let fBC := a₅.comp (a₄.comp a₃)
  let gBC := a₄
  let gAB := a₃.comp (a₂.comp a₁)
  let gCD := a₇.comp (a₆.comp a₅)
  change ((Module.finrank ℚ (LinearMap.range fBC) : ℤ) -
      Module.finrank ℚ (LinearMap.range (fBC.comp a₂)) -
      Module.finrank ℚ (LinearMap.range (a₆.comp fBC)) +
      Module.finrank ℚ (LinearMap.range (a₆.comp (fBC.comp a₂)))) ≤
    ((Module.finrank ℚ (LinearMap.range gBC) : ℤ) -
      Module.finrank ℚ (LinearMap.range (gBC.comp gAB)) -
      Module.finrank ℚ (LinearMap.range (gCD.comp gBC)) +
      Module.finrank ℚ (LinearMap.range (gCD.comp (gBC.comp gAB))))
  rw [box_rank_eq_finrank_quotient a₂ fBC a₆, box_rank_eq_finrank_quotient gAB gBC gCD]
  norm_cast
  let S_f : Submodule ℚ V₃ := LinearMap.range fBC ⊓ LinearMap.ker a₆
  let T_f : Submodule ℚ V₃ := LinearMap.range (fBC.comp a₂) ⊓ LinearMap.ker a₆
  let S_g : Submodule ℚ W₃ := LinearMap.range gBC ⊓ LinearMap.ker gCD
  let T_g : Submodule ℚ W₃ := LinearMap.range (gBC.comp gAB) ⊓ LinearMap.ker gCD
  let P : Submodule ℚ W₃ := S_g ⊓ S_f.comap a₅
  let a₅P : P →ₗ[ℚ] S_f :=
    { toFun := fun y => ⟨a₅ y.1, y.2.2⟩
      map_add' := fun x y => Subtype.ext (map_add a₅ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul a₅ c x.1) }
  let ψ : P →ₗ[ℚ] S_f ⧸ T_f.comap S_f.subtype :=
    (T_f.comap S_f.subtype).mkQ.comp a₅P
  have hψ_surj : Function.Surjective ψ := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    rcases hx with ⟨⟨v, rfl⟩, hxker⟩
    let y : W₃ := a₄ (a₃ v)
    have hySg : y ∈ S_g := by
      refine ⟨⟨a₃ v, rfl⟩, ?_⟩
      change a₇ (a₆ (a₅ (a₄ (a₃ v)))) = 0
      have : a₆ (fBC v) = 0 := hxker
      change a₆ (a₅ (a₄ (a₃ v))) = 0 at this
      rw [this, map_zero]
    have hyP : y ∈ P := ⟨hySg, ⟨⟨v, rfl⟩, hxker⟩⟩
    exact ⟨⟨y, hyP⟩, rfl⟩
  have hker_le : (T_g.comap P.subtype) ≤ LinearMap.ker ψ := by
    intro y hy
    change a₅P y ∈ LinearMap.ker (T_f.comap S_f.subtype).mkQ
    rw [Submodule.ker_mkQ]
    change a₅ y.1 ∈ T_f
    rcases hy with ⟨⟨w, hw⟩, _⟩
    refine ⟨⟨a₁ w, ?_⟩, y.2.2.2⟩
    change a₅ (a₄ (a₃ (a₂ (a₁ w)))) = a₅ y.1
    exact congrArg a₅ hw
  let ψbar : P ⧸ (T_g.comap P.subtype) →ₗ[ℚ] S_f ⧸ (T_f.comap S_f.subtype) :=
    Submodule.liftQ (T_g.comap P.subtype) ψ hker_le
  have hψbar_surj : Function.Surjective ψbar := by
    intro q
    obtain ⟨y, rfl⟩ := hψ_surj q
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  have hle1 : Module.finrank ℚ (S_f ⧸ T_f.comap S_f.subtype) ≤
      Module.finrank ℚ (P ⧸ T_g.comap P.subtype) :=
    LinearMap.finrank_le_finrank_of_surjective hψbar_surj
  have hPSg : P ≤ S_g := inf_le_left
  let incl : P →ₗ[ℚ] S_g ⧸ T_g.comap S_g.subtype :=
    (T_g.comap S_g.subtype).mkQ.comp (Submodule.inclusion hPSg)
  have hincl_ker : T_g.comap P.subtype ≤ LinearMap.ker incl := by
    intro y hy
    change Submodule.inclusion hPSg y ∈ LinearMap.ker (T_g.comap S_g.subtype).mkQ
    rw [Submodule.ker_mkQ]
    exact hy
  let ι : P ⧸ (T_g.comap P.subtype) →ₗ[ℚ] S_g ⧸ (T_g.comap S_g.subtype) :=
    Submodule.liftQ (T_g.comap P.subtype) incl hincl_ker
  have hι_inj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    have hy : Submodule.inclusion hPSg y ∈ LinearMap.ker (T_g.comap S_g.subtype).mkQ := hq
    rw [Submodule.ker_mkQ] at hy
    exact (Submodule.Quotient.mk_eq_zero _).mpr hy
  have hle2 : Module.finrank ℚ (P ⧸ T_g.comap P.subtype) ≤
      Module.finrank ℚ (S_g ⧸ T_g.comap S_g.subtype) :=
    LinearMap.finrank_le_finrank_of_injective hι_inj
  exact hle1.trans hle2

/-- Linear map induced on `ℚ[π₀]` by an inclusion of sublevel graphs. -/
private noncomputable def sublevelLinMap {V : Type*} (G : SimpleGraph V) (f₁ f₂ : V → ℝ)
    (s t : ℝ) (h : ∀ v, f₁ v ≤ s → f₂ v ≤ t) :
    ((sublevelGraph G f₁ s).ConnectedComponent →₀ ℚ) →ₗ[ℚ]
    ((sublevelGraph G f₂ t).ConnectedComponent →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ (SimpleGraph.ConnectedComponent.map
    ⟨fun v => ⟨v.1, h v.1 v.2⟩, fun hrel => hrel⟩)

/-- **Box Lemma for 0-dimensional sublevel filtrations**: if `∀ v, |f v - g v| ≤ ε` (`0 ≤ ε`),
then `boxMult0 G f a₁ a₂ b₁ b₂ ≤ boxMult0 G g (a₁ - ε) (a₂ + ε) (b₁ - ε) (b₂ + ε)` whenever
`a₁ ≤ a₂`, `a₂ + ε ≤ b₁ - ε`, and `b₁ ≤ b₂`. -/
theorem boxMult0_le_of_interleaved {V : Type*} [Finite V] (G : SimpleGraph V)
    {f g : V → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hfg : ∀ v, |f v - g v| ≤ ε)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hab : a₂ + ε ≤ b₁ - ε) (hb : b₁ ≤ b₂) :
    boxMult0 G f a₁ a₂ b₁ b₂ ha (by linarith) hb ≤
      boxMult0 G g (a₁ - ε) (a₂ + ε) (b₁ - ε) (b₂ + ε) (by linarith) hab (by linarith) := by
  have hfg_le : ∀ {s t : ℝ}, s + ε ≤ t → ∀ v, f v ≤ s → g v ≤ t := fun hst v hv => by
    have := (abs_sub_le_iff.mp (hfg v)).2; linarith
  have hgf_le : ∀ {s t : ℝ}, s + ε ≤ t → ∀ v, g v ≤ s → f v ≤ t := fun hst v hv => by
    have := (abs_sub_le_iff.mp (hfg v)).1; linarith
  have hrank_eq : ∀ (hfn : V → ℝ) (s t : ℝ) (hst : s ≤ t)
      (L : ((sublevelGraph G hfn s).ConnectedComponent →₀ ℚ) →ₗ[ℚ]
        ((sublevelGraph G hfn t).ConnectedComponent →₀ ℚ)),
      (∀ u : {v : V // v ∈ sublevelVerts hfn s},
        L (Finsupp.single ((sublevelGraph G hfn s).connectedComponentMk u) 1) =
        Finsupp.single ((sublevelGraph G hfn t).connectedComponentMk ⟨u.1, u.2.trans hst⟩) 1) →
      Module.finrank ℚ (LinearMap.range L) = persistentBetti0 G hfn s t hst := by
    intro hfn s t hst L hL
    have hEq : L = Finsupp.lmapDomain ℚ ℚ (sublevelPi0Map G hfn hst) := by
      refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ u =>
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single]
        exact hL u
    rw [hEq]
    exact finrank_range_mapDomain_eq_ncard _
  have h1 : ∀ v, g v ≤ a₁ - ε → f v ≤ a₁ := hgf_le (by linarith)
  have h2 : ∀ v, f v ≤ a₁ → f v ≤ a₂ := fun _ hv => hv.trans ha
  have h3 : ∀ v, f v ≤ a₂ → g v ≤ a₂ + ε := hfg_le le_rfl
  have h4 : ∀ v, g v ≤ a₂ + ε → g v ≤ b₁ - ε := fun _ hv => hv.trans hab
  have h5 : ∀ v, g v ≤ b₁ - ε → f v ≤ b₁ := hgf_le (by linarith)
  have h6 : ∀ v, f v ≤ b₁ → f v ≤ b₂ := fun _ hv => hv.trans hb
  have h7 : ∀ v, f v ≤ b₂ → g v ≤ b₂ + ε := hfg_le le_rfl
  have hbox := box_lemma_finrank
    (sublevelLinMap G g f (a₁ - ε) a₁ h1) (sublevelLinMap G f f a₁ a₂ h2)
    (sublevelLinMap G f g a₂ (a₂ + ε) h3) (sublevelLinMap G g g (a₂ + ε) (b₁ - ε) h4)
    (sublevelLinMap G g f (b₁ - ε) b₁ h5) (sublevelLinMap G f f b₁ b₂ h6)
    (sublevelLinMap G f g b₂ (b₂ + ε) h7)
  unfold boxMult0
  rw [hrank_eq f a₂ b₁ (by linarith) _ (fun u => by
      simp [LinearMap.comp_apply, sublevelLinMap, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]; rfl),
    hrank_eq f a₁ b₁ (by linarith) _ (fun u => by
      simp [LinearMap.comp_apply, sublevelLinMap, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]; rfl),
    hrank_eq f a₂ b₂ (by linarith) _ (fun u => by
      simp [LinearMap.comp_apply, sublevelLinMap, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]; rfl),
    hrank_eq f a₁ b₂ (by linarith) _ (fun u => by
      simp [LinearMap.comp_apply, sublevelLinMap, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]; rfl),
    hrank_eq g (a₂ + ε) (b₁ - ε) hab _ (fun u => by
      simp [sublevelLinMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]; rfl),
    hrank_eq g (a₁ - ε) (b₁ - ε) (by linarith) _ (fun u => by
      simp [LinearMap.comp_apply, sublevelLinMap, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]; rfl),
    hrank_eq g (a₂ + ε) (b₂ + ε) (by linarith) _ (fun u => by
      simp [LinearMap.comp_apply, sublevelLinMap, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]; rfl),
    hrank_eq g (a₁ - ε) (b₂ + ε) (by linarith) _ (fun u => by
      simp [LinearMap.comp_apply, sublevelLinMap, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]; rfl)] at hbox
  exact hbox

/-! ## Elder Rule 0-Dimensional Persistence Pairing -/

/-- The prefix vertex set `{u | ∃ j < k, ord[j] = u}` of an ordering `ord : List V`. -/
def prefixVerts {V : Type*} (ord : List V) (k : ℕ) : Set V :=
  {u | ∃ j : Fin ord.length, j.1 < k ∧ ord[j] = u}

theorem mem_prefixVerts_iff {V : Type*} (ord : List V) (k : ℕ) (u : V) :
    u ∈ prefixVerts ord k ↔ ∃ j : Fin ord.length, j.1 < k ∧ ord[j] = u := by
  rfl

/-- The induced graph on the first `k` vertices of `ord`. -/
def prefixGraph {V : Type*} (G : SimpleGraph V) (ord : List V) (k : ℕ) :
    SimpleGraph {u : V // u ∈ prefixVerts ord k} :=
  G.induce (prefixVerts ord k)

theorem prefixGraph_adj_iff {V : Type*} (G : SimpleGraph V) (ord : List V) (k : ℕ)
    (u v : {x : V // x ∈ prefixVerts ord k}) :
    (prefixGraph G ord k).Adj u v ↔ G.Adj u.1 v.1 := by
  rfl

/-- Predicate characterizing indices `j < k` whose vertex `ord[j]` belongs to component `c`. -/
private def compBirthPred {V : Type*} {G : SimpleGraph V} {ord : List V} {k : ℕ}
    (c : (prefixGraph G ord k).ConnectedComponent) (j : ℕ) : Prop :=
  ∃ hj : j < ord.length, ∃ hjk : j < k,
    (prefixGraph G ord k).connectedComponentMk ⟨ord[j], ⟨⟨j, hj⟩, hjk, rfl⟩⟩ = c

private theorem compBirthPred_exists {V : Type*} {G : SimpleGraph V} {ord : List V} {k : ℕ}
    (c : (prefixGraph G ord k).ConnectedComponent) : ∃ j, compBirthPred c j := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ u =>
    rcases u.2 with ⟨j, hjk, hju⟩
    refine ⟨j.1, j.2, hjk, ?_⟩
    congr 1
    exact Subtype.ext hju

/-- The index (birth rank in `ord`) of the earliest vertex in a connected component `c` of
`prefixGraph G ord k`. -/
noncomputable def compBirthIdx {V : Type*} {G : SimpleGraph V} {ord : List V} {k : ℕ}
    (c : (prefixGraph G ord k).ConnectedComponent) : ℕ :=
  let _ := Classical.decPred (compBirthPred c)
  Nat.find (compBirthPred_exists c)

/-- A valid sorted vertex ordering of `(V, f)`: every vertex appears once, in nondecreasing order
of `f`. -/
structure SortedVertexOrder {V : Type*} (f : V → ℝ) (ord : List V) : Prop where
  /-- No duplicate vertices. -/
  nodup : ord.Nodup
  /-- Every vertex appears in `ord`. -/
  complete : ∀ v : V, v ∈ ord
  /-- Nondecreasing in `f`. -/
  sorted : ord.Pairwise (fun u v => f u ≤ f v)

/-- Every finite type with a real function admits a `SortedVertexOrder`. -/
theorem exists_sortedVertexOrder {V : Type*} [Finite V] (f : V → ℝ) :
    ∃ ord : List V, SortedVertexOrder f ord := by
  classical
  have := Fintype.ofFinite V
  let l : List V := (Finset.univ : Finset V).toList.mergeSort (fun u v => decide (f u ≤ f v))
  refine ⟨l, ?_, ?_, ?_⟩
  · exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  · intro v
    exact (List.mergeSort_perm _ _).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ v))
  · have hpw := List.pairwise_mergeSort (le := fun u v => decide (f u ≤ f v))
      (by intro a b c h1 h2
          exact decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
      (by intro a b; rcases le_total (f a) (f b) with h | h <;> simp [h])
      (Finset.univ : Finset V).toList
    exact hpw.imp (fun h => of_decide_eq_true h)

/-- `compBirthIdx c < k` and `compBirthIdx c < ord.length` and the vertex at
`compBirthIdx c` belongs to `c`. -/
theorem compBirthIdx_spec {V : Type*} {G : SimpleGraph V} {ord : List V} {k : ℕ}
    (c : (prefixGraph G ord k).ConnectedComponent) :
    ∃ (hj : compBirthIdx c < ord.length) (hjk : compBirthIdx c < k),
      (prefixGraph G ord k).connectedComponentMk
        ⟨ord[compBirthIdx c], (mem_prefixVerts_iff ord k _).mpr ⟨⟨_, hj⟩, hjk, rfl⟩⟩ = c :=
  @Nat.find_spec (compBirthPred c) (Classical.decPred _) (compBirthPred_exists c)

/-- Every vertex `ord[j]` in `c` has `compBirthIdx c ≤ j`. -/
theorem compBirthIdx_le {V : Type*} {G : SimpleGraph V} {ord : List V} {k : ℕ}
    {c : (prefixGraph G ord k).ConnectedComponent} {j : Fin ord.length} (hjk : j.1 < k)
    (hc : (prefixGraph G ord k).connectedComponentMk
      ⟨ord[j], (mem_prefixVerts_iff ord k _).mpr ⟨j, hjk, rfl⟩⟩ = c) :
    compBirthIdx c ≤ j.1 :=
  @Nat.find_min' (compBirthPred c) (Classical.decPred _) (compBirthPred_exists c) j.1
    ⟨j.2, hjk, hc⟩

/-- Distinct components of `prefixGraph G ord k` have distinct `compBirthIdx`. -/
theorem compBirthIdx_injective {V : Type*} {G : SimpleGraph V} {ord : List V} {k : ℕ} :
    Function.Injective (@compBirthIdx V G ord k) := by
  intro c₁ c₂ h
  obtain ⟨hj₁, hjk₁, hc₁⟩ := compBirthIdx_spec c₁
  obtain ⟨hj₂, hjk₂, hc₂⟩ := compBirthIdx_spec c₂
  rw [← hc₁, ← hc₂]
  congr 1
  ext
  simp [h]

/-- The unique birth vertex `ord[compBirthIdx c]` of a component `c` of `prefixGraph G ord k`. -/
noncomputable def compBirthVert {V : Type*} {G : SimpleGraph V} {ord : List V} {k : ℕ}
    (c : (prefixGraph G ord k).ConnectedComponent) : V :=
  ord[compBirthIdx c]'(compBirthIdx_spec c).1

theorem compBirthVert_eq {V : Type*} {G : SimpleGraph V} {ord : List V} {k : ℕ}
    (c : (prefixGraph G ord k).ConnectedComponent) :
    compBirthVert c = ord[compBirthIdx c]'(compBirthIdx_spec c).1 := by
  rfl

/-- The set of connected components of `prefixGraph G ord k` adjacent in `G` to `ord[k]`. -/
def adjPrevComps {V : Type*} (G : SimpleGraph V) (ord : List V) (k : Fin ord.length) :
    Set (prefixGraph G ord k.1).ConnectedComponent :=
  {c | ∃ u : {u : V // u ∈ prefixVerts ord k.1},
    (prefixGraph G ord k.1).connectedComponentMk u = c ∧ G.Adj u.1 ord[k]}

theorem mem_adjPrevComps_iff {V : Type*} (G : SimpleGraph V) (ord : List V)
    (k : Fin ord.length) (c : (prefixGraph G ord k.1).ConnectedComponent) :
    c ∈ adjPrevComps G ord k ↔
      ∃ u : {u : V // u ∈ prefixVerts ord k.1},
        (prefixGraph G ord k.1).connectedComponentMk u = c ∧ G.Adj u.1 ord[k] := by
  rfl

/-- The finite set of connected components of `prefixGraph G ord k` adjacent in `G` to `ord[k]`. -/
private noncomputable def adjPrevCompsFinset {V : Type*} [Finite V] (G : SimpleGraph V)
    (ord : List V) (k : Fin ord.length) : Finset (prefixGraph G ord k.1).ConnectedComponent :=
  let _ := Fintype.ofFinite (prefixGraph G ord k.1).ConnectedComponent
  let _ : DecidablePred (· ∈ adjPrevComps G ord k) := Classical.decPred _
  Finset.univ.filter (· ∈ adjPrevComps G ord k)

private theorem mem_adjPrevCompsFinset {V : Type*} [Finite V] (G : SimpleGraph V) (ord : List V)
    (k : Fin ord.length) (c : (prefixGraph G ord k.1).ConnectedComponent) :
    c ∈ adjPrevCompsFinset G ord k ↔ c ∈ adjPrevComps G ord k := by
  simp [adjPrevCompsFinset]

/-- Elder-rule finite vertex pairs dying at step `k : Fin ord.length`: every component
`c ∈ adjPrevComps G ord k` other than the oldest (minimum `compBirthIdx`) dies at `ord[k]`,
pairing `(compBirthVert c, ord[k])`. -/
noncomputable def elderStepPairs {V : Type*} [Finite V] (G : SimpleGraph V) (ord : List V)
    (k : Fin ord.length) : List (V × V) :=
  let S := adjPrevCompsFinset G ord k
  if hS : S.Nonempty then
    let minIdx := (S.image compBirthIdx).min' (hS.image _)
    ((S.filter fun c => compBirthIdx c ≠ minIdx).toList).map fun c => (compBirthVert c, ord[k])
  else
    []

/-- All Elder-rule vertex pairs `(v_b, v_d)` across all steps `k = 0, ..., n - 1` of `ord`. -/
noncomputable def dgm0AllVertexPairs {V : Type*} [Finite V] (G : SimpleGraph V) (ord : List V) :
    List (V × V) :=
  (List.finRange ord.length).flatMap (elderStepPairs G ord)

/-- Strictly off-diagonal Elder-rule vertex pairs `(v_b, v_d)` with `f v_b < f v_d`. -/
noncomputable def dgm0VertexPairs {V : Type*} [Finite V] (G : SimpleGraph V) (f : V → ℝ)
    (ord : List V) : List (V × V) :=
  let _ : DecidablePred (fun p : V × V => f p.1 < f p.2) := Classical.decPred _
  (dgm0AllVertexPairs G ord).filter (fun p => decide (f p.1 < f p.2))

theorem dgm0VertexPairs_eq_filter {V : Type*} [Finite V] (G : SimpleGraph V) (f : V → ℝ)
    (ord : List V) :
    let _ : DecidablePred (fun p : V × V => f p.1 < f p.2) := Classical.decPred _
    dgm0VertexPairs G f ord =
      (dgm0AllVertexPairs G ord).filter (fun p => decide (f p.1 < f p.2)) := by
  rfl

/-- Canonical finite 0-dimensional persistence diagram `Dgm_0^fin(G, f)` as a list of strictly
off-diagonal points `(b, d) ∈ ℝ × ℝ` with `b < d`. -/
noncomputable def dgm0Finite {V : Type*} [Finite V] (G : SimpleGraph V) (f : V → ℝ) :
    List (ℝ × ℝ) :=
  let ord := (exists_sortedVertexOrder f).choose
  (dgm0VertexPairs G f ord).map (fun p => (f p.1, f p.2))

/-- Every point `(b, d) ∈ dgm0Finite G f` satisfies `b < d`. -/
theorem dgm0Finite_lt {V : Type*} [Finite V] (G : SimpleGraph V) (f : V → ℝ)
    {p : ℝ × ℝ} (hp : p ∈ dgm0Finite G f) : p.1 < p.2 := by
  classical
  simp only [dgm0Finite, dgm0VertexPairs, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
  rcases hp with ⟨q, ⟨_, hlt⟩, rfl⟩
  exact hlt

/-- The `PersistenceDiagram` packaged from `dgm0Finite G f`. -/
noncomputable def dgm0PersistenceDiagram {V : Type*} [Finite V] (G : SimpleGraph V) (f : V → ℝ) :
    PersistenceDiagram where
  points := dgm0Finite G f
  birth_le_death := fun _ hp => le_of_lt (dgm0Finite_lt G f hp)

/-- The points of `dgm0PersistenceDiagram G f` are `dgm0Finite G f`. -/
theorem dgm0PersistenceDiagram_points {V : Type*} [Finite V] (G : SimpleGraph V) (f : V → ℝ) :
    (dgm0PersistenceDiagram G f).points = dgm0Finite G f := by rfl

/-- Adjacency in `sublevelGraph G f a` is inherited from `G`. -/
theorem sublevelGraph_adj_iff {V : Type*} (G : SimpleGraph V) (f : V → ℝ) (a : ℝ)
    (u v : {x : V // f x ≤ a}) :
    (sublevelGraph G f a).Adj u v ↔ G.Adj u.1 v.1 := by exact Iff.rfl

/-- In a sorted vertex order `ord`, `f (ord[i]) ≤ f (ord[j])` whenever `i ≤ j`. -/
theorem sortedVertexOrder_mono {V : Type*} {f : V → ℝ} {ord : List V}
    (hord : SortedVertexOrder f ord) {i j : Fin ord.length} (hij : i.1 ≤ j.1) :
    f ord[i] ≤ f ord[j] := by
  rcases eq_or_lt_of_le hij with heq | hlt
  · have : i = j := Fin.ext heq; rw [this]
  · exact List.pairwise_iff_getElem.mp hord.sorted i.1 j.1 i.2 j.2 hlt

/-- Component inclusion map `π₀(prefixGraph G ord k₁) → π₀(prefixGraph G ord k₂)` for `k₁ ≤ k₂`. -/
private def prefixPi0Incl {V : Type*} (G : SimpleGraph V) (ord : List V) {k₁ k₂ : ℕ}
    (h12 : k₁ ≤ k₂) :
    (prefixGraph G ord k₁).ConnectedComponent → (prefixGraph G ord k₂).ConnectedComponent :=
  SimpleGraph.ConnectedComponent.map
    ⟨fun u => ⟨u.1, by rcases u.2 with ⟨j, hjk, hju⟩; exact ⟨j, lt_of_lt_of_le hjk h12, hju⟩⟩,
      fun h => h⟩

/-- Number of components dying at step `k` whose birth index is `< k_a`. -/
private noncomputable def elderStepBirthLtCount {V : Type*} [Finite V] (G : SimpleGraph V)
    (ord : List V) (k_a : ℕ) (k : Fin ord.length) : ℕ :=
  let S := adjPrevCompsFinset G ord k
  if hS : S.Nonempty then
    (S.filter fun c => compBirthIdx c < k_a ∧
      compBirthIdx c ≠ (S.image compBirthIdx).min' (hS.image _)).card
  else 0

/-- Key telescoping step lemma: adding vertex `ord[k]` reduces the number of connected components
of `prefixGraph G ord k` meeting `prefixVerts ord k_a` (`k_a ≤ k`) by `elderStepBirthLtCount`. -/
private theorem elderStep_telescoping {V : Type*} [Finite V] (G : SimpleGraph V) (ord : List V)
    (hnodup : ord.Nodup) (k_a : ℕ) (k : Fin ord.length) (hka : k_a ≤ k.1) :
    (Set.range (prefixPi0Incl G ord hka)).ncard =
      (Set.range (prefixPi0Incl G ord (Nat.le_succ_of_le hka))).ncard +
        elderStepBirthLtCount G ord k_a k := by
  classical
  have := Fintype.ofFinite (prefixGraph G ord k.1).ConnectedComponent
  have := Fintype.ofFinite (prefixGraph G ord (k.1 + 1)).ConnectedComponent
  let incl_k := prefixPi0Incl G ord hka
  let incl_succ := prefixPi0Incl G ord (Nat.le_succ_of_le hka)
  let step := prefixPi0Incl G ord (Nat.le_succ k.1)
  have hcomp : incl_succ = step ∘ incl_k := by
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ u => rfl
  let S := adjPrevCompsFinset G ord k
  have hmem_range_iff : ∀ c : (prefixGraph G ord k.1).ConnectedComponent,
      c ∈ Set.range incl_k ↔ compBirthIdx c < k_a := by
    intro c
    constructor
    · rintro ⟨c₀, rfl⟩
      induction c₀ using SimpleGraph.ConnectedComponent.ind with
      | _ u =>
        rcases u.2 with ⟨j, hjk, hju⟩
        have hce : (prefixGraph G ord k.1).connectedComponentMk
            ⟨ord[j], ⟨j, lt_of_lt_of_le hjk hka, rfl⟩⟩ =
            incl_k ((prefixGraph G ord k_a).connectedComponentMk u) := by
          congr 1; exact Subtype.ext hju
        exact lt_of_le_of_lt (compBirthIdx_le (lt_of_lt_of_le hjk hka) hce) hjk
    · intro hlt
      obtain ⟨hj, hjk, hc⟩ := compBirthIdx_spec c
      exact ⟨(prefixGraph G ord k_a).connectedComponentMk
        ⟨ord[compBirthIdx c], ⟨⟨_, hj⟩, hlt, rfl⟩⟩, hc⟩
  have hstep_eq : ∀ c₁ c₂ : (prefixGraph G ord k.1).ConnectedComponent,
      step c₁ = step c₂ ↔ c₁ = c₂ ∨ (c₁ ∈ S ∧ c₂ ∈ S) := by
    intro c₁ c₂
    constructor
    · intro heq
      by_cases h12 : c₁ = c₂
      · exact Or.inl h12
      · right
        induction c₁ using SimpleGraph.ConnectedComponent.ind with
        | _ u₁ =>
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ u₂ =>
            have hu₁' : u₁.1 ∈ prefixVerts ord (k.1 + 1) := by
              rcases u₁.2 with ⟨j, hj, hju⟩; exact ⟨j, Nat.lt_succ_of_lt hj, hju⟩
            have hu₂' : u₂.1 ∈ prefixVerts ord (k.1 + 1) := by
              rcases u₂.2 with ⟨j, hj, hju⟩; exact ⟨j, Nat.lt_succ_of_lt hj, hju⟩
            have hreach : (prefixGraph G ord (k.1 + 1)).Reachable ⟨u₁.1, hu₁'⟩ ⟨u₂.1, hu₂'⟩ :=
              SimpleGraph.ConnectedComponent.exact heq
            obtain ⟨w⟩ := hreach
            have hfirst : ∀ {a b : {x : V // x ∈ prefixVerts ord (k.1 + 1)}}
                (p : (prefixGraph G ord (k.1 + 1)).Walk a b)
                (ha : a.1 ∈ prefixVerts ord k.1),
                (∀ x ∈ p.support, x.1 ≠ ord[k]) ∨
                (prefixGraph G ord k.1).connectedComponentMk ⟨a.1, ha⟩ ∈ adjPrevComps G ord k := by
              intro a b p
              induction p with
              | nil =>
                intro ha
                left
                intro x hx
                simp only [Walk.support_nil, List.mem_singleton] at hx
                subst hx
                rcases ha with ⟨j, hjk, hjeq⟩
                intro hEq
                have hjk' : j = k := (List.nodup_iff_injective_getElem.mp hnodup) (hjeq.trans hEq)
                have : j.1 = k.1 := congrArg Fin.val hjk'
                omega
              | @cons a m b hadj rest ih =>
                intro ha
                by_cases hm : m.1 = ord[k]
                · right
                  exact ⟨⟨a.1, ha⟩, rfl, hm ▸ hadj⟩
                · have hm_pref : m.1 ∈ prefixVerts ord k.1 := by
                    rcases m.2 with ⟨j, hj, hjeq⟩
                    have hjne : j.1 ≠ k.1 := fun hEq =>
                      hm (hjeq ▸ (Fin.ext hEq : j = k) ▸ rfl)
                    exact ⟨j, by omega, hjeq⟩
                  have hcm : (prefixGraph G ord k.1).connectedComponentMk ⟨a.1, ha⟩ =
                      (prefixGraph G ord k.1).connectedComponentMk ⟨m.1, hm_pref⟩ :=
                    SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)
                  rcases ih hm_pref with hno | hadj_m
                  · left
                    intro x hx
                    simp only [Walk.support_cons, List.mem_cons] at hx
                    rcases hx with rfl | hmem
                    · rcases ha with ⟨j, hjk, hjeq⟩
                      intro hEq
                      have hjk' : j = k :=
                        (List.nodup_iff_injective_getElem.mp hnodup) (hjeq.trans hEq)
                      have : j.1 = k.1 := congrArg Fin.val hjk'
                      omega
                    · exact hno x hmem
                  · right
                    rwa [hcm]
            have hlift_no : ∀ {a b : {x : V // x ∈ prefixVerts ord (k.1 + 1)}}
                (p : (prefixGraph G ord (k.1 + 1)).Walk a b)
                (ha : a.1 ∈ prefixVerts ord k.1) (hb : b.1 ∈ prefixVerts ord k.1),
                (∀ x ∈ p.support, x.1 ≠ ord[k]) →
                (prefixGraph G ord k.1).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
              intro a b p
              induction p with
              | nil => intro ha hb _; exact SimpleGraph.Reachable.refl _
              | @cons a m b hadj rest ih =>
                intro ha hb hno
                have hm_ne : m.1 ≠ ord[k] := hno m (by simp)
                have hm_pref : m.1 ∈ prefixVerts ord k.1 := by
                  rcases m.2 with ⟨j, hj, hjeq⟩
                  have hjne : j.1 ≠ k.1 := fun hEq =>
                    hm_ne (hjeq ▸ (Fin.ext hEq : j = k) ▸ rfl)
                  exact ⟨j, by omega, hjeq⟩
                have hadj' : (prefixGraph G ord k.1).Adj ⟨a.1, ha⟩ ⟨m.1, hm_pref⟩ := hadj
                exact (SimpleGraph.Adj.reachable hadj').trans
                  (ih hm_pref hb fun x hx => hno x (by simp [hx]))
            have hleft :
                (prefixGraph G ord k.1).connectedComponentMk u₁ ∈ adjPrevComps G ord k := by
              rcases hfirst w u₁.2 with hno | hmem
              · exact absurd (SimpleGraph.ConnectedComponent.sound (hlift_no w u₁.2 u₂.2 hno)) h12
              · exact hmem
            have hright :
                (prefixGraph G ord k.1).connectedComponentMk u₂ ∈ adjPrevComps G ord k := by
              rcases hfirst w.reverse u₂.2 with hno | hmem
              · exact absurd (SimpleGraph.ConnectedComponent.sound
                  (hlift_no w.reverse u₂.2 u₁.2 hno)).symm h12
              · exact hmem
            exact ⟨(mem_adjPrevCompsFinset G ord k _).mpr hleft,
              (mem_adjPrevCompsFinset G ord k _).mpr hright⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · rfl
      · obtain ⟨u₁, hc₁, hadj₁⟩ := (mem_adjPrevCompsFinset G ord k _).mp h1
        obtain ⟨u₂, hc₂, hadj₂⟩ := (mem_adjPrevCompsFinset G ord k _).mp h2
        rw [← hc₁, ← hc₂]
        let vk : {x : V // x ∈ prefixVerts ord (k.1 + 1)} :=
          ⟨ord[k], ⟨k, Nat.lt_succ_self k.1, rfl⟩⟩
        have hu₁' : u₁.1 ∈ prefixVerts ord (k.1 + 1) := by
          rcases u₁.2 with ⟨j, hj, hju⟩; exact ⟨j, Nat.lt_succ_of_lt hj, hju⟩
        have hu₂' : u₂.1 ∈ prefixVerts ord (k.1 + 1) := by
          rcases u₂.2 with ⟨j, hj, hju⟩; exact ⟨j, Nat.lt_succ_of_lt hj, hju⟩
        have h1k : (prefixGraph G ord (k.1 + 1)).Adj ⟨u₁.1, hu₁'⟩ vk := hadj₁
        have h2k : (prefixGraph G ord (k.1 + 1)).Adj vk ⟨u₂.1, hu₂'⟩ := hadj₂.symm
        exact SimpleGraph.ConnectedComponent.sound
          ((SimpleGraph.Adj.reachable h1k).trans (SimpleGraph.Adj.reachable h2k))
  let R : Finset (prefixGraph G ord k.1).ConnectedComponent :=
    Finset.univ.filter (fun c => compBirthIdx c < k_a)
  have hR_card : (Set.range incl_k).ncard = R.card := by
    have heq : Set.range incl_k = (R : Set _) := by
      ext c; simp [R, hmem_range_iff]
    rw [heq, Set.ncard_coe_finset]
  have hR'_card : (Set.range incl_succ).ncard = (R.image step).card := by
    have heq : Set.range incl_succ = ((R.image step) : Set _) := by
      ext d
      rw [hcomp]
      simp only [Set.mem_range, Function.comp_apply, Finset.coe_image, Set.mem_image,
        Finset.mem_coe, R, Finset.mem_filter, Finset.mem_univ, true_and, ← hmem_range_iff]
      constructor
      · rintro ⟨c₀, rfl⟩; exact ⟨incl_k c₀, ⟨c₀, rfl⟩, rfl⟩
      · rintro ⟨c, ⟨c₀, rfl⟩, rfl⟩; exact ⟨c₀, rfl⟩
    rw [heq, Set.ncard_coe_finset]
  change (Set.range incl_k).ncard = (Set.range incl_succ).ncard + elderStepBirthLtCount G ord k_a k
  rw [hR_card, hR'_card]
  have hsplit_R : R.card = (R \ S).card + (R ∩ S).card :=
    (Finset.card_sdiff_add_card_inter R S).symm
  have hdisj_img : Disjoint ((R \ S).image step) ((R ∩ S).image step) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hd1
    obtain ⟨c₂, hc₂, heq⟩ := Finset.mem_image.mp hd2
    rcases (hstep_eq c₁ c₂).mp heq.symm with rfl | ⟨hc₁S, _⟩
    · exact (Finset.mem_sdiff.mp hc₁).2 (Finset.mem_inter.mp hc₂).2
    · exact (Finset.mem_sdiff.mp hc₁).2 hc₁S
  have himg_union : R.image step = (R \ S).image step ∪ (R ∩ S).image step := by
    rw [← Finset.image_union, Finset.sdiff_union_inter]
  have hinj_sdiff : ((R \ S).image step).card = (R \ S).card := by
    refine Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ heq => ?_
    rcases (hstep_eq c₁ c₂).mp heq with rfl | ⟨hc₁S, _⟩
    · rfl
    · exact absurd hc₁S (Finset.mem_sdiff.mp hc₁).2
  rw [hsplit_R, himg_union, Finset.card_union_of_disjoint hdisj_img, hinj_sdiff]
  unfold elderStepBirthLtCount
  change (R \ S).card + (R ∩ S).card =
    (R \ S).card + ((R ∩ S).image step).card +
      if hS : S.Nonempty then
        (S.filter fun c => compBirthIdx c < k_a ∧
          compBirthIdx c ≠ (S.image compBirthIdx).min' (hS.image _)).card
      else 0
  by_cases hS : S.Nonempty
  · simp only [hS, ↓reduceDIte]
    let minIdx := (S.image compBirthIdx).min' (hS.image _)
    by_cases hRS : (R ∩ S).Nonempty
    · obtain ⟨c_star, hc_star⟩ := hRS
      have himg_one : ((R ∩ S).image step).card = 1 := by
        have heq : (R ∩ S).image step = {step c_star} := by
          ext d
          simp only [Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨c, hc, rfl⟩
            exact (hstep_eq c c_star).mpr
              (Or.inr ⟨(Finset.mem_inter.mp hc).2, (Finset.mem_inter.mp hc_star).2⟩)
          · rintro rfl
            exact ⟨c_star, hc_star, rfl⟩
        rw [heq, Finset.card_singleton]
      have hmin_mem : ∃ c₀ ∈ S, compBirthIdx c₀ = minIdx := by
        have hm := Finset.min'_mem (S.image compBirthIdx) (hS.image _)
        exact Finset.mem_image.mp hm
      obtain ⟨c₀, hc₀S, hc₀_min⟩ := hmin_mem
      have hc₀_in_RS : c₀ ∈ R ∩ S := by
        refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hc₀S⟩
        have hle : minIdx ≤ compBirthIdx c_star :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hc_star).2)
        have hlt : compBirthIdx c_star < k_a :=
          (Finset.mem_filter.mp (Finset.mem_inter.mp hc_star).1).2
        omega
      have hfilt_eq : S.filter (fun c => compBirthIdx c < k_a ∧ compBirthIdx c ≠ minIdx) =
          (R ∩ S).erase c₀ := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, R,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hcS, hlt, hne⟩
          exact ⟨fun h => hne (h ▸ hc₀_min), hlt, hcS⟩
        · rintro ⟨hne, hlt, hcS⟩
          exact ⟨hcS, hlt, fun h => hne (compBirthIdx_injective (h.trans hc₀_min.symm))⟩
      rw [himg_one, hfilt_eq, Finset.card_erase_of_mem hc₀_in_RS]
      have hpos : 1 ≤ (R ∩ S).card := Finset.card_pos.mpr ⟨c₀, hc₀_in_RS⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hRS
      have hfilt_empty : S.filter (fun c => compBirthIdx c < k_a ∧
          compBirthIdx c ≠ (S.image compBirthIdx).min' (hS.image _)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro c hcS ⟨hlt, _⟩
        have hc_in : c ∈ R ∩ S :=
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hcS⟩
        rw [hRS] at hc_in
        exact Finset.notMem_empty c hc_in
      rw [hRS, Finset.image_empty, hfilt_empty]
      simp
  · simp only [hS, ↓reduceDIte]
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [hS]

/-- Count of points in a list lying inside the half-open box `(a₁, a₂] × (b₁, b₂]`. -/
noncomputable def countBox (L : List (ℝ × ℝ)) (a₁ a₂ b₁ b₂ : ℝ) : ℕ :=
  let _ : DecidablePred (fun p : ℝ × ℝ => a₁ < p.1 ∧ p.1 ≤ a₂ ∧ b₁ < p.2 ∧ p.2 ≤ b₂) :=
    Classical.decPred _
  (L.filter (fun p => decide (a₁ < p.1 ∧ p.1 ≤ a₂ ∧ b₁ < p.2 ∧ p.2 ≤ b₂))).length

/-- **Fundamental Box-Counting Theorem for 0-Dimensional Persistence**: for any finite graph `G`,
vertex function `f : V → ℝ`, sorted ordering `ord`, and `a₁ ≤ a₂ ≤ b₁ ≤ b₂`, the persistent
Betti box multiplicity `boxMult0 G f a₁ a₂ b₁ b₂` equals the number of Elder-rule points
`(f v_b, f v_d)` in `(a₁, a₂] × (b₁, b₂]`. -/
theorem boxMult0_eq_countBox {V : Type*} [Finite V] (G : SimpleGraph V) (f : V → ℝ)
    {ord : List V} (hord : SortedVertexOrder f ord)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hab : a₂ ≤ b₁) (hb : b₁ ≤ b₂) :
    boxMult0 G f a₁ a₂ b₁ b₂ ha hab hb =
      (countBox ((dgm0VertexPairs G f ord).map fun p => (f p.1, f p.2)) a₁ a₂ b₁ b₂ : ℤ) := by
  classical
  let cut : ℝ → ℕ := fun t =>
    (List.finRange ord.length |>.filter fun j => decide (f ord[j] ≤ t)).length
  have hcut_iff : ∀ (t : ℝ) (j : Fin ord.length), j.1 < cut t ↔ f ord[j] ≤ t := by
    intro t j
    have hdown : ∀ (i l : Fin ord.length), i.1 ≤ l.1 → f ord[l] ≤ t → f ord[i] ≤ t :=
      fun i l hil hl => (sortedVertexOrder_mono hord hil).trans hl
    have hfin_eq : (List.finRange ord.length |>.filter fun i => decide (f ord[i] ≤ t)).length =
        (Finset.univ.filter fun i : Fin ord.length => f ord[i] ≤ t).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext i; simp
    have hle_cut : ∀ (m : ℕ), m ≤ ord.length →
        (∀ i : Fin ord.length, i.1 < m → f ord[i] ≤ t) →
        (∀ i : Fin ord.length, m ≤ i.1 → ¬f ord[i] ≤ t) → m = cut t := by
      intro m hm_le hlt hge
      dsimp only [cut]
      rw [hfin_eq]
      have hset : (Finset.univ.filter fun i : Fin ord.length => f ord[i] ≤ t) =
          Finset.univ.filter fun i : Fin ord.length => i.1 < m := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => by by_contra hge'; exact hge i (not_lt.mp hge') h, hlt i⟩
      rw [hset]
      have hcard : (Finset.univ.filter fun i : Fin ord.length => i.1 < m).card = m := by
        have hbij : Finset.card (Finset.univ.filter fun i : Fin ord.length => i.1 < m) =
            Finset.card (Finset.univ : Finset (Fin m)) := by
          refine Finset.card_bij (fun (i : Fin ord.length) hi =>
            ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
          · intro b _
            exact ⟨⟨b.1, lt_of_lt_of_le b.2 hm_le⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
        rw [hbij, Finset.card_fin]
      exact hcard.symm
    by_cases hex : ∃ i : Fin ord.length, ¬f ord[i] ≤ t
    · let P : ℕ → Prop := fun k => ∃ hk : k < ord.length, ¬f ord[k] ≤ t
      have hP : ∃ k, P k := let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩
      let m := Nat.find hP
      have hm_spec : P m := Nat.find_spec hP
      have hm_lt : ∀ i : Fin ord.length, i.1 < m → f ord[i] ≤ t := by
        intro i hi
        by_contra hnot
        exact Nat.find_min hP hi ⟨i.2, hnot⟩
      have hm_ge : ∀ i : Fin ord.length, m ≤ i.1 → ¬f ord[i] ≤ t := by
        intro i hi hle
        obtain ⟨hm, hnot⟩ := hm_spec
        exact hnot (hdown ⟨m, hm⟩ i hi hle)
      have hcm : m = cut t := hle_cut m (le_of_lt hm_spec.1) hm_lt hm_ge
      rw [← hcm]
      exact ⟨hm_lt j, fun hj => by by_contra hge; exact hm_ge j (not_lt.mp hge) hj⟩
    · push Not at hex
      have hcm : ord.length = cut t := by
        dsimp only [cut]
        rw [hfin_eq]
        have : (Finset.univ.filter fun i : Fin ord.length => f ord[i] ≤ t) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hex i
        rw [this, Finset.card_fin]
      rw [← hcm]
      exact ⟨fun _ => hex j, fun _ => j.2⟩
  have hcut_le : ∀ t, cut t ≤ ord.length := by
    intro t
    dsimp only [cut]
    exact (List.length_filter_le _ _).trans (by simp)
  have hcut_mono : ∀ {s t : ℝ}, s ≤ t → cut s ≤ cut t := by
    intro s t hst
    by_contra hgt
    push Not at hgt
    have hj_lt : cut t < ord.length := lt_of_lt_of_le hgt (hcut_le s)
    let j : Fin ord.length := ⟨cut t, hj_lt⟩
    have h1 : f ord[j] ≤ s := (hcut_iff s j).mp hgt
    have h2 : j.1 < cut t := (hcut_iff t j).mpr (h1.trans hst)
    exact lt_irrefl (cut t) h2
  have hpref_eq_sub : ∀ t : ℝ, prefixVerts ord (cut t) = sublevelVerts f t := by
    intro t
    ext v
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact (hcut_iff t j).mp hj
    · intro hv
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (hord.complete v)
      exact ⟨j, (hcut_iff t j).mpr hv, rfl⟩
  let prefBetti : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → ℕ := fun k₁ k₂ h12 =>
    (Set.range (prefixPi0Incl G ord h12)).ncard
  have hbetti_eq : ∀ {s t : ℝ} (hst : s ≤ t),
      persistentBetti0 G f s t hst = prefBetti (cut s) (cut t) (hcut_mono hst) := by
    intro s t hst
    let e₁ : sublevelGraph G f s ≃g prefixGraph G ord (cut s) :=
      { toFun := fun u => ⟨u.1, (Set.ext_iff.mp (hpref_eq_sub s) u.1).mpr u.2⟩
        invFun := fun u => ⟨u.1, (Set.ext_iff.mp (hpref_eq_sub s) u.1).mp u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    let e₂ : sublevelGraph G f t ≃g prefixGraph G ord (cut t) :=
      { toFun := fun u => ⟨u.1, (Set.ext_iff.mp (hpref_eq_sub t) u.1).mpr u.2⟩
        invFun := fun u => ⟨u.1, (Set.ext_iff.mp (hpref_eq_sub t) u.1).mp u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    let φ := SimpleGraph.ConnectedComponent.map e₂.toHom
    have hφ_inj : Function.Injective φ := by
      intro c₁ c₂ heq
      have h := congrArg (SimpleGraph.ConnectedComponent.map e₂.symm.toHom) heq
      have hid : ∀ c, SimpleGraph.ConnectedComponent.map e₂.symm.toHom (φ c) = c := fun c => by
        induction c using SimpleGraph.ConnectedComponent.ind with
        | _ u => rfl
      rwa [hid, hid] at h
    have himg : φ '' Set.range (sublevelPi0Map G f hst) =
        Set.range (prefixPi0Incl G ord (hcut_mono hst)) := by
      ext d
      constructor
      · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
        refine ⟨SimpleGraph.ConnectedComponent.map e₁.toHom c, ?_⟩
        induction c using SimpleGraph.ConnectedComponent.ind with
        | _ u => rfl
      · rintro ⟨c, rfl⟩
        refine ⟨sublevelPi0Map G f hst (SimpleGraph.ConnectedComponent.map e₁.symm.toHom c),
          ⟨_, rfl⟩, ?_⟩
        induction c using SimpleGraph.ConnectedComponent.ind with
        | _ u => rfl
    unfold persistentBetti0 prefBetti
    rw [← himg, Set.ncard_image_of_injective _ hφ_inj]
  have htelescope : ∀ (k_a k₁ k₂ : ℕ) (ha1 : k_a ≤ k₁) (h12 : k₁ ≤ k₂) (h2n : k₂ ≤ ord.length),
      prefBetti k_a k₁ ha1 = prefBetti k_a k₂ (ha1.trans h12) +
        ((List.finRange ord.length).filter (fun k => decide (k₁ ≤ k.1 ∧ k.1 < k₂))).foldr
          (fun k acc => elderStepBirthLtCount G ord k_a k + acc) 0 := by
    intro k_a k₁ k₂ ha1 h12 h2n
    induction k₂ with
    | zero =>
      have hk1 : k₁ = 0 := Nat.eq_zero_of_le_zero h12
      subst hk1
      have hfilt : ((List.finRange ord.length).filter fun k : Fin ord.length =>
          decide (0 ≤ k.1 ∧ k.1 < 0)) = [] := by
        rw [List.filter_eq_nil_iff]; intro k _; simp
      rw [hfilt]; simp
    | succ m ih =>
      rcases eq_or_lt_of_le h12 with rfl | hlt
      · have hfilt : ((List.finRange ord.length).filter fun k : Fin ord.length =>
            decide (m + 1 ≤ k.1 ∧ k.1 < m + 1)) = [] := by
          rw [List.filter_eq_nil_iff]; intro k _; simp
        rw [hfilt]; simp
      · have hm1 : k₁ ≤ m := Nat.lt_succ_iff.mp hlt
        have hmn : m ≤ ord.length := Nat.le_of_succ_le h2n
        have hih := ih hm1 hmn
        let km : Fin ord.length := ⟨m, h2n⟩
        have hstep := elderStep_telescoping G ord hord.nodup k_a km (ha1.trans hm1)
        have hperm : ((List.finRange ord.length).filter
            (fun k => decide (k₁ ≤ k.1 ∧ k.1 < m + 1))).Perm
            (km :: (List.finRange ord.length).filter
              (fun k => decide (k₁ ≤ k.1 ∧ k.1 < m))) := by
          refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) ?_).mpr ?_
          · rw [List.nodup_cons]
            refine ⟨?_, (List.nodup_finRange _).filter _⟩
            simp [km]
          · intro k
            simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
              List.mem_cons]
            constructor
            · intro ⟨h1, h2⟩
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h2) with heq | hlt'
              · exact Or.inl (Fin.ext heq)
              · exact Or.inr ⟨h1, hlt'⟩
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨hm1, Nat.lt_succ_self m⟩
              · exact ⟨h1, Nat.lt_succ_of_lt h2⟩
        have hfold_perm : ∀ {l₁ l₂ : List (Fin ord.length)}, l₁.Perm l₂ →
            l₁.foldr (fun k acc => elderStepBirthLtCount G ord k_a k + acc) 0 =
            l₂.foldr (fun k acc => elderStepBirthLtCount G ord k_a k + acc) 0 := by
          intro l₁ l₂ hp
          induction hp with
          | nil => rfl
          | cons x _ ihp => simp [ihp]
          | swap x y l => simp; omega
          | trans _ _ ih1 ih2 => exact ih1.trans ih2
        rw [hfold_perm hperm, List.foldr_cons]
        have hstep' : prefBetti k_a m (ha1.trans hm1) =
            prefBetti k_a (m + 1) (ha1.trans h12) + elderStepBirthLtCount G ord k_a km := hstep
        omega
  have hstep_diff : ∀ (k : Fin ord.length),
      cut b₁ ≤ k.1 → k.1 < cut b₂ →
      (elderStepBirthLtCount G ord (cut a₂) k : ℤ) -
        (elderStepBirthLtCount G ord (cut a₁) k : ℤ) =
        ((elderStepPairs G ord k |>.filter fun p =>
          decide (a₁ < f p.1 ∧ f p.1 ≤ a₂)).length : ℤ) := by
    intro k hk1 hk2
    let S := adjPrevCompsFinset G ord k
    unfold elderStepBirthLtCount elderStepPairs
    change ((if hS : S.Nonempty then
        (S.filter fun c => compBirthIdx c < cut a₂ ∧
          compBirthIdx c ≠ (S.image compBirthIdx).min' (hS.image _)).card
      else 0 : ℕ) : ℤ) -
      ((if hS : S.Nonempty then
        (S.filter fun c => compBirthIdx c < cut a₁ ∧
          compBirthIdx c ≠ (S.image compBirthIdx).min' (hS.image _)).card
      else 0 : ℕ) : ℤ) =
      ((((if hS : S.Nonempty then
          ((S.filter fun c =>
            compBirthIdx c ≠ (S.image compBirthIdx).min' (hS.image _)).toList).map
              fun c => (compBirthVert c, ord[k])
        else []).filter fun p => decide (a₁ < f p.1 ∧ f p.1 ≤ a₂)).length : ℕ) : ℤ)
    by_cases hS : S.Nonempty
    · simp only [hS, ↓reduceDIte]
      let minIdx := (S.image compBirthIdx).min' (hS.image _)
      let A₂ := S.filter (fun c => compBirthIdx c < cut a₂ ∧ compBirthIdx c ≠ minIdx)
      let A₁ := S.filter (fun c => compBirthIdx c < cut a₁ ∧ compBirthIdx c ≠ minIdx)
      have hA12 : A₁ ⊆ A₂ := by
        intro c hc
        simp only [A₁, A₂, Finset.mem_filter] at hc ⊢
        exact ⟨hc.1, lt_of_lt_of_le hc.2.1 (hcut_mono ha), hc.2.2⟩
      have hsdiff : (A₂.card : ℤ) - (A₁.card : ℤ) = ((A₂ \ A₁).card : ℤ) := by
        have := Finset.card_sdiff_add_card_eq_card hA12
        omega
      rw [hsdiff]
      congr 1
      rw [List.filter_map, List.length_map]
      rw [← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
      congr 1
      ext c
      simp only [A₂, A₁, Finset.mem_sdiff, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
        Finset.mem_toList, Function.comp_apply, decide_eq_true_eq]
      have hcb_iff : ∀ t, f (compBirthVert c) ≤ t ↔ compBirthIdx c < cut t := fun t =>
        (hcut_iff t ⟨compBirthIdx c, (compBirthIdx_spec c).1⟩).symm
      constructor
      · rintro ⟨⟨hcS, hlt2, hne⟩, hnot1⟩
        refine ⟨⟨hcS, hne⟩, ?_, (hcb_iff a₂).mpr hlt2⟩
        by_contra hle1
        push Not at hle1
        exact hnot1 ⟨hcS, (hcb_iff a₁).mp hle1, hne⟩
      · rintro ⟨⟨hcS, hne⟩, hgt1, hle2⟩
        refine ⟨⟨hcS, (hcb_iff a₂).mp hle2, hne⟩, ?_⟩
        rintro ⟨_, hlt1, _⟩
        have := (hcb_iff a₁).mpr hlt1
        linarith
    · simp only [hS, ↓reduceDIte, List.filter_nil, List.length_nil, sub_self, Nat.cast_zero]
  unfold boxMult0
  rw [hbetti_eq hab, hbetti_eq (ha.trans hab), hbetti_eq (hab.trans hb),
    hbetti_eq ((ha.trans hab).trans hb)]
  have ht2 := htelescope (cut a₂) (cut b₁) (cut b₂) (hcut_mono hab) (hcut_mono hb) (hcut_le b₂)
  have ht1 := htelescope (cut a₁) (cut b₁) (cut b₂)
    (hcut_mono (ha.trans hab)) (hcut_mono hb) (hcut_le b₂)
  let K : List (Fin ord.length) :=
    (List.finRange ord.length).filter (fun k => decide (cut b₁ ≤ k.1 ∧ k.1 < cut b₂))
  have hdiff_sum : (prefBetti (cut a₂) (cut b₁) (hcut_mono hab) : ℤ) -
      (prefBetti (cut a₁) (cut b₁) (hcut_mono (ha.trans hab)) : ℤ) -
      (prefBetti (cut a₂) (cut b₂) (hcut_mono (hab.trans hb)) : ℤ) +
      (prefBetti (cut a₁) (cut b₂) (hcut_mono ((ha.trans hab).trans hb)) : ℤ) =
      ((K.foldr (fun k acc => elderStepBirthLtCount G ord (cut a₂) k + acc) 0 : ℕ) : ℤ) -
      ((K.foldr (fun k acc => elderStepBirthLtCount G ord (cut a₁) k + acc) 0 : ℕ) : ℤ) := by
    dsimp only [K]
    omega
  rw [hdiff_sum]
  have hcount_eq : (countBox ((dgm0VertexPairs G f ord).map fun p => (f p.1, f p.2))
      a₁ a₂ b₁ b₂ : ℤ) =
      (((List.finRange ord.length).foldr (fun k acc =>
        ((elderStepPairs G ord k).filter fun p =>
          decide (a₁ < f p.1 ∧ f p.1 ≤ a₂ ∧ b₁ < f p.2 ∧ f p.2 ≤ b₂)).length + acc) 0 : ℕ) :
        ℤ) := by
    congr 1
    unfold countBox dgm0VertexPairs dgm0AllVertexPairs
    rw [List.filter_map, List.length_map, List.filter_filter, List.filter_flatMap]
    have hpred_eq : ∀ p : V × V,
        (((fun p : ℝ × ℝ => decide (a₁ < p.1 ∧ p.1 ≤ a₂ ∧ b₁ < p.2 ∧ p.2 ≤ b₂)) ∘
          fun p : V × V => (f p.1, f p.2)) p && decide (f p.1 < f p.2)) =
        decide (a₁ < f p.1 ∧ f p.1 ≤ a₂ ∧ b₁ < f p.2 ∧ f p.2 ≤ b₂) := by
      intro p
      dsimp only [Function.comp_apply]
      by_cases hp : a₁ < f p.1 ∧ f p.1 ≤ a₂ ∧ b₁ < f p.2 ∧ f p.2 ≤ b₂
      · have hlt : f p.1 < f p.2 := by linarith
        simp [hp, hlt]
      · simp [hp]
    have hmap_len : ∀ (l : List (Fin ord.length)),
        (l.flatMap fun k => (elderStepPairs G ord k).filter fun p =>
          (((fun p : ℝ × ℝ => decide (a₁ < p.1 ∧ p.1 ≤ a₂ ∧ b₁ < p.2 ∧ p.2 ≤ b₂)) ∘
            fun p : V × V => (f p.1, f p.2)) p && decide (f p.1 < f p.2))).length =
        l.foldr (fun k acc => ((elderStepPairs G ord k).filter fun p =>
          decide (a₁ < f p.1 ∧ f p.1 ≤ a₂ ∧ b₁ < f p.2 ∧ f p.2 ≤ b₂)).length + acc) 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons k rest ih =>
        rw [List.flatMap_cons, List.length_append, List.foldr_cons, ih]
        congr 1
        congr 1
        exact List.filter_congr fun p _ => hpred_eq p
    rw [← hmap_len (List.finRange ord.length)]
    congr 1
    refine List.flatMap_congr fun k _ => List.filter_congr fun p _ => ?_
    simp only [Function.comp_apply]
    congr 1
    exact decide_eq_decide.mpr Iff.rfl
  rw [hcount_eq]
  have hstep_snd : ∀ (k : Fin ord.length) (p : V × V),
      p ∈ elderStepPairs G ord k → p.2 = ord[k] := by
    intro k p hp
    unfold elderStepPairs at hp
    dsimp only at hp
    split_ifs at hp with hS
    · simp only [List.mem_map] at hp
      rcases hp with ⟨_, _, rfl⟩
      rfl
    · cases hp
  have hfold_eq : ∀ (l : List (Fin ord.length)),
      (((l.filter fun k => decide (cut b₁ ≤ k.1 ∧ k.1 < cut b₂)).foldr
        (fun k acc => elderStepBirthLtCount G ord (cut a₂) k + acc) 0 : ℕ) : ℤ) -
      (((l.filter fun k => decide (cut b₁ ≤ k.1 ∧ k.1 < cut b₂)).foldr
        (fun k acc => elderStepBirthLtCount G ord (cut a₁) k + acc) 0 : ℕ) : ℤ) =
      ((l.foldr (fun k acc => ((elderStepPairs G ord k).filter fun p =>
        decide (a₁ < f p.1 ∧ f p.1 ≤ a₂ ∧ b₁ < f p.2 ∧ f p.2 ≤ b₂)).length + acc) 0 : ℕ) : ℤ) := by
    intro l
    induction l with
    | nil => simp
    | cons k rest ih =>
      by_cases hk : cut b₁ ≤ k.1 ∧ k.1 < cut b₂
      · rw [List.filter_cons_of_pos (by simp [hk])]
        simp only [List.foldr_cons, Nat.cast_add]
        have hsd := hstep_diff k hk.1 hk.2
        have hfilt_same : ((elderStepPairs G ord k).filter fun p =>
            decide (a₁ < f p.1 ∧ f p.1 ≤ a₂ ∧ b₁ < f p.2 ∧ f p.2 ≤ b₂)) =
            ((elderStepPairs G ord k).filter fun p => decide (a₁ < f p.1 ∧ f p.1 ≤ a₂)) := by
          refine List.filter_congr fun p hp => ?_
          rw [hstep_snd k p hp]
          have hb1 : b₁ < f ord[k.1] := by
            by_contra hle; push Not at hle
            have := (hcut_iff b₁ k).mpr hle; omega
          have hb2 : f ord[k.1] ≤ b₂ := (hcut_iff b₂ k).mp hk.2
          simp [hb1, hb2]
        rw [hfilt_same]
        linarith
      · rw [List.filter_cons_of_neg (by simp [hk])]
        simp only [List.foldr_cons, Nat.cast_add]
        have hfilt_nil : ((elderStepPairs G ord k).filter fun p =>
            decide (a₁ < f p.1 ∧ f p.1 ≤ a₂ ∧ b₁ < f p.2 ∧ f p.2 ≤ b₂)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp hdec
          have hcond := of_decide_eq_true hdec
          rw [hstep_snd k p hp] at hcond
          have h1 : cut b₁ ≤ k.1 := by
            by_contra hlt; push Not at hlt
            have := (hcut_iff b₁ k).mp hlt; linarith
          have h2 : k.1 < cut b₂ := (hcut_iff b₂ k).mpr hcond.2.2.2
          exact hk ⟨h1, h2⟩
        rw [hfilt_nil, List.length_nil, Nat.cast_zero, zero_add]
        exact ih
  exact hfold_eq (List.finRange ord.length)

/-- Order independence: any two sorted vertex orderings `ord₁, ord₂` of `(V, f)` produce the
exact same multiset of strictly off-diagonal persistence points `(f v_b, f v_d)`. -/
theorem dgm0VertexPairs_map_perm {V : Type*} [Finite V] (G : SimpleGraph V) (f : V → ℝ)
    {ord₁ ord₂ : List V} (h₁ : SortedVertexOrder f ord₁) (h₂ : SortedVertexOrder f ord₂) :
    ((dgm0VertexPairs G f ord₁).map fun p => (f p.1, f p.2)).Perm
      ((dgm0VertexPairs G f ord₂).map fun p => (f p.1, f p.2)) := by
  classical
  let L₁ := (dgm0VertexPairs G f ord₁).map fun p => (f p.1, f p.2)
  let L₂ := (dgm0VertexPairs G f ord₂).map fun p => (f p.1, f p.2)
  rw [List.perm_iff_count]
  intro q
  by_cases hlt : q.1 < q.2
  · let bad : Finset ℝ :=
      ((L₁ ++ L₂).filter fun p => decide (p ≠ q)).toFinset.image (fun p => linfDist p q)
    let δ : ℝ :=
      min ((q.2 - q.1) / 3) (if h : bad.Nonempty then (bad.min' h) / 2 else 1)
    have hδ_pos : 0 < δ := by
      refine lt_min (by linarith) ?_
      split_ifs with h
      · obtain ⟨p, hp, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem bad h)
        rw [← hmin]
        have hne : p ≠ q := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
        have hpos : 0 < linfDist p q :=
          lt_of_le_of_ne (linfDist_nonneg p q) (fun h0 => hne (linfDist_eq_zero_iff.mp h0.symm))
        linarith
      · norm_num
    have hδ_third : δ ≤ (q.2 - q.1) / 3 := min_le_left _ _
    have hbox_eq_count : ∀ L : List (ℝ × ℝ), (∀ p ∈ L, p ∈ L₁ ++ L₂) →
        countBox L (q.1 - δ) q.1 (q.2 - δ) q.2 = L.count q := by
      intro L hL
      unfold countBox
      rw [List.count_eq_length_filter]
      congr 1
      refine List.filter_congr fun p hp => ?_
      by_cases hpq : p = q
      · subst hpq
        simp [hδ_pos]
      · have hmem : p ∈ (L₁ ++ L₂).filter (fun p => decide (p ≠ q)) :=
          List.mem_filter.mpr ⟨hL p hp, decide_eq_true hpq⟩
        have hbad : linfDist p q ∈ bad :=
          Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hmem)
        have hδ_le : δ ≤ linfDist p q / 2 := by
          have hne : bad.Nonempty := ⟨_, hbad⟩
          have h1 : δ ≤ (if h : bad.Nonempty then (bad.min' h) / 2 else 1) := min_le_right _ _
          simp only [hne, ↓reduceDIte] at h1
          have h2 : bad.min' hne ≤ linfDist p q := Finset.min'_le _ _ hbad
          linarith
        have hnot : ¬(q.1 - δ < p.1 ∧ p.1 ≤ q.1 ∧ q.2 - δ < p.2 ∧ p.2 ≤ q.2) := by
          rintro ⟨h1, h2, h3, h4⟩
          have hlt' : linfDist p q < δ :=
            linfDist_lt_iff.mpr ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
              abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          linarith [linfDist_nonneg p q]
        have hne_beq : (p == q) = false := beq_false_of_ne hpq
        simp [hnot, hne_beq]
    have hbox1 := boxMult0_eq_countBox G f h₁ (a₁ := q.1 - δ) (a₂ := q.1)
      (b₁ := q.2 - δ) (b₂ := q.2) (by linarith) (by linarith) (by linarith)
    have hbox2 := boxMult0_eq_countBox G f h₂ (a₁ := q.1 - δ) (a₂ := q.1)
      (b₁ := q.2 - δ) (b₂ := q.2) (by linarith) (by linarith) (by linarith)
    have hEq : countBox L₁ (q.1 - δ) q.1 (q.2 - δ) q.2 =
        countBox L₂ (q.1 - δ) q.1 (q.2 - δ) q.2 := by
      have : (countBox L₁ (q.1 - δ) q.1 (q.2 - δ) q.2 : ℤ) =
          (countBox L₂ (q.1 - δ) q.1 (q.2 - δ) q.2 : ℤ) := by
        rw [← hbox1, hbox2]
      exact Int.ofNat.inj this
    rw [hbox_eq_count L₁ (fun p hp => List.mem_append_left _ hp),
      hbox_eq_count L₂ (fun p hp => List.mem_append_right _ hp)] at hEq
    exact hEq
  · have h0 : ∀ (ord : List V),
        ((dgm0VertexPairs G f ord).map fun p => (f p.1, f p.2)).count q = 0 := by
      intro ord
      rw [List.count_eq_zero]
      intro hmem
      simp only [dgm0VertexPairs, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
      rcases hmem with ⟨p, ⟨_, hp⟩, hpeq⟩
      rw [← hpeq] at hlt
      exact hlt hp
    rw [h0 ord₁, h0 ord₂]

/-- `countBox` equals the length of the filtered list of points in `(a₁, a₂] × (b₁, b₂]`. -/
theorem countBox_eq_length_filter (L : List (ℝ × ℝ)) (a₁ a₂ b₁ b₂ : ℝ)
    [DecidablePred (fun p : ℝ × ℝ => a₁ < p.1 ∧ p.1 ≤ a₂ ∧ b₁ < p.2 ∧ p.2 ≤ b₂)] :
    countBox L a₁ a₂ b₁ b₂ =
      (L.filter (fun p => decide (a₁ < p.1 ∧ p.1 ≤ a₂ ∧ b₁ < p.2 ∧ p.2 ≤ b₂))).length := by
  unfold countBox
  congr 1
  exact List.filter_congr fun p _ => by
    by_cases hp : a₁ < p.1 ∧ p.1 ≤ a₂ ∧ b₁ < p.2 ∧ p.2 ≤ b₂ <;> simp [hp]

/-- Box-counting identity specialized directly to the canonical diagram `dgm0Finite G f`. -/
theorem boxMult0_eq_countBox_dgm0Finite {V : Type*} [Finite V] (G : SimpleGraph V) (f : V → ℝ)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hab : a₂ ≤ b₁) (hb : b₁ ≤ b₂) :
    boxMult0 G f a₁ a₂ b₁ b₂ ha hab hb = (countBox (dgm0Finite G f) a₁ a₂ b₁ b₂ : ℤ) :=
  boxMult0_eq_countBox G f (exists_sortedVertexOrder f).choose_spec ha hab hb

/-- `persistentBetti0` is invariant under graph isomorphisms compatible with filter functions. -/
theorem persistentBetti0_congr_iso {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {f₁ : V₁ → ℝ} {f₂ : V₂ → ℝ} (hf : ∀ v, f₂ (e v) = f₁ v)
    {a b : ℝ} (hab : a ≤ b) :
    persistentBetti0 G₁ f₁ a b hab = persistentBetti0 G₂ f₂ a b hab := by
  let e_a : sublevelGraph G₁ f₁ a ≃g sublevelGraph G₂ f₂ a :=
    { toFun := fun u => ⟨e u.1, by rw [hf]; exact u.2⟩
      invFun := fun v => ⟨e.symm v.1, by
        have := hf (e.symm v.1); rw [e.apply_symm_apply] at this; rw [← this]; exact v.2⟩
      left_inv := fun u => Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun v => Subtype.ext (e.apply_symm_apply v.1)
      map_rel_iff' := by intro x y; exact e.map_rel_iff }
  let e_b : sublevelGraph G₁ f₁ b ≃g sublevelGraph G₂ f₂ b :=
    { toFun := fun u => ⟨e u.1, by rw [hf]; exact u.2⟩
      invFun := fun v => ⟨e.symm v.1, by
        have := hf (e.symm v.1); rw [e.apply_symm_apply] at this; rw [← this]; exact v.2⟩
      left_inv := fun u => Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun v => Subtype.ext (e.apply_symm_apply v.1)
      map_rel_iff' := by intro x y; exact e.map_rel_iff }
  let φ := SimpleGraph.ConnectedComponent.map e_b.toHom
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ heq
    have h := congrArg (SimpleGraph.ConnectedComponent.map e_b.symm.toHom) heq
    have hid : ∀ c, SimpleGraph.ConnectedComponent.map e_b.symm.toHom (φ c) = c := fun c => by
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ u => exact congrArg _ (Subtype.ext (e.symm_apply_apply u.1))
    rwa [hid, hid] at h
  have himg : φ '' Set.range (sublevelPi0Map G₁ f₁ hab) =
      Set.range (sublevelPi0Map G₂ f₂ hab) := by
    ext d
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      refine ⟨SimpleGraph.ConnectedComponent.map e_a.toHom c, ?_⟩
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ u => rfl
    · rintro ⟨c, rfl⟩
      refine ⟨sublevelPi0Map G₁ f₁ hab (SimpleGraph.ConnectedComponent.map e_a.symm.toHom c),
        ⟨_, rfl⟩, ?_⟩
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ v =>
        exact congrArg _ (Subtype.ext (e.apply_symm_apply v.1))
  unfold persistentBetti0
  rw [← himg, Set.ncard_image_of_injective _ hφ_inj]

/-- `boxMult0` is invariant under graph isomorphisms compatible with the filter functions. -/
theorem boxMult0_congr_iso {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {f₁ : V₁ → ℝ} {f₂ : V₂ → ℝ} (hf : ∀ v, f₂ (e v) = f₁ v)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hab : a₂ ≤ b₁) (hb : b₁ ≤ b₂) :
    boxMult0 G₁ f₁ a₁ a₂ b₁ b₂ ha hab hb = boxMult0 G₂ f₂ a₁ a₂ b₁ b₂ ha hab hb := by
  unfold boxMult0
  rw [persistentBetti0_congr_iso e hf hab,
    persistentBetti0_congr_iso e hf (ha.trans hab),
    persistentBetti0_congr_iso e hf (hab.trans hb),
    persistentBetti0_congr_iso e hf ((ha.trans hab).trans hb)]

/-- Every point `(b, d) ∈ dgm0Finite G f` has birth value `b` bounded below by any lower bound
on `f`. -/
theorem dgm0Finite_birth_ge {V : Type*} [Finite V] (G : SimpleGraph V) (f : V → ℝ) {c : ℝ}
    (hc : ∀ v, c ≤ f v) {p : ℝ × ℝ} (hp : p ∈ dgm0Finite G f) : c ≤ p.1 := by
  unfold dgm0Finite at hp
  simp only [List.mem_map] at hp
  rcases hp with ⟨q, _, rfl⟩
  exact hc q.1

/-- If no vertex has `f v ≤ a`, then `persistentBetti0 G f a b hab = 0`. -/
theorem persistentBetti0_eq_zero_of_forall_gt {V : Type*} (G : SimpleGraph V)
    (f : V → ℝ) {a b : ℝ} (hab : a ≤ b) (hgt : ∀ v, a < f v) :
    persistentBetti0 G f a b hab = 0 := by
  have hempty : Set.range (sublevelPi0Map G f hab) = ∅ := by
    ext c
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
    intro c₀
    induction c₀ using SimpleGraph.ConnectedComponent.ind with
    | _ u => exact absurd u.2 (not_le.mpr (hgt u.1))
  unfold persistentBetti0
  rw [hempty, Set.ncard_empty]

/-- If `sublevelVerts f a` is nonempty and `sublevelGraph G f b` is connected, then
`persistentBetti0 G f a b hab = 1`. -/
theorem persistentBetti0_eq_one_of_connected {V : Type*} (G : SimpleGraph V)
    (f : V → ℝ) {a b : ℝ} (hab : a ≤ b) {v₀ : V} (hv₀ : f v₀ ≤ a)
    (hconn : (sublevelGraph G f b).Connected) :
    persistentBetti0 G f a b hab = 1 := by
  let c₀ := (sublevelGraph G f b).connectedComponentMk ⟨v₀, hv₀.trans hab⟩
  have hsing : Set.range (sublevelPi0Map G f hab) = {c₀} := by
    ext d
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, rfl⟩
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ u => exact SimpleGraph.ConnectedComponent.sound (hconn ⟨u.1, u.2.trans hab⟩ _)
    · rintro rfl
      exact ⟨(sublevelGraph G f a).connectedComponentMk ⟨v₀, hv₀⟩, rfl⟩
  unfold persistentBetti0
  rw [hsing, Set.ncard_singleton]

/-- If two vertices at height `≤ a` are not reachable in `sublevelGraph G f b`, then
`2 ≤ persistentBetti0 G f a b hab`. -/
theorem two_le_persistentBetti0_of_not_reachable {V : Type*} [Finite V] (G : SimpleGraph V)
    (f : V → ℝ) {a b : ℝ} (hab : a ≤ b) {u v : V} (hu : f u ≤ a) (hv : f v ≤ a)
    (hnr : ¬(sublevelGraph G f b).Reachable ⟨u, hu.trans hab⟩ ⟨v, hv.trans hab⟩) :
    2 ≤ persistentBetti0 G f a b hab := by
  let cu := (sublevelGraph G f b).connectedComponentMk ⟨u, hu.trans hab⟩
  let cv := (sublevelGraph G f b).connectedComponentMk ⟨v, hv.trans hab⟩
  have hne : cu ≠ cv := fun h => hnr (SimpleGraph.ConnectedComponent.exact h)
  have hsub : ({cu, cv} : Set (sublevelGraph G f b).ConnectedComponent) ⊆
      Set.range (sublevelPi0Map G f hab) := by
    intro d hd
    rcases hd with rfl | rfl
    · exact ⟨(sublevelGraph G f a).connectedComponentMk ⟨u, hu⟩, rfl⟩
    · exact ⟨(sublevelGraph G f a).connectedComponentMk ⟨v, hv⟩, rfl⟩
  have hcard : ({cu, cv} : Set (sublevelGraph G f b).ConnectedComponent).ncard = 2 :=
    Set.ncard_pair hne
  unfold persistentBetti0
  rw [← hcard]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Existence of a finite persistence point in `(a₁, a₂] × (b₁, b₂]` whenever two vertices
born at `≤ a₂` remain disconnected at `b₁`, merge in a connected sublevel at `b₂`, and no
vertex has height `≤ a₁`. -/
theorem exists_mem_dgm0Finite_of_merge {V : Type*} [Finite V] (G : SimpleGraph V) (f : V → ℝ)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hab : a₂ ≤ b₁) (hb : b₁ ≤ b₂)
    (hgt : ∀ v, a₁ < f v) {u v : V} (hu : f u ≤ a₂) (hv : f v ≤ a₂)
    (hnr : ¬(sublevelGraph G f b₁).Reachable ⟨u, hu.trans hab⟩ ⟨v, hv.trans hab⟩)
    (hconn : (sublevelGraph G f b₂).Connected) :
    ∃ p ∈ dgm0Finite G f, a₁ < p.1 ∧ p.1 ≤ a₂ ∧ b₁ < p.2 ∧ p.2 ≤ b₂ := by
  classical
  have h1 := two_le_persistentBetti0_of_not_reachable G f hab hu hv hnr
  have h2 := persistentBetti0_eq_zero_of_forall_gt G f (ha.trans hab) hgt
  have h3 := persistentBetti0_eq_one_of_connected G f (hab.trans hb) hu hconn
  have h4 := persistentBetti0_eq_zero_of_forall_gt G f ((ha.trans hab).trans hb) hgt
  have hbox := boxMult0_eq_countBox_dgm0Finite G f ha hab hb
  have hpos : 0 < countBox (dgm0Finite G f) a₁ a₂ b₁ b₂ := by
    unfold boxMult0 at hbox
    omega
  rw [countBox_eq_length_filter] at hpos
  obtain ⟨p, hp⟩ := List.exists_mem_of_length_pos hpos
  rw [List.mem_filter, decide_eq_true_eq] at hp
  exact ⟨p, hp.1, hp.2⟩

theorem mem_elderStepPairs_iff {V : Type*} [Finite V] (G : SimpleGraph V) (ord : List V)
    (k : Fin ord.length) (p : V × V) :
    p ∈ elderStepPairs G ord k ↔
      ∃ c ∈ adjPrevComps G ord k,
        (∃ c' ∈ adjPrevComps G ord k, compBirthIdx c' < compBirthIdx c) ∧
        p = (compBirthVert c, ord[k]) := by
  unfold elderStepPairs; dsimp only; split_ifs with hS
  · simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, mem_adjPrevCompsFinset]
    constructor
    · rintro ⟨c, ⟨hc, hne⟩, rfl⟩
      obtain ⟨c', hc', hmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hS.image compBirthIdx))
      have hle : compBirthIdx c' ≤ compBirthIdx c := hmin.symm ▸ Finset.min'_le _ _
        (Finset.mem_image_of_mem compBirthIdx ((mem_adjPrevCompsFinset G ord k c).mpr hc))
      exact ⟨c, hc, ⟨c', (mem_adjPrevCompsFinset G ord k c').mp hc',
        lt_of_le_of_ne hle (fun h => hne (h.symm.trans hmin))⟩, rfl⟩
    · rintro ⟨c, hc, ⟨c', hc', hlt⟩, rfl⟩
      have hle : ((adjPrevCompsFinset G ord k).image compBirthIdx).min' (hS.image _) ≤
          compBirthIdx c' := Finset.min'_le _ _
        (Finset.mem_image_of_mem compBirthIdx ((mem_adjPrevCompsFinset G ord k c').mpr hc'))
      exact ⟨c, ⟨hc, by omega⟩, rfl⟩
  · exact ⟨fun hp => by contradiction, fun ⟨c, hc, _⟩ =>
      absurd ⟨c, (mem_adjPrevCompsFinset G ord k c).mpr hc⟩ hS⟩

theorem mem_dgm0AllVertexPairs_iff {V : Type*} [Finite V] (G : SimpleGraph V) (ord : List V)
    (p : V × V) :
    p ∈ dgm0AllVertexPairs G ord ↔ ∃ k : Fin ord.length, p ∈ elderStepPairs G ord k := by
  simp [dgm0AllVertexPairs]

theorem nodup_dgm0AllVertexPairs {V : Type*} [Finite V] (G : SimpleGraph V) {ord : List V}
    (hnodup : ord.Nodup) : (dgm0AllVertexPairs G ord).Nodup := by
  classical
  refine List.nodup_flatMap.mpr ⟨fun k _ => ?_, (List.nodup_finRange _).imp_of_mem ?_⟩
  · unfold elderStepPairs; dsimp only; split_ifs with hS
    · refine (Finset.nodup_toList _).map fun c₁ c₂ heq => ?_
      have hbv : ord[(⟨compBirthIdx c₁, (compBirthIdx_spec c₁).1⟩ : Fin ord.length)] =
          ord[(⟨compBirthIdx c₂, (compBirthIdx_spec c₂).1⟩ : Fin ord.length)] :=
        congrArg Prod.fst heq
      exact compBirthIdx_injective
        (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup) hbv))
    · exact List.nodup_nil
  · intro k₁ k₂ _ _ hne p hp₁ hp₂
    obtain ⟨_, _, _, rfl⟩ := (mem_elderStepPairs_iff G ord k₁ p).mp hp₁
    obtain ⟨_, _, _, h2⟩ := (mem_elderStepPairs_iff G ord k₂ _).mp hp₂
    exact hne ((List.nodup_iff_injective_getElem.mp hnodup) (congrArg Prod.snd h2))

theorem dgm0Finite_perm_of_sortedVertexOrder {V : Type*} [Finite V] (G : SimpleGraph V)
    (f : V → ℝ) {ord : List V} (hord : SortedVertexOrder f ord) :
    (dgm0Finite G f).Perm ((dgm0VertexPairs G f ord).map fun p => (f p.1, f p.2)) :=
  dgm0VertexPairs_map_perm G f (exists_sortedVertexOrder f).choose_spec hord

theorem dgm0VertexPairs_eq_all_of_injective {V : Type*} [Finite V] (G : SimpleGraph V)
    {f : V → ℝ} (hinj : Function.Injective f) {ord : List V} (hord : SortedVertexOrder f ord) :
    dgm0VertexPairs G f ord = dgm0AllVertexPairs G ord := by
  refine List.filter_eq_self.mpr fun p hp => decide_eq_true ?_
  obtain ⟨k, hk⟩ := (mem_dgm0AllVertexPairs_iff G ord p).mp hp
  obtain ⟨c, _, _, rfl⟩ := (mem_elderStepPairs_iff G ord k p).mp hk
  obtain ⟨hj, hjk, _⟩ := compBirthIdx_spec c
  refine lt_of_le_of_ne (sortedVertexOrder_mono hord (i := ⟨_, hj⟩) (j := k) (le_of_lt hjk))
    fun h => by
      have : compBirthIdx c = k.1 :=
        congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hord.nodup)
          (hinj h : ord[(⟨compBirthIdx c, hj⟩ : Fin ord.length)] = ord[k]))
      omega

end Papers.arxiv_2505_04048
