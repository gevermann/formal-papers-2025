module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Geertrui Van de Voorde, Ferdinando Zullo, "On the weight distribution of linear sets with
complementary weights and related constructions", arXiv:2511.20057 (v1),
https://arxiv.org/abs/2511.20057v1. Original paper copyright (c) 2025 Geertrui Van de Voorde,
Ferdinando Zullo, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_20057.Defs

import PaperLib.FieldTheory.Finite.LinearizedPolynomial
import PaperLib.LinearAlgebra.LinearSet.MinimumSize
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension

/-!
# Structural Reductions and Points of Maximum Weight for Complementary-Weight Linear Sets

Formalization of Section 2 (*"Introduction and previous results"*) of `arxiv:2511.20057`
(*"On the weight distribution of linear sets with complementary weights and related constructions"*
by Geertrui Van de Voorde and Ferdinando Zullo, `arXiv:2511.20057v1`):

1. **Master intersection formula (`Papers.arxiv_2511_20057.linearSetWeight_prod_ptOne`)**: for any
   $F$-subspaces $S, T \le E$ and $\xi \in E$,
   $w_{L_{S \times T}}(\langle(\xi, 1)\rangle) = \dim_F \{t \in T \mid \xi t \in S\}$, cleanly
   handling $\xi = 0$ without totalized division.
2. **Product normal form (`Papers.arxiv_2511_20057.pglEquiv_prod_of_hasComplementaryWeights`)**:
   any rank-$k$ linear set $L_W$ admitting two distinct points of weights $r$ and $k - r$ is
   $\mathrm{PGL}(2, E)$-equivalent to $L_{S \times T}$ with $\dim_F S = r$ and $\dim_F T = k - r$.
3. **Characterization of weight-$r$ points
   (`Papers.arxiv_2511_20057.setOf_ptOne_weight_eq_prod`,
   `Papers.arxiv_2511_20057.ncard_setOf_ptOne_weight_eq_prod`)**: explicit description and exact
   size $|F|^{\dim_F(\bigcap_{m = 1}^r a_m^{-1} S)}$ for the set of weight-$r$ points distinct from
   $\langle(1, 0)\rangle$ when $T = \langle a_1, \dots, a_r \rangle_F$ and $1 \le r$.
4. **Existence of subspaces avoiding extra weight-$r$ points
   (`Papers.arxiv_2511_20057.exists_submodule_no_weight_r_of_finrank_le`)**: for any
   $(k - r)$-dimensional $S \le E$ with $k - r \le n / 2$, $k \le n$, and $2 \le r \le k$, there
   exists an $r$-dimensional $T \le E$ such that $L_{S \times T}$ has no points of weight $r$
   other than $\langle(0, 1)\rangle$ (and $\langle(1, 0)\rangle$ if $k - r = r$).
5. **Dimension bounds (`Papers.arxiv_2511_20057.finrank_le_half_of_only_two_gt_one`)** and
   **quadratic algebraic criterion**
   (`Papers.arxiv_2511_20057.exists_eq_offsetGraphSubmodule_prod_and_weight_le_one_iff`,
   `Papers.arxiv_2511_20057.exists_eq_offsetGraphSubmodule_prod_qLinearized_and_weight_le_one_iff`
   ):
   when $s + t = k$ with $s, t > 1$ and only $P, Q$ have weight $> 1$, then $s, t \le n / 2$
   (deducing $k \le n$ automatically without assuming it);
   and at $n = 2t$, $L_W$ is equivalent to $L_{T_{g,\eta} \times S_{f,\xi}}$ (with explicit
   $q$-linearized polynomials $p_f, p_g \in \mathcal{L}_{t,q}$) with only two points of
   weight $> 1$ iff the $(\alpha_0, \alpha_1)$-parametrized equation over $K = \mathbb{F}_{q^t}$ has
   at most $q$ solutions $v \in K$ for every $(\alpha_0, \alpha_1) \ne (0, 0)$.

## Main declarations

* `Papers.arxiv_2511_20057.linearSetWeight_prod_ptOne`
* `Papers.arxiv_2511_20057.pglEquiv_prod_of_hasComplementaryWeights`
* `Papers.arxiv_2511_20057.setOf_ptOne_weight_eq_prod`
* `Papers.arxiv_2511_20057.ncard_setOf_ptOne_weight_eq_prod`
* `Papers.arxiv_2511_20057.exists_submodule_no_weight_r_of_finrank_le`
* `Papers.arxiv_2511_20057.finrank_le_half_of_only_two_gt_one`
* `Papers.arxiv_2511_20057.exists_eq_offsetGraphSubmodule_prod_and_weight_le_one_iff`
* `Papers.arxiv_2511_20057.exists_eq_offsetGraphSubmodule_prod_qLinearized_and_weight_le_one_iff`

## Source correspondence

* `main.tex` (Section 2):
  * Proposition 3.2 of `[napolitano2022linear]` (lines 176–180):
    `Papers.arxiv_2511_20057.pglEquiv_prod_of_hasComplementaryWeights`.
  * `\label{thm:numberopointsr}` (lines 185–190):
    `Papers.arxiv_2511_20057.setOf_ptOne_weight_eq_prod`,
    `Papers.arxiv_2511_20057.ncard_setOf_ptOne_weight_eq_prod`.
  * Unlabelled Proposition 2.2 (lines 194–203):
    `Papers.arxiv_2511_20057.exists_submodule_no_weight_r_of_finrank_le`.
  * `\label{cor:UasUST}` (lines 210–215):
    `Papers.arxiv_2511_20057.finrank_le_half_of_only_two_gt_one`.
  * `\label{th:relationfandg}` (lines 219–228):
  `Papers.arxiv_2511_20057.exists_eq_offsetGraphSubmodule_prod_and_weight_le_one_iff`,
  `Papers.arxiv_2511_20057.exists_eq_offsetGraphSubmodule_prod_qLinearized_and_weight_le_one_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_20057

open scoped LinearAlgebra.Projectivization Polynomial
open Projectivization

/-! ### 1. Master Weight Formula on $S \times T$ and Product Normal Form -/

section MasterAndNormalForm

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Master intersection identity for the weight of `ptOne ξ` in `linearSet E (S.prod T)`:
$w_{L_{S \times T}}(\langle(\xi, 1)\rangle) = \dim_F \{t \in T \mid \xi t \in S\}$. -/
theorem linearSetWeight_prod_ptOne (S T : Submodule F E) (ξ : E) :
    linearSetWeight E (S.prod T) (ptOne ξ) =
      Module.finrank F ↥(S.comap (LinearMap.mulLeft F ξ) ⊓ T) := by
  rw [linearSetWeight_def, ptOne_def, submodule_mk]
  let e : ↥(((E ∙ (ξ, (1 : E))).restrictScalars F) ⊓ S.prod T) ≃ₗ[F]
      ↥(S.comap (LinearMap.mulLeft F ξ) ⊓ T) :=
    { toFun := fun p ↦ ⟨p.1.2, by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp p.2.1
        have hc1 : c = p.1.2 := by simpa using congrArg Prod.snd hc
        have hc0 : ξ * p.1.2 = p.1.1 := by
          have h := congrArg Prod.fst hc
          simpa [hc1, mul_comm] using h
        have hpST := Submodule.mem_prod.mp p.2.2
        refine ⟨?_, hpST.2⟩
        change (LinearMap.mulLeft F ξ) p.1.2 ∈ S
        rw [LinearMap.mulLeft_apply, hc0]
        exact hpST.1⟩
      invFun := fun t ↦ ⟨(ξ * t.1, t.1), ⟨by
        change (ξ * t.1, t.1) ∈ E ∙ (ξ, (1 : E))
        rw [Submodule.mem_span_singleton]
        exact ⟨t.1, Prod.ext (by simp [mul_comm]) (by simp)⟩,
        Submodule.mem_prod.mpr ⟨t.2.1, t.2.2⟩⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨⟨x, y⟩, h⟩ ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h.1
        have hc1 : c = y := by simpa using congrArg Prod.snd hc
        have hc0 : ξ * y = x := by
          have h' := congrArg Prod.fst hc
          simpa [hc1, mul_comm] using h'
        exact Subtype.ext (Prod.ext hc0 rfl)
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact e.finrank_eq

/-- Every linear set $L_W$ of rank $k$ admitting two distinct points $P \ne Q$ of complementary
weights $r$ and $k - r$ is $\mathrm{PGL}(2, E)$-equivalent to $L_{S \times T}$ for subspaces
$S, T \le E$ of $F$-dimensions $r$ and $k - r$ respectively. -/
theorem pglEquiv_prod_of_hasComplementaryWeights {W : Submodule F (E × E)} [Module.Finite F W]
    {k r : ℕ} (hk : Module.finrank F W = k) {P Q : ℙ E (E × E)}
    (hPQ : P ≠ Q) (hwP : linearSetWeight E W P = r) (hwQ : linearSetWeight E W Q = k - r) :
    ∃ (e : (E × E) ≃ₗ[E] (E × E)) (S T : Submodule F E),
      Module.finrank F S = r ∧ Module.finrank F T = k - r ∧
      mapEquiv e P = ptZero E ∧ mapEquiv e Q = ptInfty E ∧
      W.map (e.restrictScalars F).toLinearMap = S.prod T ∧
      mapEquiv e '' linearSet E W = linearSet E (S.prod T) := by
  have hli : LinearIndependent E ![P.rep, Q.rep] := linearIndependent_pair_iff_ne.mpr hPQ
  let b : Module.Basis (Fin 2) E (E × E) :=
    basisOfLinearIndependentOfCardEqFinrank hli
      (by rw [Fintype.card_fin, Module.finrank_prod, Module.finrank_self])
  let e : (E × E) ≃ₗ[E] (E × E) := b.equivFun.trans (LinearEquiv.finTwoArrow E E)
  have heP_vec : e P.rep = (1, 0) := by
    change (LinearEquiv.finTwoArrow E E) (b.equivFun P.rep) = (1, 0)
    rw [show P.rep = b 0 by simp [b]]
    ext <;> simp [b.equivFun_apply]
  have heQ_vec : e Q.rep = (0, 1) := by
    change (LinearEquiv.finTwoArrow E E) (b.equivFun Q.rep) = (0, 1)
    rw [show Q.rep = b 1 by simp [b]]
    ext <;> simp [b.equivFun_apply]
  have heP : mapEquiv e P = ptZero E := by
    rw [← P.mk_rep, mapEquiv_mk, ptZero_def]
    exact (mk_eq_mk_iff' E _ _ _ _).mpr ⟨1, by simp [heP_vec]⟩
  have heQ : mapEquiv e Q = ptInfty E := by
    rw [← Q.mk_rep, mapEquiv_mk, ptInfty_def]
    exact (mk_eq_mk_iff' E _ _ _ _).mpr ⟨1, by simp [heQ_vec]⟩
  let W' : Submodule F (E × E) := W.map (e.restrictScalars F).toLinearMap
  have hW'_dim : Module.finrank F W' = k :=
    (LinearEquiv.finrank_map_eq (e.restrictScalars F) W).trans hk
  let S₀ : Submodule F (E × E) := ((E ∙ ((1 : E), (0 : E))).restrictScalars F) ⊓ W'
  let T₀ : Submodule F (E × E) := ((E ∙ ((0 : E), (1 : E))).restrictScalars F) ⊓ W'
  have hS₀_dim : Module.finrank F S₀ = r := by
    have hwt := linearSetWeight_map_linearEquiv e W P
    rw [heP, hwP, linearSetWeight_def, ptZero_def, submodule_mk] at hwt
    exact hwt
  have hT₀_dim : Module.finrank F T₀ = k - r := by
    have hwt := linearSetWeight_map_linearEquiv e W Q
    rw [heQ, hwQ, linearSetWeight_def, ptInfty_def, submodule_mk] at hwt
    exact hwt
  have hrk : r ≤ k := hwP ▸ hk ▸ linearSetWeight_le_finrank_submodule W P
  have hinf_bot : S₀ ⊓ T₀ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, y⟩ ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp h1
    obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp h2
    have hx : x = 0 := by simpa using (congrArg Prod.fst hc₂).symm
    have hy : y = 0 := by simpa using (congrArg Prod.snd hc₁).symm
    exact Prod.ext hx hy
  have hS₀_le : S₀ ≤ W' := inf_le_right
  have hT₀_le : T₀ ≤ W' := inf_le_right
  have hW'_fin : Module.Finite F W' :=
    Module.Finite.equiv ((e.restrictScalars F).submoduleMap W)
  have hS₀_fin : Module.Finite F S₀ := Module.Finite.of_injective (Submodule.inclusion hS₀_le)
    (Submodule.inclusion_injective hS₀_le)
  have hT₀_fin : Module.Finite F T₀ := Module.Finite.of_injective (Submodule.inclusion hT₀_le)
    (Submodule.inclusion_injective hT₀_le)
  have hsup_dim : Module.finrank F ↥(S₀ ⊔ T₀) = Module.finrank F W' := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S₀ T₀
    rw [hinf_bot, finrank_bot, add_zero, hS₀_dim, hT₀_dim] at hgrass
    omega
  have hsup_eq : S₀ ⊔ T₀ = W' := Submodule.eq_of_le_of_finrank_eq (sup_le hS₀_le hT₀_le) hsup_dim
  let S : Submodule F E := S₀.map (LinearMap.fst F E E)
  let T : Submodule F E := T₀.map (LinearMap.snd F E E)
  have hW'_eq : W' = S.prod T := by
    rw [← hsup_eq]
    ext ⟨x, y⟩
    rw [Submodule.mem_sup, Submodule.mem_prod]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x₁, y₁⟩, hx₁, ⟨x₂, y₂⟩, hy₂, hsum⟩
      obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hx₁.1
      obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hy₂.1
      have hy₁ : y₁ = 0 := by simpa using (congrArg Prod.snd hc₁).symm
      have hx₂ : x₂ = 0 := by simpa using (congrArg Prod.fst hc₂).symm
      have hfst : x = x₁ := by simpa [hx₂] using (congrArg Prod.fst hsum).symm
      have hsnd : y = y₂ := by simpa [hy₁] using (congrArg Prod.snd hsum).symm
      exact ⟨⟨(x₁, y₁), hx₁, hfst.symm⟩, ⟨(x₂, y₂), hy₂, hsnd.symm⟩⟩
    · rintro ⟨⟨⟨x₁, y₁⟩, hx₁, hx₁_eq⟩, ⟨⟨x₂, y₂⟩, hy₂, hy₂_eq⟩⟩
      obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hx₁.1
      obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hy₂.1
      have hy₁ : y₁ = 0 := by simpa using (congrArg Prod.snd hc₁).symm
      have hx₂ : x₂ = 0 := by simpa using (congrArg Prod.fst hc₂).symm
      have hx₁' : x₁ = x := hx₁_eq
      have hy₂' : y₂ = y := hy₂_eq
      refine ⟨(x₁, y₁), hx₁, (x₂, y₂), hy₂, Prod.ext ?_ ?_⟩
      · simp [hx₁', hx₂]
      · simp [hy₁, hy₂']
  have hS_dim : Module.finrank F S = r := by
    let φS : S₀ →ₗ[F] S := (LinearMap.fst F E E).comp S₀.subtype |>.codRestrict S fun p ↦
      Submodule.mem_map_of_mem p.2
    have hφS_inj : Function.Injective φS := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨⟨x, y⟩, h⟩ hx
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h.1
      have hy : y = 0 := by simpa using (congrArg Prod.snd hc).symm
      have hx0 : x = 0 := congrArg Subtype.val hx
      exact Subtype.ext (Prod.ext hx0 hy)
    have hφS_surj : Function.Surjective φS := by
      rintro ⟨x, hx⟩
      obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
      exact ⟨⟨p, hp⟩, rfl⟩
    exact (LinearEquiv.ofBijective φS ⟨hφS_inj, hφS_surj⟩).finrank_eq.symm.trans hS₀_dim
  have hT_dim : Module.finrank F T = k - r := by
    let φT : T₀ →ₗ[F] T := (LinearMap.snd F E E).comp T₀.subtype |>.codRestrict T fun p ↦
      Submodule.mem_map_of_mem p.2
    have hφT_inj : Function.Injective φT := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨⟨x, y⟩, h⟩ hy
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h.1
      have hx : x = 0 := by simpa using (congrArg Prod.fst hc).symm
      have hy0 : y = 0 := congrArg Subtype.val hy
      exact Subtype.ext (Prod.ext hx hy0)
    have hφT_surj : Function.Surjective φT := by
      rintro ⟨y, hy⟩
      obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hy
      exact ⟨⟨p, hp⟩, rfl⟩
    exact (LinearEquiv.ofBijective φT ⟨hφT_inj, hφT_surj⟩).finrank_eq.symm.trans hT₀_dim
  exact ⟨e, S, T, hS_dim, hT_dim, heP, heQ, hW'_eq,
    (linearSet_map_linearEquiv e W).trans (congrArg (linearSet E) hW'_eq)⟩

end MasterAndNormalForm

/-! ### 2. Points of Weight $r$ and Subspaces Avoiding Extra Weight-$r$ Points -/

section PointsOfWeightR

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- **Theorem 2.1 (`thm:numberopointsr`, NPSZ22 Theorem 3.4)**: for $U = S \times T$ with
$\dim_F S = k - r$, $\dim_F T = r$ ($1 \le r$), and $T = \mathrm{span}_F(a_1, \dots, a_r)$, the set
of points of weight $r$ in $L_U$ different from $\langle(1, 0)\rangle$ is
$\{\langle(\xi, 1)\rangle \mid \xi \in \bigcap_{m = 1}^r a_m^{-1} S\}$. -/
theorem setOf_ptOne_weight_eq_prod {S T : Submodule F E} [Module.Finite F S] {r : ℕ}
    (hr : 1 ≤ r) (hT : Module.finrank F T = r)
    {a : Fin r → E} (ha_span : Submodule.span F (Set.range a) = T) :
    {P : ℙ E (E × E) | P ∈ linearSet E (S.prod T) ∧ P ≠ ptZero E ∧
        linearSetWeight E (S.prod T) P = r} =
      ptOne '' ((⨅ m : Fin r, S.map (LinearMap.mulLeft F (a m)⁻¹) : Submodule F E) : Set E) := by
  have hT_fin : Module.Finite F T := Module.finite_of_finrank_pos (by omega)
  have ha_ind : LinearIndependent F a :=
    linearIndependent_iff_card_eq_finrank_span.mpr <| by
      change Fintype.card (Fin r) = Module.finrank F ↥(Submodule.span F (Set.range a))
      rw [Fintype.card_fin, ha_span, hT]
  have ha_ne : ∀ m : Fin r, a m ≠ 0 := ha_ind.ne_zero
  let I : Submodule F E := ⨅ m : Fin r, S.map (LinearMap.mulLeft F (a m)⁻¹)
  have hξ_mem : ∀ ξ : E,
      (S.comap (LinearMap.mulLeft F ξ) ⊓ T = T) ↔ ξ ∈ I := fun ξ ↦ by
    rw [inf_eq_right, ← ha_span, Submodule.span_le]
    refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
    · rw [Submodule.mem_iInf]
      intro m'
      have hm' : a m' ∈ S.comap (LinearMap.mulLeft F ξ) := h ⟨m', rfl⟩
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hm'
      refine Submodule.mem_map.mpr ⟨ξ * a m', hm', ?_⟩
      rw [LinearMap.mulLeft_apply, mul_left_comm, inv_mul_cancel₀ (ha_ne m'), mul_one]
    · obtain ⟨m, rfl⟩ := hx
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
      rw [Submodule.mem_iInf] at h
      obtain ⟨s, hs, hms⟩ := Submodule.mem_map.mp (h m)
      rw [LinearMap.mulLeft_apply] at hms
      have hmul : ξ * a m = s := by
        calc ξ * a m = ((a m)⁻¹ * s) * a m := by rw [hms]
          _ = s := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (ha_ne m), one_mul]
      rwa [hmul]
  have hST_fin : Module.Finite F (S.prod T) := Module.Finite.equiv (prodSubmoduleEquiv S T).symm
  ext P
  refine ⟨fun ⟨_, hne, hwt⟩ ↦ ?_, ?_⟩
  · obtain ⟨ξ, rfl⟩ := exists_ptOne_eq_of_ne_ptZero hne
    refine ⟨ξ, ?_, rfl⟩
    rw [linearSetWeight_prod_ptOne] at hwt
    have heq : S.comap (LinearMap.mulLeft F ξ) ⊓ T = T :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (hwt.trans hT.symm)
    exact (hξ_mem ξ).mp heq
  · rintro ⟨ξ, hξI, rfl⟩
    have heq : S.comap (LinearMap.mulLeft F ξ) ⊓ T = T := (hξ_mem ξ).mpr hξI
    have hwt : linearSetWeight E (S.prod T) (ptOne ξ) = r := by
      rw [linearSetWeight_prod_ptOne, heq, hT]
    have hmem : ptOne ξ ∈ linearSet E (S.prod T) := by
      rw [← linearSetWeight_pos_iff_mem_linearSet, hwt]
      exact hr
    exact ⟨hmem, ptOne_ne_ptZero ξ, hwt⟩

/-- Exact cardinality $|F|^{\dim_F(\bigcap_{m = 1}^r a_m^{-1} S)}$ in Theorem 2.1
(`thm:numberopointsr`). -/
theorem ncard_setOf_ptOne_weight_eq_prod [Finite F] {S T : Submodule F E} [Module.Finite F S]
    {r : ℕ} (hr : 1 ≤ r) (hT : Module.finrank F T = r)
    {a : Fin r → E} (ha_span : Submodule.span F (Set.range a) = T) :
    {P : ℙ E (E × E) | P ∈ linearSet E (S.prod T) ∧ P ≠ ptZero E ∧
        linearSetWeight E (S.prod T) P = r}.ncard =
      Nat.card F ^
        Module.finrank F (⨅ m : Fin r, S.map (LinearMap.mulLeft F (a m)⁻¹) : Submodule F E) := by
  let I : Submodule F E := ⨅ m : Fin r, S.map (LinearMap.mulLeft F (a m)⁻¹)
  let m₀ : Fin r := ⟨0, hr⟩
  have hI_le : I ≤ S.map (LinearMap.mulLeft F (a m₀)⁻¹) := iInf_le _ m₀
  have hmap_fin : Module.Finite F ↥(S.map (LinearMap.mulLeft F (a m₀)⁻¹)) :=
    Module.Finite.map S (LinearMap.mulLeft F (a m₀)⁻¹)
  have hI_fin : Module.Finite F I :=
    Module.Finite.of_injective (Submodule.inclusion hI_le) (Submodule.inclusion_injective hI_le)
  have hI_finite : Finite I := Module.finite_of_finite F
  rw [setOf_ptOne_weight_eq_prod hr hT ha_span,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ ptOne_inj.mp h), ← Nat.card_coe_set_eq]
  exact Module.natCard_eq_pow_finrank (K := F) (V := I)

/-- **Unlabelled Proposition 2.2**: for any $(k - r)$-dimensional $F$-subspace $S \le E$ with
$k - r \le n / 2$, $k \le n$ ($n = [E : F]$), and $2 \le r \le k$, there exists an $r$-dimensional
$F$-subspace $T \le E$ such that $L_{S \times T}$ has rank $k$ and admits no points of weight
$r$ other than $\langle(0, 1)\rangle$ (and $\langle(1, 0)\rangle$ when $k - r = r$). -/
theorem exists_submodule_no_weight_r_of_finrank_le [Finite E] {S : Submodule F E}
    {k r : ℕ} (hS : Module.finrank F S = k - r)
    (hle_half : k - r ≤ Module.finrank F E / 2) (hk : k ≤ Module.finrank F E)
    (hr : 2 ≤ r) (hrk : r ≤ k) :
    ∃ T : Submodule F E, Module.finrank F T = r ∧
      Module.finrank F (S.prod T) = k ∧
      ∀ P : ℙ E (E × E), P ∈ linearSet E (S.prod T) →
        linearSetWeight E (S.prod T) P = r →
          P = ptInfty E ∨ (k - r = r ∧ P = ptZero E) := by
  have hfinF : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hfdF : FiniteDimensional F E := Module.Finite.of_finite
  by_cases hS0 : k - r = 0
  · have hSbot : S = ⊥ := Submodule.finrank_eq_zero.mp (hS.trans hS0)
    let bE : Module.Basis (Fin (Module.finrank F E)) F E := Module.finBasis F E
    let T : Submodule F E := Submodule.span F (Set.range fun i : Fin r ↦ bE ⟨i.1, by omega⟩)
    have hli : LinearIndependent F (fun i : Fin r ↦ bE ⟨i.1, by omega⟩) :=
      bE.linearIndependent.comp (fun i : Fin r ↦ ⟨i.1, by omega⟩)
        (fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (Module.finrank F E) → ℕ) h))
    have hT_dim : Module.finrank F T = r := by rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hprod_dim : Module.finrank F (S.prod T) = k := by
      rw [(prodSubmoduleEquiv S T).finrank_eq, Module.finrank_prod, hS, hT_dim]
      omega
    refine ⟨T, hT_dim, hprod_dim, fun P _ hPwt ↦ ?_⟩
    by_cases hP0 : P = ptZero E
    · exfalso
      rw [hP0, linearSetWeight_prod_ptZero, hS, hS0] at hPwt
      omega
    · obtain ⟨ξ, rfl⟩ := exists_ptOne_eq_of_ne_ptZero hP0
      rw [linearSetWeight_prod_ptOne, hSbot] at hPwt
      by_cases hξ : ξ = 0
      · subst hξ; exact Or.inl ptOne_zero_eq_ptInfty
      · exfalso
        have hker0 : (⊥ : Submodule F E).comap (LinearMap.mulLeft F ξ) = ⊥ := by
          rw [Submodule.comap_bot]
          exact LinearMap.ker_eq_bot_of_injective fun x y h ↦ mul_left_cancel₀ hξ h
        rw [hker0, bot_inf_eq, finrank_bot] at hPwt
        omega
  · have hS_pos : 1 ≤ k - r := Nat.pos_of_ne_zero hS0
    have hS_ne : S ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hS; omega
    have hSS_dim : Module.finrank F (S.prod S) ≤
        (Module.finrank E (E × E) - 1) * Module.finrank F E := by
      rw [(prodSubmoduleEquiv S S).finrank_eq, Module.finrank_prod, Module.finrank_prod,
        Module.finrank_self, hS]
      omega
    have hSS_ne_univ : linearSet E (S.prod S) ≠ Set.univ :=
      (linearSet_ne_univ_iff_finrank_le (by rw [Module.finrank_prod, Module.finrank_self]; omega)
        (S.prod S)).mpr hSS_dim
    obtain ⟨P₀, hP₀⟩ : ∃ P₀ : ℙ E (E × E), P₀ ∉ linearSet E (S.prod S) := by
      by_contra! hall
      exact hSS_ne_univ (Set.eq_univ_iff_forall.mpr hall)
    have hP₀_ne_zero : P₀ ≠ ptZero E := fun h ↦
      hP₀ (h ▸ (ptZero_mem_linearSet_prod_iff S S).mpr hS_ne)
    have hP₀_ne_infty : P₀ ≠ ptInfty E := fun h ↦
      hP₀ (h ▸ (ptInfty_mem_linearSet_prod_iff S S).mpr hS_ne)
    obtain ⟨ξ, rfl⟩ := exists_ptOne_eq_of_ne_ptZero hP₀_ne_zero
    have hξ0 : ξ ≠ 0 := fun h ↦ hP₀_ne_infty (h ▸ ptOne_zero_eq_ptInfty)
    have hξ_not_mem : ξ ∉ Set.range (algebraMap F E) := by
      rintro ⟨c, hc⟩
      obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne
      have hcs : ξ * s ∈ S := by
        rw [← hc, ← Algebra.smul_def]
        exact S.smul_mem c hs
      have hmem : ptOne ξ ∈ linearSet E (S.prod S) := by
        rw [ptOne_def, mk_mem_linearSet_iff]
        exact ⟨s, hs0, Submodule.mem_prod.mpr ⟨by simpa [mul_comm] using hcs, by simpa using hs⟩⟩
      exact hP₀ hmem
    have hinf_bot : S.comap (LinearMap.mulLeft F ξ) ⊓ S = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro t ⟨ht1, ht2⟩
      by_contra ht0
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply] at ht1
      have hmem : ptOne ξ ∈ linearSet E (S.prod S) := by
        rw [ptOne_def, mk_mem_linearSet_iff]
        exact ⟨t, ht0, Submodule.mem_prod.mpr ⟨by simpa [mul_comm] using ht1, by simpa using ht2⟩⟩
      exact hP₀ hmem
    let V₀ : Submodule F E := Submodule.span F (Set.range ![(1 : E), ξ])
    have hli0 : LinearIndependent F ![(1 : E), ξ] :=
      (TauCeti.linearIndependent_one_iff_notMem_range_algebraMap F E).mpr hξ_not_mem
    have hV₀_dim : Module.finrank F V₀ = 2 := by rw [finrank_span_eq_card hli0, Fintype.card_fin]
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl V₀
    let _ : Module.Finite F C := Module.Finite.of_finite
    have hC_dim : Module.finrank F C = Module.finrank F E - 2 := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hC
      rw [hV₀_dim] at hadd
      omega
    let bC : Module.Basis (Fin (Module.finrank F C)) F C := Module.finBasis F C
    let Csub : Submodule F E :=
      Submodule.span F (Set.range fun i : Fin (r - 2) ↦ (bC ⟨i.1, by omega⟩ : E))
    have hliC : LinearIndependent F (fun i : Fin (r - 2) ↦ (bC ⟨i.1, by omega⟩ : E)) := by
      have h1 : LinearIndependent F (fun i : Fin (r - 2) ↦ bC ⟨i.1, by omega⟩) :=
        bC.linearIndependent.comp (fun i : Fin (r - 2) ↦ ⟨i.1, by omega⟩)
          (fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (Module.finrank F C) → ℕ) h))
      exact (LinearMap.linearIndependent_iff C.subtype (Submodule.ker_subtype C)).mpr h1
    have hCsub_dim : Module.finrank F Csub = r - 2 := by
      rw [finrank_span_eq_card hliC, Fintype.card_fin]
    let T : Submodule F E := V₀ ⊔ Csub
    have hCsub_le : Csub ≤ C := Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ (bC _).2
    have hdisj : V₀ ⊓ Csub = ⊥ :=
      le_bot_iff.mp ((inf_le_inf_left V₀ hCsub_le).trans hC.disjoint.le_bot)
    have hT_dim : Module.finrank F T = r := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq V₀ Csub
      rw [hdisj, finrank_bot, add_zero, hV₀_dim, hCsub_dim] at hgrass
      change Module.finrank F ↥(V₀ ⊔ Csub) = r
      omega
    have hprod_dim : Module.finrank F (S.prod T) = k := by
      rw [(prodSubmoduleEquiv S T).finrank_eq, Module.finrank_prod, hS, hT_dim]
      omega
    have h1_mem : (1 : E) ∈ T :=
      Submodule.mem_sup_left (Submodule.subset_span ⟨0, rfl⟩)
    have hξ_mem : ξ ∈ T :=
      Submodule.mem_sup_left (Submodule.subset_span ⟨1, rfl⟩)
    refine ⟨T, hT_dim, hprod_dim, fun P _ hPwt ↦ ?_⟩
    by_cases hP0 : P = ptZero E
    · refine Or.inr ⟨?_, hP0⟩
      rw [hP0, linearSetWeight_prod_ptZero, hS] at hPwt
      exact hPwt
    · obtain ⟨η, rfl⟩ := exists_ptOne_eq_of_ne_ptZero hP0
      rw [linearSetWeight_prod_ptOne] at hPwt
      have heq : S.comap (LinearMap.mulLeft F η) ⊓ T = T :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right (hPwt.trans hT_dim.symm)
      have hT_le : T ≤ S.comap (LinearMap.mulLeft F η) := inf_eq_right.mp heq
      have hη1 : η ∈ S := by
        have h := hT_le h1_mem
        simpa [Submodule.mem_comap] using h
      have hηξ : ξ * η ∈ S := by
        have h := hT_le hξ_mem
        simpa [Submodule.mem_comap, mul_comm] using h
      have hη_bot : η ∈ S.comap (LinearMap.mulLeft F ξ) ⊓ S := ⟨hηξ, hη1⟩
      rw [hinf_bot, Submodule.mem_bot] at hη_bot
      subst hη_bot
      exact Or.inl ptOne_zero_eq_ptInfty

end PointsOfWeightR

/-! ### 3. Degree Bounds and Quadratic Algebraic Criterion -/

section DegreeBoundsAndAlgebraicCriterion

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma two_mul_finrank_left_le_of_only_two_gt_one [Finite E]
    {S T : Submodule F E} (hT2 : 2 ≤ Module.finrank F T)
    (honly : ∀ R ∈ linearSet E (S.prod T),
      1 < linearSetWeight E (S.prod T) R → R = ptZero E ∨ R = ptInfty E) :
    2 * Module.finrank F S ≤ Module.finrank F E := by
  have hfinF : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hfd : FiniteDimensional F E := Module.Finite.of_finite
  have hS_fin : Module.Finite F S := Module.Finite.of_finite
  have hT_fin : Module.Finite F T := Module.Finite.of_finite
  have hST_fin : Module.Finite F (S.prod T) := Module.Finite.equiv (prodSubmoduleEquiv S T).symm
  by_contra! hgt
  let bT : Module.Basis (Fin (Module.finrank F T)) F T := Module.finBasis F T
  let a₁ : E := bT ⟨0, by omega⟩
  let a₂ : E := bT ⟨1, by omega⟩
  have ha₁0 : a₁ ≠ 0 := Subtype.coe_injective.ne (bT.ne_zero ⟨0, by omega⟩)
  have ha₂0 : a₂ ≠ 0 := Subtype.coe_injective.ne (bT.ne_zero ⟨1, by omega⟩)
  have ha₁₂ : ∀ c : F, c • a₁ ≠ a₂ := by
    intro c hc
    have hrep := congrArg (fun x : T ↦ bT.repr x ⟨1, by omega⟩)
      (Subtype.ext hc : c • bT ⟨0, by omega⟩ = bT ⟨1, by omega⟩)
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, bT.repr_self, Finsupp.single_apply,
      Fin.ext_iff] at hrep
    norm_num at hrep
  let l₁ : E →ₗ[F] E := LinearMap.mulLeft F a₁
  let l₂ : E →ₗ[F] E := LinearMap.mulLeft F a₂
  have hl₁_inj : Function.Injective l₁ := fun x y h ↦ mul_left_cancel₀ ha₁0 h
  have hl₂_inj : Function.Injective l₂ := fun x y h ↦ mul_left_cancel₀ ha₂0 h
  let S₁ : Submodule F E := S.map l₁
  let S₂ : Submodule F E := S.map l₂
  have hS₁_dim : Module.finrank F S₁ = Module.finrank F S :=
    (Submodule.equivMapOfInjective l₁ hl₁_inj S).finrank_eq.symm
  have hS₂_dim : Module.finrank F S₂ = Module.finrank F S :=
    (Submodule.equivMapOfInjective l₂ hl₂_inj S).finrank_eq.symm
  have hinf_pos : 0 < Module.finrank F ↥(S₁ ⊓ S₂) := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
    have hsup : Module.finrank F ↥(S₁ ⊔ S₂) ≤ Module.finrank F E := Submodule.finrank_le _
    rw [hS₁_dim, hS₂_dim] at hgrass
    omega
  have hinf_ne : S₁ ⊓ S₂ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hinf_pos; omega
  obtain ⟨z, ⟨⟨s₁, hs₁, hzs₁⟩, ⟨s₂, hs₂, hzs₂⟩⟩, hz0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  change a₁ * s₁ = z at hzs₁
  change a₂ * s₂ = z at hzs₂
  have hs₁0 : s₁ ≠ 0 := fun h ↦ hz0 (by rw [← hzs₁, h, mul_zero])
  have hs₂0 : s₂ ≠ 0 := fun h ↦ hz0 (by rw [← hzs₂, h, mul_zero])
  let ξ : E := s₁ * a₂⁻¹
  have hξ0 : ξ ≠ 0 := mul_ne_zero hs₁0 (inv_ne_zero ha₂0)
  have hξa₂ : ξ * a₂ = s₁ := by
    simp [ξ, mul_assoc, inv_mul_cancel₀ ha₂0]
  have hξa₁ : ξ * a₁ = s₂ := by
    apply mul_right_cancel₀ ha₂0
    calc (ξ * a₁) * a₂ = (ξ * a₂) * a₁ := by ring
      _ = s₁ * a₁ := by rw [hξa₂]
      _ = z := by rw [mul_comm, hzs₁]
      _ = s₂ * a₂ := by rw [mul_comm, hzs₂]
  have ha₁_mem : a₁ ∈ S.comap (LinearMap.mulLeft F ξ) ⊓ T :=
    ⟨by change (LinearMap.mulLeft F ξ) a₁ ∈ S
        rw [LinearMap.mulLeft_apply, hξa₁]
        exact hs₂,
      (bT ⟨0, by omega⟩).2⟩
  have ha₂_mem : a₂ ∈ S.comap (LinearMap.mulLeft F ξ) ⊓ T :=
    ⟨by change (LinearMap.mulLeft F ξ) a₂ ∈ S
        rw [LinearMap.mulLeft_apply, hξa₂]
        exact hs₁,
      (bT ⟨1, by omega⟩).2⟩
  let Wξ := S.comap (LinearMap.mulLeft F ξ) ⊓ T
  have hli_a : LinearIndependent F ![a₁, a₂] :=
    (LinearIndependent.pair_iff' ha₁0).mpr ha₁₂
  have hspan_le : Submodule.span F (Set.range ![a₁, a₂]) ≤ Wξ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ha₁_mem
    · exact ha₂_mem
  have hwt_ge : 2 ≤ linearSetWeight E (S.prod T) (ptOne ξ) := by
    rw [linearSetWeight_prod_ptOne]
    have h2 : Module.finrank F (Submodule.span F (Set.range ![a₁, a₂])) = 2 := by
      rw [finrank_span_eq_card hli_a, Fintype.card_fin]
    exact h2 ▸ Submodule.finrank_mono hspan_le
  have hmem_ξ : ptOne ξ ∈ linearSet E (S.prod T) :=
    (linearSetWeight_pos_iff_mem_linearSet (S.prod T) (ptOne ξ)).mp (by omega)
  rcases honly (ptOne ξ) hmem_ξ (by omega) with h0 | hinf
  · exact ptOne_ne_ptZero ξ h0
  · exact hξ0 (ptOne_inj.mp (hinf.trans ptOne_zero_eq_ptInfty.symm))

/-- **Corollary 2.3 (`cor:UasUST`, NPSZ22 Corollary 4.3, generalized without `k ≤ n`)**: if
$L_U \subseteq \mathrm{PG}(1, q^n)$ of rank $k = s + t$ has distinct points $P \ne Q$ of weights
$s, t > 1$ and no other point of weight $> 1$, then $s \le n / 2$ and $t \le n / 2$ (expressed
without floor division as $2s \le n$ and $2t \le n$, which in particular forces $k \le n$).
Moreover, if $s + t = n$, then $2 \mid n$ and $s = t = n / 2$. -/
theorem finrank_le_half_of_only_two_gt_one [Finite E] {U : Submodule F (E × E)}
    {k s t : ℕ} (hk : Module.finrank F U = k)
    {P Q : ℙ E (E × E)} (hPQ : P ≠ Q)
    (hwP : linearSetWeight E U P = s) (hwQ : linearSetWeight E U Q = t)
    (hst : s + t = k) (hs1 : 1 < s) (ht1 : 1 < t)
    (honly : ∀ R ∈ linearSet E U, 1 < linearSetWeight E U R → R = P ∨ R = Q) :
    2 * s ≤ Module.finrank F E ∧ 2 * t ≤ Module.finrank F E ∧
      (k = Module.finrank F E →
        2 ∣ Module.finrank F E ∧ s = Module.finrank F E / 2 ∧ t = Module.finrank F E / 2) := by
  have hU_fin : Module.Finite F U := Module.Finite.of_finite
  have hsk : s ≤ k := by omega
  have hwQ' : linearSetWeight E U Q = k - s := by omega
  obtain ⟨e, S, T, hS_dim, hT_dim, heP, heQ, hW'_eq, hL_eq⟩ :=
    pglEquiv_prod_of_hasComplementaryWeights hk hPQ hwP hwQ'
  have honly_ST : ∀ R ∈ linearSet E (S.prod T),
      1 < linearSetWeight E (S.prod T) R → R = ptZero E ∨ R = ptInfty E := by
    intro R hRU hRwt
    have hmem : (mapEquiv e).symm R ∈ linearSet E U := by
      rw [← hL_eq] at hRU
      obtain ⟨R₀, hR₀, hRR₀⟩ := hRU
      have hR_eq : (mapEquiv e).symm R = R₀ := (Equiv.symm_apply_eq (mapEquiv e)).mpr hRR₀.symm
      exact hR_eq ▸ hR₀
    have hwt' : 1 < linearSetWeight E U ((mapEquiv e).symm R) := by
      have hinv := linearSetWeight_map_linearEquiv e U ((mapEquiv e).symm R)
      rw [Equiv.apply_symm_apply, hW'_eq] at hinv
      omega
    rcases honly _ hmem hwt' with hRP | hRQ
    · left; rw [← heP, ← hRP, Equiv.apply_symm_apply]
    · right; rw [← heQ, ← hRQ, Equiv.apply_symm_apply]
  have hs_le : 2 * s ≤ Module.finrank F E := by
    rw [← hS_dim]
    exact two_mul_finrank_left_le_of_only_two_gt_one (by omega : 2 ≤ Module.finrank F T) honly_ST
  let sw : (E × E) ≃ₗ[E] (E × E) := LinearEquiv.prodComm E E E
  have hsw_prod : (S.prod T).map (sw.restrictScalars F).toLinearMap = T.prod S := by
    ext ⟨y, x⟩
    simp only [Submodule.mem_map, Submodule.mem_prod, LinearEquiv.coe_coe,
      LinearEquiv.restrictScalars_apply, sw, LinearEquiv.prodComm_apply]
    exact ⟨fun ⟨⟨a, b⟩, ⟨ha, hb⟩, h⟩ ↦ by
        have h1 : b = y := congrArg Prod.fst h
        have h2 : a = x := congrArg Prod.snd h
        exact ⟨h1 ▸ hb, h2 ▸ ha⟩,
      fun ⟨hy, hx⟩ ↦ ⟨(x, y), ⟨hx, hy⟩, rfl⟩⟩
  have hsw_zero : mapEquiv sw (ptZero E) = ptInfty E := by
    rw [ptZero_def, ptInfty_def, mapEquiv_mk]
    exact (mk_eq_mk_iff' E _ _ _ _).mpr ⟨1, by simp [sw]⟩
  have hsw_infty : mapEquiv sw (ptInfty E) = ptZero E := by
    rw [ptZero_def, ptInfty_def, mapEquiv_mk]
    exact (mk_eq_mk_iff' E _ _ _ _).mpr ⟨1, by simp [sw]⟩
  have honly_TS : ∀ R ∈ linearSet E (T.prod S),
      1 < linearSetWeight E (T.prod S) R → R = ptZero E ∨ R = ptInfty E := by
    intro R hRU hRwt
    have hmem : (mapEquiv sw).symm R ∈ linearSet E (S.prod T) := by
      rw [← hsw_prod, ← linearSet_map_linearEquiv] at hRU
      obtain ⟨R₀, hR₀, hRR₀⟩ := hRU
      have hR_eq : (mapEquiv sw).symm R = R₀ := (Equiv.symm_apply_eq (mapEquiv sw)).mpr hRR₀.symm
      exact hR_eq ▸ hR₀
    have hwt' : 1 < linearSetWeight E (S.prod T) ((mapEquiv sw).symm R) := by
      have hinv := linearSetWeight_map_linearEquiv sw (S.prod T) ((mapEquiv sw).symm R)
      rw [Equiv.apply_symm_apply, hsw_prod] at hinv
      omega
    rcases honly_ST _ hmem hwt' with hR0 | hRinf
    · right; rw [← hsw_zero, ← hR0, Equiv.apply_symm_apply]
    · left; rw [← hsw_infty, ← hRinf, Equiv.apply_symm_apply]
  have ht_le : 2 * t ≤ Module.finrank F E := by
    have ht_eq : Module.finrank F T = t := by omega
    rw [← ht_eq]
    exact two_mul_finrank_left_le_of_only_two_gt_one (by omega : 2 ≤ Module.finrank F S) honly_TS
  refine ⟨hs_le, ht_le, fun hkn ↦ ?_⟩
  have hn : Module.finrank F E = 2 * s := by omega
  have hst_eq : s = t := by omega
  refine ⟨⟨s, hn⟩, ?_, ?_⟩
  · omega
  · omega

/-- **Theorem 2.4 (`th:relationfandg`, NPSZ22 Theorem 4.6)**: let $E / K / F$ be a tower of finite
fields with $[E : K] = 2$ and $[K : F] = t$ (so $[E : F] = 2t$), and let $L_W$ be an
$F$-linear set of rank $2t$ in $\mathbb{P}_E(E \times E)$ admitting two distinct points $P \ne Q$
of weight $t$. Then $L_W$ is $\mathrm{PGL}(2, E)$-equivalent to $L_U$ for
$U = T_{g, \eta} \times S_{f, \xi}$, where $\eta, \xi \in E \setminus K$,
$\xi^2 = a\xi + b$, $\eta = A\xi + B$ ($a, b, A, B \in K$), and $f, g : K \to_F K$.
Moreover, $P$ and $Q$ are the only points of $L_W$ of weight $> 1$ if and only if for every
$(\alpha_0, \alpha_1) \in K \times K \setminus \{(0, 0)\}$, equation
$$f(\alpha_0 v) + f(\alpha_1 A b g(v)) + f(\alpha_0 B g(v)) =
  \alpha_1 v + \alpha_0 A g(v) + \alpha_1 A a g(v) + \alpha_1 B g(v)$$
has at most $|F|$ solutions $v \in K$. -/
theorem exists_eq_offsetGraphSubmodule_prod_and_weight_le_one_iff {K : Type*} [Field K]
    [Algebra F K] [Algebra K E] [IsScalarTower F K E] [Finite F] [Finite E]
    (hKE : Module.finrank K E = 2) {W : Submodule F (E × E)}
    (hW : Module.finrank F W = Module.finrank F E)
    {P Q : ℙ E (E × E)} (hPQ : P ≠ Q)
    (hwP : linearSetWeight E W P = Module.finrank F K)
    (hwQ : linearSetWeight E W Q = Module.finrank F K) :
    ∃ (e : (E × E) ≃ₗ[E] (E × E)) (η ξ : E) (a b A B : K) (f g : K →ₗ[F] K),
      η ∉ Set.range (algebraMap K E) ∧ ξ ∉ Set.range (algebraMap K E) ∧
      ξ ^ 2 = algebraMap K E a * ξ + algebraMap K E b ∧
      η = algebraMap K E A * ξ + algebraMap K E B ∧
      mapEquiv e P = ptZero E ∧ mapEquiv e Q = ptInfty E ∧
      W.map (e.restrictScalars F).toLinearMap =
        (offsetGraphSubmodule g η).prod (offsetGraphSubmodule f ξ) ∧
      mapEquiv e '' linearSet E W =
        linearSet E ((offsetGraphSubmodule g η).prod (offsetGraphSubmodule f ξ)) ∧
      ((∀ R ∈ linearSet E W, 1 < linearSetWeight E W R → R = P ∨ R = Q) ↔
        ∀ α₀ α₁ : K, (α₀, α₁) ≠ (0, 0) →
          {v : K | f (α₀ * v) + f (α₁ * A * b * g v) + f (α₀ * B * g v) =
            α₁ * v + α₀ * A * g v + α₁ * A * a * g v + α₁ * B * g v}.ncard ≤
            Nat.card F) := by
  have hfinK : Finite K := Finite.of_injective _ (algebraMap K E).injective
  have hfdFK : FiniteDimensional F K := Module.Finite.of_finite
  have hfdKE : FiniteDimensional K E := Module.Finite.of_finite
  have hfdFE : FiniteDimensional F E := Module.Finite.of_finite
  have hW_fin : Module.Finite F W := Module.Finite.of_finite
  have hn2t : Module.finrank F E = 2 * Module.finrank F K := by
    rw [← Module.finrank_mul_finrank F K E, hKE, mul_comm]
  have hwQ' : linearSetWeight E W Q = Module.finrank F E - Module.finrank F K := by omega
  obtain ⟨e, T', S', hT'_dim, hS'_dim, heP, heQ, hW'_eq, hL_eq⟩ :=
    pglEquiv_prod_of_hasComplementaryWeights hW hPQ hwP hwQ'
  have hS'_dim' : Module.finrank F S' = Module.finrank F K := by omega
  obtain ⟨η, hη, g, rfl⟩ := exists_notMem_range_and_eq_offsetGraphSubmodule hKE hT'_dim
  obtain ⟨ξ, hξ, f, rfl⟩ := exists_notMem_range_and_eq_offsetGraphSubmodule hKE hS'_dim'
  have hquad : Algebra.IsQuadraticExtension K E := ⟨hKE⟩
  obtain ⟨a, b, hξ_sq⟩ := Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul
    K E hξ (ξ ^ 2)
  obtain ⟨A, B, hη_eq⟩ := Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul
    K E hξ η
  have hξ_sq' : ξ ^ 2 = algebraMap K E a * ξ + algebraMap K E b := by
    rw [hξ_sq]; ring
  have hη_eq' : η = algebraMap K E A * ξ + algebraMap K E B := by
    rw [hη_eq]; ring
  refine ⟨e, η, ξ, a, b, A, B, f, g, hη, hξ, hξ_sq', hη_eq', heP, heQ, hW'_eq, hL_eq, ?_⟩
  let U : Submodule F (E × E) := (offsetGraphSubmodule g η).prod (offsetGraphSubmodule f ξ)
  have hU_fin : Module.Finite F U := Module.Finite.of_finite
  have hli_ξ : LinearIndependent K ![(1 : E), ξ] :=
    (TauCeti.linearIndependent_one_iff_notMem_range_algebraMap K E).mpr hξ
  let solSub (α₀ α₁ : K) : Submodule F K :=
    { carrier := {v : K | f (α₀ * v) + f (α₁ * A * b * g v) + f (α₀ * B * g v) =
        α₁ * v + α₀ * A * g v + α₁ * A * a * g v + α₁ * B * g v}
      zero_mem' := by simp
      add_mem' := fun {v₁ v₂} hv₁ hv₂ ↦ by
        simp only [Set.mem_ofPred_eq] at hv₁ hv₂ ⊢
        simp only [mul_add, map_add]
        linear_combination hv₁ + hv₂
      smul_mem' := fun c {v} hv ↦ by
        simp only [Set.mem_ofPred_eq] at hv ⊢
        have hc_smul : ∀ (r x : K), r * (c • x) = c • (r * x) := fun r x ↦ by
          rw [Algebra.smul_def, Algebra.smul_def]
          ring
        have hgc : g (c • v) = c • g v := map_smul g c v
        simp only [hgc, hc_smul, map_smul]
        have hrhs := congrArg (c • ·) hv
        simp only [smul_add] at hrhs ⊢
        exact hrhs }
  have hwt_sol : ∀ α₀ α₁ : K, (α₀, α₁) ≠ (0, 0) →
      linearSetWeight E U (ptSlash (algebraMap K E α₀ + algebraMap K E α₁ * ξ)) =
        Module.finrank F (solSub α₀ α₁) := by
    intro α₀ α₁ hα_ne
    let α : E := algebraMap K E α₀ + algebraMap K E α₁ * ξ
    have hα0 : α ≠ 0 := by
      intro h0
      have hcomb : α₀ • (1 : E) + α₁ • ξ = 0 := by
        simpa [α, Algebra.smul_def] using h0
      have hc := Fintype.linearIndependent_iff.mp hli_ξ ![α₀, α₁]
        (by simpa [Fin.sum_univ_two] using hcomb)
      exact hα_ne (Prod.ext (hc 0) (hc 1))
    rw [linearSetWeight_def, ptSlash_def, submodule_mk]
    have hexpand : ∀ v u : K,
        α * offsetGraphMap g η v = offsetGraphMap f ξ u ↔
          (u = α₀ * v + α₀ * B * g v + α₁ * A * b * g v ∧
            f u = α₁ * v + α₀ * A * g v + α₁ * A * a * g v + α₁ * B * g v) := by
      intro v u
      have hLHS : α * offsetGraphMap g η v =
          algebraMap K E (α₀ * v + α₀ * B * g v + α₁ * A * b * g v) +
            algebraMap K E (α₁ * v + α₀ * A * g v + α₁ * A * a * g v + α₁ * B * g v) * ξ := by
        rw [offsetGraphMap_apply]
        rw [hη_eq']
        simp only [map_add, map_mul]
        linear_combination (algebraMap K E α₁ * algebraMap K E A * algebraMap K E (g v)) * hξ_sq'
      have hRHS : offsetGraphMap f ξ u = algebraMap K E u + algebraMap K E (f u) * ξ := by
        rw [offsetGraphMap_apply]; ring
      rw [hLHS, hRHS]
      constructor
      · intro heq
        have hdiff :
            ((α₀ * v + α₀ * B * g v + α₁ * A * b * g v) - u) • (1 : E) +
              ((α₁ * v + α₀ * A * g v + α₁ * A * a * g v + α₁ * B * g v) - f u) • ξ = 0 := by
          simp only [Algebra.smul_def, map_sub, mul_one, sub_mul]
          linear_combination heq
        have hc := Fintype.linearIndependent_iff.mp hli_ξ
          ![((α₀ * v + α₀ * B * g v + α₁ * A * b * g v) - u),
            ((α₁ * v + α₀ * A * g v + α₁ * A * a * g v + α₁ * B * g v) - f u)]
          (by simpa [Fin.sum_univ_two] using hdiff)
        exact ⟨(sub_eq_zero.mp (hc 0)).symm, (sub_eq_zero.mp (hc 1)).symm⟩
      · rintro ⟨hu, hfu⟩
        rw [← hu, ← hfu]
    let φMap : solSub α₀ α₁ →ₗ[F] ↥(((E ∙ ((1 : E), α)).restrictScalars F) ⊓ U) :=
      { toFun := fun v ↦ ⟨(offsetGraphMap g η v.1, α * offsetGraphMap g η v.1), ⟨by
          change (offsetGraphMap g η v.1, α * offsetGraphMap g η v.1) ∈ E ∙ ((1 : E), α)
          rw [Submodule.mem_span_singleton]
          exact ⟨offsetGraphMap g η v.1, Prod.ext (by simp) (by simp [mul_comm])⟩,
          Submodule.mem_prod.mpr
            ⟨mem_offsetGraphSubmodule_iff.mpr ⟨v.1, by rw [offsetGraphMap_apply]⟩,
              mem_offsetGraphSubmodule_iff.mpr <| by
                let u : K := α₀ * v.1 + α₀ * B * g v.1 + α₁ * A * b * g v.1
                refine ⟨u, ?_⟩
                rw [← offsetGraphMap_apply]
                symm
                refine (hexpand v.1 u).mpr ⟨rfl, ?_⟩
                have hv := v.2
                change f (α₀ * v.1) + f (α₁ * A * b * g v.1) + f (α₀ * B * g v.1) =
                  α₁ * v.1 + α₀ * A * g v.1 + α₁ * A * a * g v.1 + α₁ * B * g v.1 at hv
                have hfu :
                    f u = f (α₀ * v.1) + f (α₁ * A * b * g v.1) + f (α₀ * B * g v.1) := by
                  dsimp only [u]; simp only [map_add]; ring
                rw [hfu, hv]⟩⟩⟩
        map_add' := fun v₁ v₂ ↦ Subtype.ext (Prod.ext (map_add _ _ _) (by
          change α * offsetGraphMap g η (v₁.1 + v₂.1) =
            α * offsetGraphMap g η v₁.1 + α * offsetGraphMap g η v₂.1
          rw [map_add, mul_add]))
        map_smul' := fun c v ↦ Subtype.ext (Prod.ext (map_smul _ _ _) (by
          change α * offsetGraphMap g η (c • v.1) = c • (α * offsetGraphMap g η v.1)
          rw [map_smul, Algebra.smul_def, Algebra.smul_def]
          ring)) }
    have hφ_inj : Function.Injective φMap := by
      intro v₁ v₂ h
      have hx : offsetGraphMap g η v₁.1 = offsetGraphMap g η v₂.1 :=
        congrArg (fun p ↦ (p.1 : E × E).1) h
      exact Subtype.ext (offsetGraphMap_injective hη hx)
    have hφ_surj : Function.Surjective φMap := by
      rintro ⟨⟨x, y⟩, hp⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hp.1
      have hc1 : c = x := by simpa using congrArg Prod.fst hc
      have hc2 : α * x = y := by simpa [hc1, mul_comm] using congrArg Prod.snd hc
      have hpU := Submodule.mem_prod.mp hp.2
      obtain ⟨v, hv⟩ := mem_offsetGraphSubmodule_iff.mp hpU.1
      obtain ⟨u, hu⟩ := mem_offsetGraphSubmodule_iff.mp hpU.2
      rw [← offsetGraphMap_apply] at hv hu
      have heq : α * offsetGraphMap g η v = offsetGraphMap f ξ u := by
        rw [hv, hc2, hu]
      obtain ⟨hu1, hu2⟩ := (hexpand v u).mp heq
      have hv_mem : v ∈ solSub α₀ α₁ := by
        change f (α₀ * v) + f (α₁ * A * b * g v) + f (α₀ * B * g v) =
          α₁ * v + α₀ * A * g v + α₁ * A * a * g v + α₁ * B * g v
        have hfu : f u = f (α₀ * v) + f (α₁ * A * b * g v) + f (α₀ * B * g v) := by
          rw [hu1]; simp only [map_add]; ring
        rw [← hfu, hu2]
      refine ⟨⟨v, hv_mem⟩, Subtype.ext (Prod.ext hv ?_)⟩
      change α * offsetGraphMap g η v = y
      rw [hv, hc2]
    exact (LinearEquiv.ofBijective φMap ⟨hφ_inj, hφ_surj⟩).finrank_eq.symm
  have hiff_U : (∀ R ∈ linearSet E W, 1 < linearSetWeight E W R → R = P ∨ R = Q) ↔
      (∀ R ∈ linearSet E U, 1 < linearSetWeight E U R → R = ptZero E ∨ R = ptInfty E) := by
    refine ⟨fun h R hRU hwt ↦ ?_, fun h R hRW hwt ↦ ?_⟩
    · have hmem : (mapEquiv e).symm R ∈ linearSet E W := by
        rw [← hL_eq] at hRU
        obtain ⟨R₀, hR₀, hRR₀⟩ := hRU
        have hR_eq : (mapEquiv e).symm R = R₀ := (Equiv.symm_apply_eq (mapEquiv e)).mpr hRR₀.symm
        exact hR_eq ▸ hR₀
      have hwt' : 1 < linearSetWeight E W ((mapEquiv e).symm R) := by
        have hinv := linearSetWeight_map_linearEquiv e W ((mapEquiv e).symm R)
        rw [Equiv.apply_symm_apply, hW'_eq] at hinv
        dsimp only [U] at hwt
        omega
      rcases h _ hmem hwt' with hRP | hRQ
      · left; rw [← heP, ← hRP, Equiv.apply_symm_apply]
      · right; rw [← heQ, ← hRQ, Equiv.apply_symm_apply]
    · have hmem : mapEquiv e R ∈ linearSet E U := by
        rw [← hL_eq]
        exact Set.mem_image_of_mem _ hRW
      have hwt' : 1 < linearSetWeight E U (mapEquiv e R) := by
        have hinv := linearSetWeight_map_linearEquiv e W R
        rw [hW'_eq] at hinv
        dsimp only [U]
        omega
      rcases h _ hmem hwt' with hR0 | hRinf
      · left; exact (mapEquiv e).injective (hR0.trans heP.symm)
      · right; exact (mapEquiv e).injective (hRinf.trans heQ.symm)
  rw [hiff_U]
  constructor
  · intro h α₀ α₁ hα_ne
    let α : E := algebraMap K E α₀ + algebraMap K E α₁ * ξ
    let Sα : Submodule F K := solSub α₀ α₁
    have hSα_fin : Module.Finite F Sα := Module.Finite.of_finite
    have hSα_finite : Finite Sα := Module.finite_of_finite F
    have hcard : (solSub α₀ α₁ : Set K).ncard = Nat.card F ^ Module.finrank F (solSub α₀ α₁) := by
      rw [← Nat.card_coe_set_eq]
      exact Module.natCard_eq_pow_finrank (K := F) (V := Sα)
    change (solSub α₀ α₁ : Set K).ncard ≤ Nat.card F
    rw [hcard, ← hwt_sol α₀ α₁ hα_ne]
    by_cases hle1 : linearSetWeight E U (ptSlash α) ≤ 1
    · simpa using Nat.pow_le_pow_right (Nat.one_le_of_lt (Finite.one_lt_card (α := F))) hle1
    · have hmem : ptSlash α ∈ linearSet E U :=
        (linearSetWeight_pos_iff_mem_linearSet U (ptSlash α)).mp (by omega)
      rcases h (ptSlash α) hmem (by omega) with h0 | hinf
      · exfalso
        have hα0 : α = 0 := ptSlash_inj.mp (h0.trans ptSlash_zero_eq_ptZero.symm)
        have hcomb : α₀ • (1 : E) + α₁ • ξ = 0 := by simpa [α, Algebra.smul_def] using hα0
        have hc := Fintype.linearIndependent_iff.mp hli_ξ ![α₀, α₁]
          (by simpa [Fin.sum_univ_two] using hcomb)
        exact hα_ne (Prod.ext (hc 0) (hc 1))
      · exact (ptSlash_ne_ptInfty α hinf).elim
  · intro hall R hRU hRwt
    by_cases hRinf : R = ptInfty E
    · exact Or.inr hRinf
    · obtain ⟨α, rfl⟩ := exists_ptSlash_eq_of_ne_ptInfty hRinf
      by_cases hα0 : α = 0
      · subst hα0; exact Or.inl ptSlash_zero_eq_ptZero
      · exfalso
        obtain ⟨α₁, α₀, hα_eq⟩ :=
          Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul K E hξ α
        have hα_ne : (α₀, α₁) ≠ (0, 0) := by
          intro hpair
          have h0 : α₀ = 0 := congrArg Prod.fst hpair
          have h1 : α₁ = 0 := congrArg Prod.snd hpair
          apply hα0
          rw [hα_eq, h0, h1, map_zero, zero_mul, add_zero]
        have hbound : (solSub α₀ α₁ : Set K).ncard ≤ Nat.card F := hall α₀ α₁ hα_ne
        let Sα : Submodule F K := solSub α₀ α₁
        have hSα_fin : Module.Finite F Sα := Module.Finite.of_finite
        have hSα_finite : Finite Sα := Module.finite_of_finite F
        have hcard : (solSub α₀ α₁ : Set K).ncard =
            Nat.card F ^ Module.finrank F (solSub α₀ α₁) := by
          rw [← Nat.card_coe_set_eq]
          exact Module.natCard_eq_pow_finrank (K := F) (V := Sα)
        have hpow : Nat.card F ^ Module.finrank F (solSub α₀ α₁) ≤ Nat.card F ^ 1 := by
          simpa [hcard] using hbound
        have hdim_le : Module.finrank F (solSub α₀ α₁) ≤ 1 :=
          (Nat.pow_le_pow_iff_right (Finite.one_lt_card (α := F))).mp hpow
        have hwt := hwt_sol α₀ α₁ hα_ne
        rw [← hα_eq] at hwt
        omega

/-- Companion to `exists_eq_offsetGraphSubmodule_prod_and_weight_le_one_iff` (**Theorem 2.4**,
`th:relationfandg`, NPSZ22 Theorem 4.6) that additionally exhibits the literal $q$-linearized
polynomials $p_f, p_g \in \mathcal{L}_{t, q} \subseteq K[X]$ ($q = |F|$, $t = [K : F]$,
$\deg p_f, \deg p_g < q^t$) representing $f$ and $g$ on $K$. -/
theorem exists_eq_offsetGraphSubmodule_prod_qLinearized_and_weight_le_one_iff {K : Type*} [Field K]
    [Algebra F K] [Algebra K E] [IsScalarTower F K E] [Finite F] [Finite E]
    (hKE : Module.finrank K E = 2) {W : Submodule F (E × E)}
    (hW : Module.finrank F W = Module.finrank F E)
    {P Q : ℙ E (E × E)} (hPQ : P ≠ Q)
    (hwP : linearSetWeight E W P = Module.finrank F K)
    (hwQ : linearSetWeight E W Q = Module.finrank F K) :
    ∃ (e : (E × E) ≃ₗ[E] (E × E)) (η ξ : E) (a b A B : K) (f g : K →ₗ[F] K)
      (pf pg : K[X]),
      pf.IsQLinearized (Nat.card F) ∧ pg.IsQLinearized (Nat.card F) ∧
      pf.degree < (Nat.card F ^ Module.finrank F K : ℕ) ∧
      pg.degree < (Nat.card F ^ Module.finrank F K : ℕ) ∧
      (∀ x : K, f x = pf.eval x) ∧ (∀ x : K, g x = pg.eval x) ∧
      η ∉ Set.range (algebraMap K E) ∧ ξ ∉ Set.range (algebraMap K E) ∧
      ξ ^ 2 = algebraMap K E a * ξ + algebraMap K E b ∧
      η = algebraMap K E A * ξ + algebraMap K E B ∧
      mapEquiv e P = ptZero E ∧ mapEquiv e Q = ptInfty E ∧
      W.map (e.restrictScalars F).toLinearMap =
        (offsetGraphSubmodule g η).prod (offsetGraphSubmodule f ξ) ∧
      mapEquiv e '' linearSet E W =
        linearSet E ((offsetGraphSubmodule g η).prod (offsetGraphSubmodule f ξ)) ∧
      ((∀ R ∈ linearSet E W, 1 < linearSetWeight E W R → R = P ∨ R = Q) ↔
        ∀ α₀ α₁ : K, (α₀, α₁) ≠ (0, 0) →
          {v : K | f (α₀ * v) + f (α₁ * A * b * g v) + f (α₀ * B * g v) =
            α₁ * v + α₀ * A * g v + α₁ * A * a * g v + α₁ * B * g v}.ncard ≤
            Nat.card F) := by
  have hfinK : Finite K := Finite.of_injective _ (algebraMap K E).injective
  obtain ⟨e, η, ξ, a, b, A, B, f, g, hη, hξ, hξ_sq, hη_eq, heP, heQ, hW'_eq, hL_eq, hiff⟩ :=
    exists_eq_offsetGraphSubmodule_prod_and_weight_le_one_iff hKE hW hPQ hwP hwQ
  obtain ⟨gf, ⟨hgf_deg, hgf_eval⟩, _⟩ := LinearMap.existsUnique_qLinearizedMap_eval_eq f
  obtain ⟨gg, ⟨hgg_deg, hgg_eval⟩, _⟩ := LinearMap.existsUnique_qLinearizedMap_eval_eq g
  have hdeg_bound : ∀ p : K[X], p.degree < Module.finrank F K →
      (Polynomial.qLinearizedMap K (Nat.card F) p).degree <
        (Nat.card F ^ Module.finrank F K : ℕ) := by
    intro p hp_deg
    by_cases hp0 : p = 0
    · subst hp0
      simp only [map_zero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have hp_nat : p.natDegree < Module.finrank F K :=
        (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp_deg
      rw [Polynomial.degree_qLinearizedMap (Finite.one_lt_card (α := F)) hp0]
      exact WithBot.coe_lt_coe.mpr
        (Nat.pow_lt_pow_right (Finite.one_lt_card (α := F)) hp_nat)
  exact ⟨e, η, ξ, a, b, A, B, f, g,
    Polynomial.qLinearizedMap K (Nat.card F) gf,
    Polynomial.qLinearizedMap K (Nat.card F) gg,
    Polynomial.isQLinearized_qLinearizedMap (Nat.card F) gf,
    Polynomial.isQLinearized_qLinearizedMap (Nat.card F) gg,
    hdeg_bound gf hgf_deg, hdeg_bound gg hgg_deg, hgf_eval, hgg_eval,
    hη, hξ, hξ_sq, hη_eq, heP, heQ, hW'_eq, hL_eq, hiff⟩

end DegreeBoundsAndAlgebraicCriterion

end Papers.arxiv_2511_20057
