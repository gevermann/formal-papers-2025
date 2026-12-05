module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, Iryna Kashuba,
   "Derivations of Lie Algebras of Vector Fields in Infinitely Many Variables",
   arXiv:2507.04541, https://arxiv.org/abs/2507.04541. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04541.Defs
public import Papers.arxiv_2507_04541.SlInfModules
public import Papers.arxiv_2507_04541.DerivationsWX
public import Papers.arxiv_2507_04541.DerivationsWInf
public import TauCeti.Algebra.Lie.Cohomology.LowDegree

import PaperLib.Algebra.Lie.OuterDerivation.Complete
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Chevalley–Eilenberg Cohomology Statements, Subalgebra Identities, and Non-Vacuity Witnesses

This module supplements `SlInfModules`, `DerivationsWInf`, and `DerivationsWX` with:

1. **Chevalley–Eilenberg $H^1 = 0$ forms** (`lemma4_firstCohomology_slN_subsingleton`,
   `lemma5_firstCohomology_slInf_deg_subsingleton`, `lemma6_firstCohomology_slInf_subsingleton`,
   `lemma8_firstCohomology_lSub_subsingleton`) matching
   `TauCeti.LieModule.Cohomology.firstCohomology`.
2. **Subalgebra characterizations** (`glInf_toSubmodule_eq_span`, `glInf_lie_mem_slInf`,
   `slInf_lie_glInf_mem`, `slInf_eq_derived_glInf`, `lSub_toSubmodule_eq_sup`,
   `lemma10_eq_zero_of_vanish_partial_and_glInf`) verifying
   $\mathfrak{sl}_\infty(\mathbb{F}) =
     [\mathfrak{gl}_\infty(\mathbb{F}), \mathfrak{gl}_\infty(\mathbb{F})]$,
   that $\mathfrak{sl}_\infty(\mathbb{F})$ is an ideal in $\mathfrak{gl}_\infty(\mathbb{F})$, and
   that $L = \sum_i \mathbb{F} \partial_i + \mathfrak{gl}_\infty(\mathbb{F})$.
3. **Strict inclusions and intended-domain witnesses over `ℚ`** (`eulerDeriv`, `wInf_lt_wFin`,
   `wFin_lt_wX`, `exists_outer_derivation_wInf`, `swap01_mem_autFinPolyX`) proving the strict
   hierarchy
   $W_\infty(\mathbb{Q}) \subsetneq W_{\mathrm{fin}}(\mathbb{Q}) \subsetneq W_X(\mathbb{Q})$,
   that not all derivations of $W_\infty(\mathbb{Q})$ are inner, and nontrivial inhabitation of
   `AutFinPolyX ℚ`.

All declarations are proved under standard Lean axioms.

## Source correspondence

Formalizes the Chevalley–Eilenberg cohomology formulations of `\label{Lemma4}`, and
`\label{Lemma8}`, the structural remarks of Section 1 and Section 2 (lines
61–66, 85, 90, 111, 336–339, 498–502), and non-vacuity checks over `ℚ` for
`new_paper1-3.tex` (`arXiv:2507.04541`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_04541

open scoped BigOperators Papers.arxiv_2507_04541

/-! ### Chevalley–Eilenberg $H^1 = 0$ Statements for Lemmas 4, 5, 6, and 8 -/

private theorem subsingleton_firstCohomology_of_forall_exists_inner
    {F L M : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    [AddCommGroup M] [Module F M] [LieRingModule L M] [LieModule F L M]
    (h : ∀ d : LieDerivation F L M, ∃ m : M, LieDerivation.inner F L M m = d) :
    Subsingleton (TauCeti.LieModule.Cohomology.firstCohomology F L M) := by
  rw [TauCeti.LieModule.Cohomology.subsingleton_firstCohomology_iff]
  intro f
  obtain ⟨m, hm⟩ := h ((LieDerivation.equivOneCocycle F L M).symm f)
  refine ⟨m, Subtype.ext (LinearMap.ext fun x ↦ ?_)⟩
  have hx := LieDerivation.congr_fun hm x
  rw [LieDerivation.inner_apply_apply, LieDerivation.equivOneCocycle_symm_apply] at hx
  rw [TauCeti.LieModule.Cohomology.d₀₁Cocycle_coe, TauCeti.LieModule.Cohomology.d₀₁_apply]
  exact hx

/-- Lemma 4 in Chevalley–Eilenberg cohomology form:
$H^1(\mathfrak{sl}_n(\mathbb{F}), \widetilde{W}_k) = 0$ for $n \ge 2$ and $-1 \le k$. -/
theorem lemma4_firstCohomology_slN_subsingleton {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (hn : 2 ≤ n) {k : ℤ} (hk : -1 ≤ k) :
    Subsingleton (TauCeti.LieModule.Cohomology.firstCohomology F (slN F n) (WtildeDeg F k)) :=
  subsingleton_firstCohomology_of_forall_exists_inner (lemma4_firstCohomology_slN_eq_zero hn hk)

/-- Lemma 5 in Chevalley–Eilenberg cohomology form:
$H^1(\mathfrak{sl}_\infty(\mathbb{F}), \widetilde{W}_k) = 0$ for $-1 \le k$. -/
theorem lemma5_firstCohomology_slInf_deg_subsingleton {F : Type*} [Field F] [CharZero F]
    {k : ℤ} (hk : -1 ≤ k) :
    Subsingleton
      (TauCeti.LieModule.Cohomology.firstCohomology F (slInf F) (WtildeDeg F k)) :=
  subsingleton_firstCohomology_of_forall_exists_inner
    (lemma5_firstCohomology_slInf_deg_eq_zero hk)

/-- Lemma 6 in Chevalley–Eilenberg cohomology form:
$H^1(\mathfrak{sl}_\infty(\mathbb{F}), \widetilde{W}) = 0$. -/
theorem lemma6_firstCohomology_slInf_subsingleton {F : Type*} [Field F] [CharZero F] :
    Subsingleton (TauCeti.LieModule.Cohomology.firstCohomology F (slInf F) (Wtilde F)) :=
  subsingleton_firstCohomology_of_forall_exists_inner lemma6_firstCohomology_slInf_eq_zero

/-- Lemma 8 in Chevalley–Eilenberg cohomology form:
$H^1(L, \widetilde{W}_X) = 0$. -/
theorem lemma8_firstCohomology_lSub_subsingleton {F : Type*} [Field F] [CharZero F] :
    Subsingleton
      (TauCeti.LieModule.Cohomology.firstCohomology F (LSub F) (WtildeXLieSubmodule F)) :=
  subsingleton_firstCohomology_of_forall_exists_inner lemma8_firstCohomology_lSub_eq_zero

/-! ### Subalgebra Characterizations for `slInf` and `LSub` -/

private theorem lie_elemVecWInf {F : Type*} [Field F] (i j k l : ℕ) :
    ⁅elemVecWInf F i j, elemVecWInf F k l⁆ =
      (if j = k then elemVecWInf F i l else 0) -
        (if l = i then elemVecWInf F k j else 0) := by
  refine Subtype.ext ?_
  rw [LieSubalgebra.coe_bracket, elemVecWInf_coe, elemVecWInf_coe, lie_elemVec_elemVec]
  split_ifs <;> simp [elemVecWInf_coe]

private theorem elemVecWInf_sub_eq_cartan {F : Type*} [Field F] (i j : ℕ) :
    elemVecWInf F i i - elemVecWInf F j j = cartanVecWInf F i j :=
  Subtype.ext (wx_ext fun r ↦ by simp [elemVecWInf_coe, cartanVecWInf_coe])

private theorem lie_elemVecWInf_mem_slInf {F : Type*} [Field F] (i j k l : ℕ) :
    ⁅elemVecWInf F i j, elemVecWInf F k l⁆ ∈ slInf F := by
  rw [lie_elemVecWInf]
  by_cases hjk : j = k <;> by_cases hli : l = i
  · subst hjk; subst hli
    simp only [↓reduceIte, elemVecWInf_sub_eq_cartan]
    exact cartanVecWInf_mem_slInf _ _
  · simp only [hjk, ↓reduceIte, hli, sub_zero]
    exact elemVecWInf_mem_slInf (fun h ↦ hli h.symm)
  · simp only [hjk, ↓reduceIte, hli, zero_sub]
    exact (slInf F).neg_mem (elemVecWInf_mem_slInf (fun h ↦ hjk h.symm))
  · simp [hjk, hli]

private theorem lie_partialOpWInf_partialOpWInf {F : Type*} [Field F] (i j : ℕ) :
    ⁅partialOpWInf F i, partialOpWInf F j⁆ = 0 := by
  refine Subtype.ext (wx_ext fun k ↦ ?_)
  rw [LieSubalgebra.coe_bracket, partialOpWInf_coe, partialOpWInf_coe, lie_wx_X]
  simp [partialOp_X]; split_ifs <;> simp

private theorem lie_partialOpWInf_elemVecWInf {F : Type*} [Field F] (i p q : ℕ) :
    ⁅partialOpWInf F i, elemVecWInf F p q⁆ =
      if i = p then partialOpWInf F q else 0 := by
  refine Subtype.ext (wx_ext fun k ↦ ?_)
  rw [LieSubalgebra.coe_bracket, partialOpWInf_coe, elemVecWInf_coe, lie_wx_X]
  have h1 : partialOp (F := F) i (elemVec (F := F) p q (MvPolynomial.X k)) =
      if k = q then (if i = p then 1 else 0) else 0 := by
    rw [elemVec_X]
    by_cases hkq : k = q
    · simp only [hkq, ↓reduceIte]; exact partialOp_X i p
    · simp [hkq, Derivation.map_zero]
  have h2 : elemVec (F := F) p q (partialOp (F := F) i (MvPolynomial.X k)) = 0 := by
    rw [partialOp_X]
    split_ifs <;> simp [Derivation.map_one_eq_zero, Derivation.map_zero]
  rw [h1, h2, sub_zero]
  by_cases hip : i = p <;> by_cases hkq : k = q <;> simp [hip, hkq, Ne.symm]

/-- As an `F`-vector space, `glInf F` is the linear span of the elementary vector fields
`elemVecWInf F i j`. -/
theorem glInf_toSubmodule_eq_span (F : Type*) [Field F] :
    (glInf F).toSubmodule =
      Submodule.span F (Set.range fun p : ℕ × ℕ ↦ elemVecWInf F p.1 p.2) := by
  let S : Submodule F (WInf F) :=
    Submodule.span F (Set.range fun p : ℕ × ℕ ↦ elemVecWInf F p.1 p.2)
  have hlie_gen : ∀ a b : ℕ × ℕ, ⁅elemVecWInf F a.1 a.2, elemVecWInf F b.1 b.2⁆ ∈ S := by
    rintro ⟨i, j⟩ ⟨k, l⟩
    rw [lie_elemVecWInf]
    refine S.sub_mem ?_ ?_
    · split_ifs
      · exact Submodule.subset_span ⟨(i, l), rfl⟩
      · exact S.zero_mem
    · split_ifs
      · exact Submodule.subset_span ⟨(k, j), rfl⟩
      · exact S.zero_mem
  have hlie_left : ∀ (a : ℕ × ℕ) {y : WInf F}, y ∈ S →
      ⁅elemVecWInf F a.1 a.2, y⁆ ∈ S := by
    intro a y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, rfl⟩ := hz
      exact hlie_gen a b
    | zero => simp
    | add u v _ _ hu hv => rw [lie_add]; exact S.add_mem hu hv
    | smul c u _ hu => rw [lie_smul]; exact S.smul_mem c hu
  have hlie_S : ∀ {x y : WInf F}, x ∈ S → y ∈ S → ⁅x, y⁆ ∈ S := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      exact hlie_left a hy
    | zero => simp
    | add u v _ _ hu hv => rw [add_lie]; exact S.add_mem hu hv
    | smul c u _ hu => rw [smul_lie]; exact S.smul_mem c hu
  let L : LieSubalgebra F (WInf F) :=
    { S with lie_mem' := hlie_S }
  have hle : glInf F ≤ L := by
    rw [glInf_eq_lieSpan, LieSubalgebra.lieSpan_le]
    rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨p, rfl⟩
  refine le_antisymm hle ?_
  exact Submodule.span_le.mpr fun _ ⟨p, hp⟩ ↦ hp ▸ elemVecWInf_mem_glInf F p.1 p.2

/-- Every Lie bracket of two elements of $\mathfrak{gl}_\infty(\mathbb{F})$ lies in
$\mathfrak{sl}_\infty(\mathbb{F})$. -/
theorem glInf_lie_mem_slInf {F : Type*} [Field F] {a b : WInf F}
    (ha : a ∈ glInf F) (hb : b ∈ glInf F) : ⁅a, b⁆ ∈ slInf F := by
  have ha' : a ∈ Submodule.span F (Set.range fun p : ℕ × ℕ ↦ elemVecWInf F p.1 p.2) := by
    rw [← glInf_toSubmodule_eq_span]; exact ha
  have hb' : b ∈ Submodule.span F (Set.range fun p : ℕ × ℕ ↦ elemVecWInf F p.1 p.2) := by
    rw [← glInf_toSubmodule_eq_span]; exact hb
  clear ha hb
  have hgen : ∀ (i j : ℕ) {y : WInf F},
      y ∈ Submodule.span F (Set.range fun p : ℕ × ℕ ↦ elemVecWInf F p.1 p.2) →
      ⁅elemVecWInf F i j, y⁆ ∈ slInf F := by
    intro i j y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨k, l⟩, rfl⟩ := hz
      exact lie_elemVecWInf_mem_slInf i j k l
    | zero => simp
    | add u v _ _ hu hv => rw [lie_add]; exact (slInf F).add_mem hu hv
    | smul c u _ hu => rw [lie_smul]; exact (slInf F).smul_mem c hu
  induction ha' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    exact hgen i j hb'
  | zero => simp
  | add u v _ _ hu hv => rw [add_lie]; exact (slInf F).add_mem hu hv
  | smul c u _ hu => rw [smul_lie]; exact (slInf F).smul_mem c hu

/-- $\mathfrak{sl}_\infty(\mathbb{F})$ is a Lie ideal in $\mathfrak{gl}_\infty(\mathbb{F})$. -/
theorem slInf_lie_glInf_mem {F : Type*} [Field F] {x y : WInf F}
    (hx : x ∈ slInf F) (hy : y ∈ glInf F) : ⁅x, y⁆ ∈ slInf F :=
  glInf_lie_mem_slInf (slInf_le_glInf F hx) hy

/-- Derived algebra characterization:
$\mathfrak{sl}_\infty(\mathbb{F}) =
[\mathfrak{gl}_\infty(\mathbb{F}), \mathfrak{gl}_\infty(\mathbb{F})]$. -/
theorem slInf_eq_derived_glInf (F : Type*) [Field F] :
    LieSubalgebra.lieSpan F (WInf F)
      { x : WInf F | ∃ a b : glInf F, ⁅(a : WInf F), (b : WInf F)⁆ = x } = slInf F := by
  apply le_antisymm
  · rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨a, b, rfl⟩
    exact glInf_lie_mem_slInf a.2 b.2
  · rw [slInf_eq_iSup_slN]
    refine iSup_le fun n ↦ ?_
    rw [slN_eq_lieSpan, LieSubalgebra.lieSpan_le]
    rintro x (⟨i, j, _, _, hij, rfl⟩ | ⟨i, j, _, _, rfl⟩)
    · refine LieSubalgebra.subset_lieSpan
        ⟨⟨elemVecWInf F i i, elemVecWInf_mem_glInf F i i⟩,
          ⟨elemVecWInf F i j, elemVecWInf_mem_glInf F i j⟩, ?_⟩
      simp [lie_elemVecWInf, hij.symm]
    · by_cases hij : i = j
      · subst hij
        have hzero : cartanVecWInf F i i = 0 :=
          Subtype.ext (wx_ext fun k ↦ by simp [cartanVecWInf_coe])
        rw [hzero]
        exact LieSubalgebra.zero_mem _
      · refine LieSubalgebra.subset_lieSpan
          ⟨⟨elemVecWInf F i j, elemVecWInf_mem_glInf F i j⟩,
            ⟨elemVecWInf F j i, elemVecWInf_mem_glInf F j i⟩, ?_⟩
        simp only [lie_elemVecWInf, ↓reduceIte]
        exact elemVecWInf_sub_eq_cartan i j

/-- As an `F`-vector space, `LSub F` equals
$\sum_i \mathbb{F} \frac{\partial}{\partial x_i} + \mathfrak{gl}_\infty(\mathbb{F})$. -/
theorem lSub_toSubmodule_eq_sup (F : Type*) [Field F] :
    (LSub F).toSubmodule =
      Submodule.span F (Set.range (partialOpWInf F)) ⊔ (glInf F).toSubmodule := by
  let P : Submodule F (WInf F) := Submodule.span F (Set.range (partialOpWInf F))
  let G : Submodule F (WInf F) := (glInf F).toSubmodule
  let S : Submodule F (WInf F) := P ⊔ G
  have hPG_lie : ∀ {x y : WInf F}, x ∈ P → y ∈ G → ⁅x, y⁆ ∈ P := by
    intro x y hx hy
    dsimp only [G] at hy
    rw [glInf_toSubmodule_eq_span] at hy
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      induction hy using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨⟨p, q⟩, rfl⟩ := hw
        rw [lie_partialOpWInf_elemVecWInf]
        split_ifs
        · exact Submodule.subset_span ⟨q, rfl⟩
        · exact P.zero_mem
      | zero => simp
      | add u v _ _ hu hv => rw [lie_add]; exact P.add_mem hu hv
      | smul c u _ hu => rw [lie_smul]; exact P.smul_mem c hu
    | zero => simp
    | add u v _ _ hu hv => rw [add_lie]; exact P.add_mem hu hv
    | smul c u _ hu => rw [smul_lie]; exact P.smul_mem c hu
  have hPP_lie : ∀ {x y : WInf F}, x ∈ P → y ∈ P → ⁅x, y⁆ = 0 := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      induction hy using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, rfl⟩ := hw
        exact lie_partialOpWInf_partialOpWInf i j
      | zero => simp
      | add u v _ _ hu hv => rw [lie_add, hu, hv, add_zero]
      | smul c u _ hu => rw [lie_smul, hu, smul_zero]
    | zero => simp
    | add u v _ _ hu hv => rw [add_lie, hu, hv, add_zero]
    | smul c u _ hu => rw [smul_lie, hu, smul_zero]
  have hS_lie : ∀ {x y : WInf F}, x ∈ S → y ∈ S → ⁅x, y⁆ ∈ S := by
    intro x y hx hy
    obtain ⟨px, hpx, gx, hgx, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨py, hpy, gy, hgy, rfl⟩ := Submodule.mem_sup.mp hy
    rw [add_lie, lie_add, lie_add]
    have h1 : ⁅px, py⁆ ∈ S := by rw [hPP_lie hpx hpy]; exact S.zero_mem
    have h2 : ⁅px, gy⁆ ∈ S := Submodule.mem_sup_left (hPG_lie hpx hgy)
    have h3 : ⁅gx, py⁆ ∈ S := Submodule.mem_sup_left <| by
      rw [← lie_skew]; exact P.neg_mem (hPG_lie hpy hgx)
    have h4 : ⁅gx, gy⁆ ∈ S := Submodule.mem_sup_right ((glInf F).lie_mem hgx hgy)
    exact S.add_mem (S.add_mem h1 h2) (S.add_mem h3 h4)
  let L' : LieSubalgebra F (WInf F) :=
    { S with lie_mem' := hS_lie }
  have hle : LSub F ≤ L' := by
    rw [lSub_eq_lieSpan, LieSubalgebra.lieSpan_le]
    rintro _ (⟨i, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.mem_sup_right (elemVecWInf_mem_glInf F i j)
  refine le_antisymm hle ?_
  refine sup_le (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ partialOpWInf_mem_lSub F i) ?_
  exact glInf_le_lSub F

/-- Lemma 10 stated directly via vanishing on all `partialOpWInf F i` and `glInf F`. -/
theorem lemma10_eq_zero_of_vanish_partial_and_glInf {F : Type*} [Field F] [CharZero F]
    (d : LieDerivation F (WInf F) (Wtilde F))
    (h_partial : ∀ i : ℕ, d (partialOpWInf F i) = 0)
    (h_gl : ∀ x ∈ glInf F, d x = 0) : d = 0 := by
  refine lemma10_eq_zero_of_restrict_lSub_eq_zero d fun x ↦ ?_
  have hx : x.1 ∈ Submodule.span F (Set.range (partialOpWInf F)) ⊔ (glInf F).toSubmodule := by
    rw [← lSub_toSubmodule_eq_sup]; exact x.2
  have hdp_all : ∀ q ∈ Submodule.span F (Set.range (partialOpWInf F)), d q = 0 := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact h_partial i
    | zero => exact map_zero d
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul c u _ hu => rw [map_smul, hu, smul_zero]
  obtain ⟨p, hp, g, hg, hpg⟩ := Submodule.mem_sup.mp hx
  rw [← hpg, map_add, hdp_all p hp, h_gl g hg, zero_add]

/-! ### Strict Inclusions and Intended-Domain Non-Vacuity Witnesses over `ℚ` -/

/-- The Euler derivation $\sum_{i=0}^\infty x_i \frac{\partial}{\partial x_i} \in W_X(\mathbb{F})$
sending `X i` to `X i`. -/
noncomputable def eulerDeriv (F : Type*) [CommRing F] : WX F :=
  mkWX MvPolynomial.X

theorem eulerDeriv_mem_wFin (F : Type*) [Field F] : eulerDeriv F ∈ WFin F := by
  rw [mem_wFin_iff]
  intro m
  refine (Set.finite_singleton m).subset fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq, eulerDeriv, mkWX_X, MvPolynomial.vars_X,
    Finset.mem_singleton] at hi
  exact hi.symm

theorem eulerDeriv_notMem_wInf (F : Type*) [Field F] :
    eulerDeriv F ∉ WInf F := by
  intro h
  obtain ⟨N, hN⟩ := mem_wInf_iff.mp h
  have h0 := hN N (le_refl N)
  simp only [eulerDeriv, mkWX_X] at h0
  exact MvPolynomial.X_ne_zero (R := F) N h0

/-- Strict inclusion $W_\infty(\mathbb{Q}) < W_{\mathrm{fin}}(\mathbb{Q})$. -/
theorem wInf_lt_wFin : WInf ℚ < WFin ℚ :=
  lt_of_le_of_ne (wInf_le_wFin ℚ) fun heq ↦
    eulerDeriv_notMem_wInf ℚ (heq ▸ eulerDeriv_mem_wFin ℚ)

/-- The constant-coefficient derivation $\sum_{i=0}^\infty x_0 \frac{\partial}{\partial x_i}$
lies in $W_X(\mathbb{Q}) \setminus W_{\mathrm{fin}}(\mathbb{Q})$, so
$W_{\mathrm{fin}}(\mathbb{Q}) < W_X(\mathbb{Q})$. -/
theorem wFin_lt_wX : WFin ℚ < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  let D : WX ℚ := mkWX (fun _ ↦ MvPolynomial.X 0)
  have hD : D ∈ WFin ℚ := htop ▸ LieSubalgebra.mem_top D
  have hfin := (mem_wFin_iff D).mp hD 0
  have huniv : {i : ℕ | 0 ∈ (D (MvPolynomial.X i)).vars} = Set.univ := by
    ext i
    simp [D]
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- The Euler derivation induces a concrete outer derivation of $W_\infty(\mathbb{Q})$, illustrating
that not all derivations of $W_\infty(\mathbb{Q})$ are inner (Section 1 remark after Theorem 1). -/
theorem exists_outer_derivation_wInf :
    ∃ d : LieDerivation ℚ (WInf ℚ) (WInf ℚ),
      ∀ a : WInf ℚ, LieDerivation.inner ℚ (WInf ℚ) (WInf ℚ) a ≠ d := by
  let eFin : WFin ℚ := ⟨eulerDeriv ℚ, eulerDeriv_mem_wFin ℚ⟩
  let d : LieDerivation ℚ (WInf ℚ) (WInf ℚ) :=
    { toLinearMap :=
        { toFun := fun x ↦
            ⟨⁅(x : WX ℚ), (eFin : WX ℚ)⁆,
              lie_mem_wInf_of_mem_wInf_of_mem_wFin x.2 eFin.2⟩
          map_add' := fun x y ↦ Subtype.ext (add_lie (x : WX ℚ) (y : WX ℚ) (eFin : WX ℚ))
          map_smul' := fun c x ↦ Subtype.ext (smul_lie c (x : WX ℚ) (eFin : WX ℚ)) }
      leibniz' := fun x y ↦ Subtype.ext <| by
        change ⁅⁅(x : WX ℚ), (y : WX ℚ)⁆, (eFin : WX ℚ)⁆ =
          ⁅(x : WX ℚ), ⁅(y : WX ℚ), (eFin : WX ℚ)⁆⁆ -
          ⁅(y : WX ℚ), ⁅(x : WX ℚ), (eFin : WX ℚ)⁆⁆
        rw [lie_lie] }
  refine ⟨d, fun a ha ↦ eulerDeriv_notMem_wInf ℚ ?_⟩
  have hcent : ∀ x : WInf ℚ, ⁅x, toWtilde ℚ ((a : WX ℚ) - (eFin : WX ℚ))⁆ = 0 := by
    intro x
    rw [← toWtilde_lie]
    have hx := congrArg Subtype.val (LieDerivation.congr_fun ha x)
    change ⁅(x : WX ℚ), (a : WX ℚ)⁆ = ⁅(x : WX ℚ), (eFin : WX ℚ)⁆ at hx
    rw [lie_sub, hx, sub_self, map_zero]
  have hzero := lemma11_centralizer_wInf_in_wtilde (toWtilde ℚ ((a : WX ℚ) - (eFin : WX ℚ))) hcent
  have heq : (a : WX ℚ) = (eFin : WX ℚ) :=
    sub_eq_zero.mp (toWtilde_injective ℚ (hzero.trans (map_zero (toWtilde ℚ)).symm))
  change (a : WX ℚ) = eulerDeriv ℚ at heq
  rw [← heq]
  exact a.2

/-- Transposition of variables `x_0 ↔ x_1` defines a nontrivial element of `AutFinPolyX ℚ`. -/
theorem swap01_mem_autFinPolyX :
    ∃ φ : AutFinPolyX ℚ, φ ≠ 1 := by
  let φ : PolyX ℚ ≃ₐ[ℚ] PolyX ℚ := MvPolynomial.renameEquiv ℚ (Equiv.swap 0 1)
  have hfin : ∀ m : ℕ, {i : ℕ | m ∈ (φ (MvPolynomial.X i)).vars}.Finite := fun m ↦ by
    refine (Set.finite_singleton (Equiv.swap 0 1 m)).subset fun i hi ↦ ?_
    change m ∈ (MvPolynomial.rename (Equiv.swap 0 1) (MvPolynomial.X i) : PolyX ℚ).vars at hi
    rw [MvPolynomial.rename_X] at hi
    simp only [MvPolynomial.vars_X, Finset.mem_singleton] at hi
    exact Set.mem_singleton_iff.mpr (by rw [hi, Equiv.swap_apply_self])
  have hsymm : ∀ m : ℕ, {i : ℕ | m ∈ (φ.symm (MvPolynomial.X i)).vars}.Finite := fun m ↦ by
    change {i : ℕ | m ∈ (MvPolynomial.rename (Equiv.swap 0 1).symm
      (MvPolynomial.X i) : PolyX ℚ).vars}.Finite
    have hsw : (Equiv.swap 0 1).symm = Equiv.swap 0 1 := rfl
    rw [hsw]
    exact hfin m
  refine ⟨⟨φ, (mem_autFinPolyX_iff φ).mpr ⟨hfin, hsymm⟩⟩, fun h1 ↦ ?_⟩
  have h0 : φ (MvPolynomial.X 0) = MvPolynomial.X 0 :=
    congrArg (fun g : AutFinPolyX ℚ ↦ (g : PolyX ℚ ≃ₐ[ℚ] PolyX ℚ) (MvPolynomial.X 0)) h1
  have h0' : φ (MvPolynomial.X 0) = MvPolynomial.X 1 := by
    change (MvPolynomial.rename (Equiv.swap 0 1) (MvPolynomial.X 0) : PolyX ℚ) = MvPolynomial.X 1
    simp [MvPolynomial.rename_X]
  rw [h0'] at h0
  have hcoeff := congrArg (fun p : PolyX ℚ ↦ p.coeff (Finsupp.single 1 1)) h0
  simp only [MvPolynomial.coeff_X] at hcoeff
  have h01 : (Finsupp.single 0 1 : ℕ →₀ ℕ) 0 = (Finsupp.single 1 1 : ℕ →₀ ℕ) 0 := by
    have hs : Finsupp.single 0 1 = Finsupp.single 1 1 := by
      by_contra hne
      simp [hne] at hcoeff
    exact congrArg (fun f : ℕ →₀ ℕ ↦ f 0) hs
  simp at h01

end Papers.arxiv_2507_04541

end
