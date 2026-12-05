module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Le, "Minkowski-Weyl theorem and
   Gordan's lemma up to symmetry", arXiv:2505.11786 (v1),
   https://arxiv.org/abs/2505.11786v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11786.LocalGlobalMonoids
public import Papers.arxiv_2505_11786.NonPositiveMonoids
public import Papers.arxiv_2505_11786.GordanExample

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Equivariant Gordan's Lemma and Explicit Stability-Index Bounds

This module proves the main theorem of the paper (`t:Gordan`, resolving Conjecture `cj:equi-Gordan`
of Le and Römer): the lattice points `C ∩ ℤ^{(ℕ)}` of any `Sym`-equivariantly finitely generated
rational cone `C ⊆ ℝ^{(ℕ)}` form a `Sym`-equivariantly finitely generated normal monoid. It also
establishes the explicit equivariant Hilbert basis bound `q = max{3r², ‖H_{3r²}‖}`
(`p:equi-gen-monoid` and `c:stability-index-monoid`) and connects Example 6.4 (`GordanExample`).

## Main declarations

- `exists_finset_int_equiv_gen_of_isSymEquivFG_of_isRationalCone`, `intConeChainFrom`,
  `intMonoidChainFrom`: reduction from global rational equivariant finite generation to local
  integer-generated cone and lattice-point monoid chains.
- `equivariant_gordan`: Theorem 6.1 (`t:Gordan`), resolving Conjecture 1.1 (`cj:equi-Gordan`).
- `explicit_equivariant_hilbert_basis`: Proposition 6.2 (`p:equi-gen-monoid`), giving the explicit
  `Sym`-equivariant Hilbert basis generator `H_q` for `q = max{3r², ‖H_{3r²}‖}`.
- `monoidStabilityIndex_le_explicit`: Corollary 6.3 (`c:stability-index-monoid`), bounding
  `monoidStabilityIndex M_n ≤ max (3 * r ^ 2) ‖H_{3r²}‖` where `r = coneStabilityIndex C`.
- `example64_satisfies_stability_bound_sharp`: sharpness of `monoidStabilityIndex_le_explicit`
  realized on `example64ConeChain a` for `a ≥ 11`.

## Source correspondence

Corresponds to Conjecture 1.1 (`cj:equi-Gordan`, lines 231–234) and Section 6 (`t:Gordan`,
`p:equi-gen-monoid`, `c:stability-index-monoid`, and Example 6.4, lines 1486–1565) of
`Minkowski-Weyl-and-Gordan_arXiv.tex` (`arXiv:2505.11786v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_11786

open scoped BigOperators

/-! ### Helper bridges for rational equivariant generation and lattice-point chains -/

section RationalChainBridges

/-- Every global lattice-point monoid `C.latticePoints intFinsuppHom` is `ℕ`-saturated (normal). -/
lemma latticePoints_nsmulSaturated (C : PointedCone ℝ (ℕ →₀ ℝ)) :
    (C.latticePoints intFinsuppHom).NSMulSaturated := fun k u hku ↦ by
  rcases eq_or_ne k 0 with rfl | hk
  · exact Or.inl rfl
  · exact Or.inr ((C.nsmul_mem_latticePoints_iff intFinsuppHom (Nat.pos_of_ne_zero hk) u).mp hku)

private lemma exists_finset_int_hull_witness {C : PointedCone ℝ (ℕ →₀ ℝ)}
    {S : Set (ℕ →₀ ℤ)} (hC : C = PointedCone.hull ℝ (intFinsuppHom '' S))
    (G : Finset (ℕ →₀ ℝ)) (hG_sub : (G : Set (ℕ →₀ ℝ)) ⊆ C) :
    ∃ T : Finset (ℕ →₀ ℤ), (T : Set (ℕ →₀ ℤ)) ⊆ S ∧
      ∀ g ∈ G, g ∈ PointedCone.hull ℝ (intFinsuppHom '' (T : Set (ℕ →₀ ℤ))) := by
  classical
  have hex : ∀ g : G, ∃ T : Finset (ℕ →₀ ℤ), (T : Set (ℕ →₀ ℤ)) ⊆ S ∧
      g.1 ∈ PointedCone.hull ℝ (intFinsuppHom '' (T : Set (ℕ →₀ ℤ))) := by
    intro ⟨g, hg⟩
    have hgC : g ∈ PointedCone.hull ℝ (intFinsuppHom '' S) := by
      rw [← hC]; exact hG_sub hg
    obtain ⟨c, hc_supp, hc_nonneg, hc_sum⟩ := PointedCone.mem_hull_set.mp hgC
    have hmem : ∀ v ∈ c.support, ∃ z ∈ S, intFinsuppHom z = v := fun v hv ↦ hc_supp hv
    choose z hzS hzv using hmem
    let T : Finset (ℕ →₀ ℤ) := c.support.attach.image fun v ↦ z v.1 v.2
    refine ⟨T, fun y hy ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨v, _, rfl⟩
      exact hzS v.1 v.2
    · change g ∈ PointedCone.hull ℝ (intFinsuppHom '' (T : Set (ℕ →₀ ℤ)))
      rw [← hc_sum, Finsupp.sum]
      refine Submodule.sum_mem _ fun v hv ↦ PointedCone.smul_mem _ (hc_nonneg v) ?_
      exact PointedCone.subset_hull ⟨z v hv, Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩), hzv v hv⟩
  choose Tf hTf_sub hTf_mem using hex
  refine ⟨G.attach.biUnion Tf, fun y hy ↦ ?_, fun g hg ↦ ?_⟩
  · rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hy) with ⟨x, _, hyx⟩
    exact hTf_sub x (Finset.mem_coe.mpr hyx)
  · refine Submodule.span_mono (Set.image_mono ?_) (hTf_mem ⟨g, hg⟩)
    intro y hy
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, hy⟩)

/-- A `Sym`-equivariantly finitely generated rational cone `C ⊆ ℕ →₀ ℝ` admits a finite local
integer equivariant generating set `G_Z : Finset (Fin r → ℤ)` for some `r ≥ 1`. -/
lemma exists_finset_int_equiv_gen_of_isSymEquivFG_of_isRationalCone
    {C : PointedCone ℝ (ℕ →₀ ℝ)} (hC_fg : IsSymEquivFG C) (hC_rat : IsRationalCone C) :
    ∃ (r : ℕ) (_ : 1 ≤ r) (G_Z : Finset (Fin r → ℤ)),
      C = PointedCone.hull ℝ (symOrbit (embedFinLinear r ''
        (Pi.intCastAddMonoidHom (Fin r) '' (G_Z : Set (Fin r → ℤ))))) := by
  classical
  have hC_inv : IsSymInvariant (C : Set (ℕ →₀ ℝ)) := isSymInvariant_of_isSymEquivFG hC_fg
  rw [isSymEquivFG_def] at hC_fg
  rw [isRationalCone_def] at hC_rat
  rcases hC_fg with ⟨G_R, hG_R⟩
  rcases hC_rat with ⟨S_Z, hS_Z⟩
  have hGR_sub : (G_R : Set (ℕ →₀ ℝ)) ⊆ C := fun g hg ↦ by
    rw [hG_R]; exact PointedCone.subset_hull (subset_symOrbit _ hg)
  obtain ⟨T_Z, hTZ_sub, hGR_hull⟩ := exists_finset_int_hull_witness hS_Z G_R hGR_sub
  let r : ℕ := max 1 (T_Z.sup fun z ↦ z.support.sup Nat.succ)
  have hr : 1 ≤ r := le_max_left 1 _
  let truncInt : (ℕ →₀ ℤ) → (Fin r → ℤ) := fun z i ↦ z i
  let G_Z : Finset (Fin r → ℤ) := T_Z.image truncInt
  have hemb_eq : embedFinInt r '' (G_Z : Set (Fin r → ℤ)) = (T_Z : Set (ℕ →₀ ℤ)) := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨y, hy, rfl⟩
      suffices h : embedFinInt r (truncInt y) = y by rwa [h]
      ext j; by_cases hj : j < r
      · rw [embedFinInt_apply_lt _ hj]
      · rw [embedFinInt_apply_ge _ (not_lt.mp hj)]
        by_contra hnz
        have hlt : j + 1 ≤ r := (Finset.le_sup (f := Nat.succ)
          (Finsupp.mem_support_iff.mpr fun h ↦ hnz h.symm)).trans
            ((Finset.le_sup (f := fun u : ℕ →₀ ℤ ↦ u.support.sup Nat.succ) hy).trans
              (le_max_right 1 _))
        omega
    · intro hz
      refine ⟨truncInt z, Finset.mem_coe.mpr (Finset.mem_image_of_mem truncInt hz), ?_⟩
      ext j; by_cases hj : j < r
      · rw [embedFinInt_apply_lt _ hj]
      · rw [embedFinInt_apply_ge _ (not_lt.mp hj)]
        by_contra hnz
        have hlt : j + 1 ≤ r := (Finset.le_sup (f := Nat.succ)
          (Finsupp.mem_support_iff.mpr fun h ↦ hnz h.symm)).trans
            ((Finset.le_sup (f := fun u : ℕ →₀ ℤ ↦ u.support.sup Nat.succ)
              (Finset.mem_coe.mp hz)).trans (le_max_right 1 _))
        omega
  have himg_eq : embedFinLinear r ''
      (Pi.intCastAddMonoidHom (Fin r) '' (G_Z : Set (Fin r → ℤ))) =
      intFinsuppHom '' (T_Z : Set (ℕ →₀ ℤ)) := by
    rw [← Set.image_comp, ← hemb_eq, ← Set.image_comp]
    refine Set.image_congr fun w _ ↦ ?_
    exact (intFinsuppHom_embedFinInt w).symm
  refine ⟨r, hr, G_Z, ?_⟩
  rw [himg_eq]
  refine le_antisymm ?_ (Submodule.span_le.mpr fun y hy ↦ ?_)
  · rw [hG_R, Submodule.span_le]
    intro y hy
    rcases mem_symOrbit_iff.mp hy with ⟨σ, g, hg, rfl⟩
    exact (isSymInvariant_hull_symOrbit _).symAct_mem σ
      (Submodule.span_mono (subset_symOrbit _) (hGR_hull g (Finset.mem_coe.mp hg)))
  · rcases mem_symOrbit_iff.mp hy with ⟨σ, _, ⟨z, hz, rfl⟩, rfl⟩
    refine hC_inv.symAct_mem σ ?_
    rw [hS_Z]
    exact PointedCone.subset_hull ⟨z, hTZ_sub hz, rfl⟩

/-- The canonical `Sym`-invariant cone chain generated by a finite local integer set
`G : Finset (Fin r → ℤ)`. -/
noncomputable def intConeChainFrom (r : ℕ) (G : Finset (Fin r → ℤ)) :
    ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ) :=
  symConeChainFrom r (Pi.intCastAddMonoidHom (Fin r) '' (G : Set (Fin r → ℤ)))

/-- The local lattice-point monoid chain `M_n = (intConeChainFrom r G n) ∩ ℤ^n`. -/
noncomputable def intMonoidChainFrom (r : ℕ) (G : Finset (Fin r → ℤ)) (n : ℕ) :
    AddSubmonoid (Fin n → ℤ) :=
  (intConeChainFrom r G n).latticePoints (Pi.intCastAddMonoidHom (Fin n))

lemma isSymConeChain_intConeChainFrom (r : ℕ) (G : Finset (Fin r → ℤ)) :
    IsSymConeChain (intConeChainFrom r G) :=
  isSymConeChain_symConeChainFrom _

lemma stabilizesAt_intConeChainFrom {r : ℕ} (hr : 1 ≤ r) (G : Finset (Fin r → ℤ)) :
    StabilizesAtConeChain (intConeChainFrom r G) r :=
  stabilizesAt_symConeChainFrom hr _

lemma chainConeLimit_intConeChainFrom {r : ℕ} (hr : 1 ≤ r) (G : Finset (Fin r → ℤ)) :
    chainConeLimit (intConeChainFrom r G) =
      PointedCone.hull ℝ (symOrbit (embedFinLinear r ''
        (Pi.intCastAddMonoidHom (Fin r) '' (G : Set (Fin r → ℤ))))) :=
  chainConeLimit_symConeChainFrom hr _

lemma isSymMonoidChain_intMonoidChainFrom (r : ℕ) (G : Finset (Fin r → ℤ)) :
    IsSymMonoidChain (intMonoidChainFrom r G) := by
  have hC := isSymConeChain_intConeChainFrom r G
  rw [isSymMonoidChain_def]
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · rw [isLocalSymInvariantInt_def]
    intro σ u hu
    rw [SetLike.mem_coe, intMonoidChainFrom, PointedCone.mem_latticePoints] at hu ⊢
    rw [piIntCast_localSymActInt]
    exact (hC.localSymInvariant hn).localSymAct_mem σ hu
  · rintro m n hmn hm _ ⟨u, hu, rfl⟩
    rw [intMonoidChainFrom, PointedCone.mem_latticePoints, piIntCast_padIntHom]
    exact hC.pad_mem hmn hm (PointedCone.mem_latticePoints.mp hu)

lemma nsmulSaturated_intMonoidChainFrom (r : ℕ) (G : Finset (Fin r → ℤ)) (n : ℕ) :
    (intMonoidChainFrom r G n).NSMulSaturated := fun k u hku ↦ by
  rcases eq_or_ne k 0 with rfl | hk
  · exact Or.inl rfl
  · exact Or.inr (((intConeChainFrom r G n).nsmul_mem_latticePoints_iff
      (Pi.intCastAddMonoidHom (Fin n)) (Nat.pos_of_ne_zero hk) u).mp hku)

lemma fg_intMonoidChainFrom (r : ℕ) (G : Finset (Fin r → ℤ)) (n : ℕ) :
    (intMonoidChainFrom r G n).FG := by
  classical
  by_cases hrn : r ≤ n
  · let G_n : Finset (Fin n → ℤ) :=
      (Finset.univ ×ˢ G).image fun p ↦ localSymActInt n p.1 (padIntHom hrn p.2)
    have hcone : intConeChainFrom r G n =
        PointedCone.hull ℝ (Pi.intCastAddMonoidHom (Fin n) '' (G_n : Set (Fin n → ℤ))) := by
      rw [intConeChainFrom, symConeChainFrom_ge _ hrn]
      congr 1; ext y; constructor
      · intro hy
        rcases mem_localSymOrbit_iff.mp hy with ⟨σ, _, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
        refine ⟨localSymActInt n σ (padIntHom hrn g), Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨(σ, g), Finset.mem_product.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩), ?_⟩
        rw [piIntCast_localSymActInt, piIntCast_padIntHom]
      · rintro ⟨_, hy, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨⟨σ, g⟩, hmem, rfl⟩
        have hg : g ∈ G := (Finset.mem_product.mp hmem).2
        rw [piIntCast_localSymActInt, piIntCast_padIntHom]
        exact mem_localSymOrbit_iff.mpr ⟨σ, _, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
    rw [intMonoidChainFrom, hcone]
    exact (local_fg_latticePoints_of_finset_int G_n).1
  · have hbot : intMonoidChainFrom r G n = ⊥ := by
      ext u
      rw [intMonoidChainFrom, PointedCone.mem_latticePoints, intConeChainFrom,
        symConeChainFrom_lt _ (not_le.mp hrn), Submodule.mem_bot, AddSubmonoid.mem_bot]
      refine ⟨fun h ↦ funext fun i ↦ Int.cast_injective (α := ℝ) ?_, fun h ↦ by rw [h, map_zero]⟩
      simpa using congr_fun h i
    rw [hbot]
    exact (AddSubmonoid.fg_iff ⊥).mpr ⟨∅, AddSubmonoid.closure_empty, Set.finite_empty⟩

/-- Direct limit of `intMonoidChainFrom r G` equals the global lattice points of
`chainConeLimit (intConeChainFrom r G)`. -/
lemma chainMonoidLimit_intMonoidChainFrom (r : ℕ) (G : Finset (Fin r → ℤ)) :
    chainMonoidLimit (intMonoidChainFrom r G) =
      (chainConeLimit (intConeChainFrom r G)).latticePoints intFinsuppHom := by
  have hC := isSymConeChain_intConeChainFrom r G
  have hM := isSymMonoidChain_intMonoidChainFrom r G
  ext x
  rw [mem_chainMonoidLimit_iff hM, PointedCone.mem_latticePoints]
  constructor
  · rintro ⟨n, hn, u, hu, rfl⟩
    rw [intFinsuppHom_embedFinInt, mem_chainConeLimit_iff hC]
    exact ⟨n, hn, Pi.intCastAddMonoidHom (Fin n) u, PointedCone.mem_latticePoints.mp hu, rfl⟩
  · intro hx
    rcases (mem_chainConeLimit_iff hC).mp hx with ⟨m, hm, v, hv, hmv⟩
    let n : ℕ := max m (x.support.sup Nat.succ)
    have hmn : m ≤ n := le_max_left _ _
    have hn1 : 1 ≤ n := hm.trans hmn
    let u : Fin n → ℤ := fun i ↦ x i
    have hu_emb : embedFinInt n u = x := by
      ext j; by_cases hj : j < n
      · rw [embedFinInt_apply_lt _ hj]
      · rw [embedFinInt_apply_ge _ (not_lt.mp hj)]
        by_contra hnz
        have hlt : j + 1 ≤ n := (Finset.le_sup (f := Nat.succ)
          (Finsupp.mem_support_iff.mpr fun h ↦ hnz h.symm)).trans (le_max_right _ _)
        omega
    have huv : Pi.intCastAddMonoidHom (Fin n) u = padVecLinear hmn v := by
      apply embedFinLinear_injective n
      rw [embedFinLinear_padVecLinear, hmv, ← hu_emb, intFinsuppHom_embedFinInt]
    exact ⟨n, hn1, u, PointedCone.mem_latticePoints.mpr (huv ▸ hC.pad_mem hmn hm hv), hu_emb⟩

/-- If `C.latticePoints intFinsuppHom` is positive for `C = chainConeLimit (intConeChainFrom r G)`,
then every local monoid `intMonoidChainFrom r G n` (`1 ≤ n`) is positive. -/
lemma subsingleton_addUnits_intMonoidChainFrom {r : ℕ} (G : Finset (Fin r → ℤ))
    (hpos : Subsingleton (AddUnits
      ((chainConeLimit (intConeChainFrom r G)).latticePoints intFinsuppHom)))
    (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (AddUnits (intMonoidChainFrom r G n)) := by
  have hM := isSymMonoidChain_intMonoidChainFrom r G
  have hlim := chainMonoidLimit_intMonoidChainFrom r G
  rw [AddCommMonoid.subsingleton_addUnits_iff] at hpos ⊢
  intro a b hab
  have ha_lim : embedFinInt n a.1 ∈
      (chainConeLimit (intConeChainFrom r G)).latticePoints intFinsuppHom :=
    hlim ▸ (mem_chainMonoidLimit_iff hM).mpr ⟨n, hn, a.1, a.2, rfl⟩
  have hb_lim : embedFinInt n b.1 ∈
      (chainConeLimit (intConeChainFrom r G)).latticePoints intFinsuppHom :=
    hlim ▸ (mem_chainMonoidLimit_iff hM).mpr ⟨n, hn, b.1, b.2, rfl⟩
  have hab_lim : (⟨embedFinInt n a.1, ha_lim⟩ :
      (chainConeLimit (intConeChainFrom r G)).latticePoints intFinsuppHom) +
      ⟨embedFinInt n b.1, hb_lim⟩ = 0 := Subtype.ext <| by
    change embedFinInt n a.1 + embedFinInt n b.1 = 0
    rw [← map_add, ← AddSubmonoid.coe_add, hab, AddSubmonoid.coe_zero, map_zero]
  have ha0 : embedFinInt n a.1 = 0 := congrArg Subtype.val (hpos _ _ hab_lim)
  exact Subtype.ext (embedFinInt_injective n (ha0.trans (map_zero _).symm))

private lemma monoid_merge_bound_of_cone_merge_bound
    {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)}
    {M : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ)}
    (hM_def : ∀ n : ℕ, M n = (C n).latticePoints (Pi.intCastAddMonoidHom (Fin n)))
    (hlim_eq : chainMonoidLimit M = (chainConeLimit C).latticePoints intFinsuppHom)
    {p : ℕ} (hp : 1 ≤ p)
    (hC_bound : ∀ (n : ℕ) (hn : p ≤ n),
      C n = (chainConeLimit C).comap (embedFinLinear n) ∧
        ∀ v ∈ C (n + 1), ∃ σ : Equiv.Perm (Fin (n + 1)),
          0 ≤ localSymAct (n + 1) σ v ⟨n - 1, by omega⟩ *
            localSymAct (n + 1) σ v (Fin.last n) ∧
          mergeLastTwo (Nat.succ_le_succ (hp.trans hn)) (localSymAct (n + 1) σ v) ∈ C n) :
    ∀ (n : ℕ) (hn : p ≤ n),
      M n = (chainMonoidLimit M).comap (embedFinInt n) ∧
        ∀ u ∈ M (n + 1), ∃ σ : Equiv.Perm (Fin (n + 1)),
          0 ≤ localSymActInt (n + 1) σ u ⟨n - 1, by omega⟩ *
            localSymActInt (n + 1) σ u (Fin.last n) ∧
          mergeLastTwoInt (Nat.succ_le_succ (hp.trans hn))
            (localSymActInt (n + 1) σ u) ∈ M n := by
  intro n hn
  refine ⟨?_, fun u hu ↦ ?_⟩
  · ext w
    rw [hM_def n, PointedCone.mem_latticePoints, AddSubmonoid.mem_comap, hlim_eq,
      PointedCone.mem_latticePoints, (hC_bound n hn).1, PointedCone.mem_comap,
      intFinsuppHom_embedFinInt]
  · have huC : Pi.intCastAddMonoidHom (Fin (n + 1)) u ∈ C (n + 1) := by
      rwa [hM_def (n + 1), PointedCone.mem_latticePoints] at hu
    obtain ⟨σ, hprod, hmg⟩ := (hC_bound n hn).2 _ huC
    refine ⟨σ, ?_, ?_⟩
    · have hprodR : (0 : ℝ) ≤ ((localSymActInt (n + 1) σ u ⟨n - 1, by omega⟩ *
          localSymActInt (n + 1) σ u (Fin.last n) : ℤ) : ℝ) := by
        simpa [piIntCast_localSymActInt] using hprod
      exact_mod_cast hprodR
    · rw [hM_def n, PointedCone.mem_latticePoints]
      change Pi.intCastAddMonoidHom (Fin ((n + 1) - 1))
        (mergeLastTwoInt (Nat.succ_le_succ (hp.trans hn)) (localSymActInt (n + 1) σ u)) ∈
        C ((n + 1) - 1)
      rw [piIntCast_mergeLastTwoInt, piIntCast_localSymActInt]
      exact hmg

end RationalChainBridges

/-! ### Equivariant Gordan's lemma and explicit bounds (`t:Gordan`, `p:equi-gen-monoid`,
`c:stability-index-monoid`) -/

section EquivariantGordan

/-- **Theorem 6.1 (`t:Gordan`, resolving Conjecture 1.1 `cj:equi-Gordan`)**: if `C ⊆ ℕ →₀ ℝ` is
a `Sym`-equivariantly finitely generated rational cone, then `C.latticePoints intFinsuppHom` is a
`Sym`-equivariantly finitely generated normal monoid. -/
theorem equivariant_gordan {C : PointedCone ℝ (ℕ →₀ ℝ)}
    (hC_fg : IsSymEquivFG C) (hC_rat : IsRationalCone C) :
    IsSymMonoidEquivFG (C.latticePoints intFinsuppHom) ∧
      (C.latticePoints intFinsuppHom).NSMulSaturated := by
  let M : AddSubmonoid (ℕ →₀ ℤ) := C.latticePoints intFinsuppHom
  have hM_sat : M.NSMulSaturated := latticePoints_nsmulSaturated C
  refine ⟨?_, hM_sat⟩
  have hC_inv : IsSymInvariant (C : Set (ℕ →₀ ℝ)) := isSymInvariant_of_isSymEquivFG hC_fg
  have hM_inv : IsSymInvariantInt (M : Set (ℕ →₀ ℤ)) := by
    rw [isSymInvariantInt_def]
    intro σ u hu
    rw [SetLike.mem_coe, PointedCone.mem_latticePoints] at hu ⊢
    rw [intFinsuppHom_symActInt]
    exact hC_inv.symAct_mem σ hu
  by_cases hpos : Subsingleton (AddUnits M)
  · obtain ⟨r, hr, G, hC_eq⟩ :=
      exists_finset_int_equiv_gen_of_isSymEquivFG_of_isRationalCone hC_fg hC_rat
    let C_n := intConeChainFrom r G
    let M_n := intMonoidChainFrom r G
    have hC_chain := isSymConeChain_intConeChainFrom r G
    have hM_chain := isSymMonoidChain_intMonoidChainFrom r G
    have hlimC : chainConeLimit C_n = C := (chainConeLimit_intConeChainFrom hr G).trans hC_eq.symm
    have hlimM : chainMonoidLimit M_n = M := by
      rw [chainMonoidLimit_intMonoidChainFrom r G]
      change (chainConeLimit C_n).latticePoints intFinsuppHom = C.latticePoints intFinsuppHom
      rw [hlimC]
    have hpos_n := subsingleton_addUnits_intMonoidChainFrom G (hlimC.symm ▸ hpos)
    have hnorm_n : ∀ n : ℕ, 1 ≤ n → (M_n n).NSMulSaturated :=
      fun n _ ↦ nsmulSaturated_intMonoidChainFrom r G n
    have hfg_n : ∀ n : ℕ, 1 ≤ n → (M_n n).FG := fun n _ ↦ fg_intMonoidChainFrom r G n
    have h13 : IsStabilizingConeChain C_n ↔
        ∃ (q : ℕ) (hq : 1 ≤ q), ∀ (n : ℕ) (hn : q ≤ n),
          C_n n = (chainConeLimit C_n).comap (embedFinLinear n) ∧
            ∀ v ∈ C_n (n + 1), ∃ σ : Equiv.Perm (Fin (n + 1)),
              0 ≤ localSymAct (n + 1) σ v ⟨n - 1, by omega⟩ *
                localSymAct (n + 1) σ v (Fin.last n) ∧
              mergeLastTwo (Nat.succ_le_succ (hq.trans hn)) (localSymAct (n + 1) σ v) ∈ C_n n :=
      (stabilizing_cone_chain_tfae hC_chain).out 1 3
    obtain ⟨q, hq, hC_bound⟩ := h13.mp
      ((isStabilizingConeChain_def C_n).mpr ⟨r, stabilizesAt_intConeChainFrom hr G⟩)
    have hM_bound := monoid_merge_bound_of_cone_merge_bound (fun _ ↦ rfl)
      (chainMonoidLimit_intMonoidChainFrom r G) hq hC_bound
    have h46 : (∃ (p : ℕ) (hp : 1 ≤ p), ∀ (n : ℕ) (hn : p ≤ n),
        M_n n = (chainMonoidLimit M_n).comap (embedFinInt n) ∧
          ∀ u ∈ M_n (n + 1), ∃ σ : Equiv.Perm (Fin (n + 1)),
            0 ≤ localSymActInt (n + 1) σ u ⟨n - 1, by omega⟩ *
              localSymActInt (n + 1) σ u (Fin.last n) ∧
            mergeLastTwoInt (Nat.succ_le_succ (hp.trans hn))
              (localSymActInt (n + 1) σ u) ∈ M_n n) ↔
        IsSymMonoidEquivFG (chainMonoidLimit M_n) :=
      (local_global_fg_positive_normal_monoid_tfae hM_chain hpos_n hnorm_n hfg_n).out 4 6
    change IsSymMonoidEquivFG M
    rw [← hlimM]
    exact h46.mp ⟨q, hq, hM_bound⟩
  · exact isSymMonoidEquivFG_of_nonPositive_symInvariant_normal hM_inv hM_sat hpos

/-- **Proposition 6.2 (`p:equi-gen-monoid`)**: for a pointed `Sym`-invariant rational cone
`C ⊆ ℕ →₀ ℝ` equivariantly generated by `G : Finset (Fin r → ℤ)` (`r ≥ 1`), setting
`q = max (3 * r ^ 2) ‖H_{3r²}‖` yields a `Sym`-equivariant generating set `H_q` for
`C.latticePoints intFinsuppHom`. -/
theorem explicit_equivariant_hilbert_basis {C : PointedCone ℝ (ℕ →₀ ℝ)}
    (hC_pointed : C.lineal = ⊥) {r : ℕ} (hr : 1 ≤ r) (G : Finset (Fin r → ℤ))
    (hC_gen : C = PointedCone.hull ℝ (symOrbit (embedFinLinear r ''
      (Pi.intCastAddMonoidHom (Fin r) '' (G : Set (Fin r → ℤ)))))) :
    let G_R : Set (Fin r → ℝ) := Pi.intCastAddMonoidHom (Fin r) '' (G : Set (Fin r → ℤ))
    let C_n : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ) := symConeChainFrom r G_R
    let M_n : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ) :=
      fun n ↦ (C_n n).latticePoints (Pi.intCastAddMonoidHom (Fin n))
    ∃ (hpos : ∀ n : ℕ, 1 ≤ n → Subsingleton (AddUnits (M_n n)))
      (hfg : ∀ n : ℕ, 1 ≤ n → (M_n n).FG),
      let q : ℕ := max (3 * r ^ 2) (chainHilbertBasisNorm M_n hpos hfg (3 * r ^ 2))
      C.latticePoints intFinsuppHom = AddSubmonoid.closure (symOrbitInt (embedFinInt q ''
        (chainHilbertBasisVec M_n hpos hfg q : Set (Fin q → ℤ)))) := by
  let M : AddSubmonoid (ℕ →₀ ℤ) := C.latticePoints intFinsuppHom
  have hpos_M : Subsingleton (AddUnits M) := by
    rw [AddCommMonoid.subsingleton_addUnits_iff]
    intro a b hab
    have ha : intFinsuppHom a.1 ∈ C := PointedCone.mem_latticePoints.mp a.2
    have hb : -(intFinsuppHom a.1) ∈ C := by
      rw [← map_neg, neg_eq_of_add_eq_zero_right (congrArg Subtype.val hab)]
      exact PointedCone.mem_latticePoints.mp b.2
    have h0 : intFinsuppHom a.1 = 0 := by
      have hx : intFinsuppHom a.1 ∈ C.lineal := PointedCone.mem_lineal.mpr ⟨ha, hb⟩
      rwa [hC_pointed, Submodule.mem_bot] at hx
    exact Subtype.ext (intFinsuppHom_injective (h0.trans (map_zero _).symm))
  have hlimC : chainConeLimit (intConeChainFrom r G) = C :=
    (chainConeLimit_intConeChainFrom hr G).trans hC_gen.symm
  have hpos : ∀ n : ℕ, 1 ≤ n → Subsingleton (AddUnits (intMonoidChainFrom r G n)) :=
    subsingleton_addUnits_intMonoidChainFrom G (hlimC.symm ▸ hpos_M)
  have hnorm : ∀ n : ℕ, 1 ≤ n → (intMonoidChainFrom r G n).NSMulSaturated :=
    fun n _ ↦ nsmulSaturated_intMonoidChainFrom r G n
  have hfg : ∀ n : ℕ, 1 ≤ n → (intMonoidChainFrom r G n).FG := fun n _ ↦ fg_intMonoidChainFrom r G n
  refine ⟨hpos, hfg, ?_⟩
  let p : ℕ := 3 * r ^ 2
  have hp : 1 ≤ p := by have := one_le_pow₀ (n := 2) hr; omega
  have hC_bound : ∀ (n : ℕ) (hn : p ≤ n),
      intConeChainFrom r G n = (chainConeLimit (intConeChainFrom r G)).comap (embedFinLinear n) ∧
        ∀ v ∈ intConeChainFrom r G (n + 1), ∃ σ : Equiv.Perm (Fin (n + 1)),
          0 ≤ localSymAct (n + 1) σ v ⟨n - 1, by omega⟩ *
            localSymAct (n + 1) σ v (Fin.last n) ∧
          mergeLastTwo (Nat.succ_le_succ (hp.trans hn)) (localSymAct (n + 1) σ v) ∈
            intConeChainFrom r G n := by
    intro n hn
    obtain ⟨h1, h2⟩ := stabilizesAt_of_equiv_fg_bound (isSymConeChain_intConeChainFrom r G) hr
      (fun k hrk ↦ symConeChainFrom_ge _ hrk) hn
    refine ⟨h1, fun v hv ↦ ?_⟩
    obtain ⟨σ, hprod, hmg⟩ := h2 v hv
    exact ⟨σ, hprod, hmg⟩
  have hM_bound := monoid_merge_bound_of_cone_merge_bound (fun _ ↦ rfl)
    (chainMonoidLimit_intMonoidChainFrom r G) hp hC_bound
  let q : ℕ := max p (chainHilbertBasisNorm (intMonoidChainFrom r G) hpos hfg p)
  have hq : 1 ≤ q := hp.trans (le_max_left _ _)
  have hgen_q : ∀ n : ℕ, (hqn : q ≤ n) → intMonoidChainFrom r G n =
      AddSubmonoid.closure (localSymOrbitInt (padIntHom hqn ''
        (chainHilbertBasisVec (intMonoidChainFrom r G) hpos hfg q : Set (Fin q → ℤ)))) :=
    fun n hqn ↦ equiv_hilbertBasis_of_merge_bound (isSymMonoidChain_intMonoidChainFrom r G)
      hpos hnorm hfg hp hM_bound hqn
  have hlim_eq : C.latticePoints intFinsuppHom = chainMonoidLimit (intMonoidChainFrom r G) := by
    rw [chainMonoidLimit_intMonoidChainFrom r G, hlimC]
  exact hlim_eq.trans (chainMonoidLimit_eq_closure_symOrbitInt_of_equiv_hilbertBasis
    (isSymMonoidChain_intMonoidChainFrom r G) hpos hfg hq hgen_q)

private lemma fg_int_finset_of_fg_of_rational {n : ℕ} {C_n : PointedCone ℝ (Fin n → ℝ)}
    (hfg : C_n.FG) (hrat : ∃ S_n : Set (Fin n → ℤ),
      C_n = PointedCone.hull ℝ (Pi.intCastAddMonoidHom (Fin n) '' S_n)) :
    ∃ G_n : Finset (Fin n → ℤ),
      C_n = PointedCone.hull ℝ (Pi.intCastAddMonoidHom (Fin n) '' (G_n : Set (Fin n → ℤ))) := by
  classical
  rcases hfg with ⟨T, hT⟩
  rcases hrat with ⟨S_n, hS_n⟩
  have hex : ∀ t : T, ∃ F : Finset (Fin n → ℤ), (F : Set (Fin n → ℤ)) ⊆ S_n ∧
      t.1 ∈ PointedCone.hull ℝ (Pi.intCastAddMonoidHom (Fin n) '' (F : Set (Fin n → ℤ))) := by
    intro ⟨t, ht⟩
    have htC : t ∈ PointedCone.hull ℝ (Pi.intCastAddMonoidHom (Fin n) '' S_n) := by
      rw [← hS_n, ← hT]
      exact PointedCone.subset_hull (Finset.mem_coe.mpr ht)
    obtain ⟨c, hc_supp, hc_nonneg, hc_sum⟩ := PointedCone.mem_hull_set.mp htC
    have hmem : ∀ v ∈ c.support, ∃ z ∈ S_n, Pi.intCastAddMonoidHom (Fin n) z = v :=
      fun v hv ↦ hc_supp hv
    choose z hzS hzv using hmem
    let F : Finset (Fin n → ℤ) := c.support.attach.image fun v ↦ z v.1 v.2
    refine ⟨F, fun y hy ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨v, _, rfl⟩
      exact hzS v.1 v.2
    · change t ∈ PointedCone.hull ℝ (Pi.intCastAddMonoidHom (Fin n) '' (F : Set (Fin n → ℤ)))
      rw [← hc_sum, Finsupp.sum]
      refine Submodule.sum_mem _ fun v hv ↦ PointedCone.smul_mem _ (hc_nonneg v) ?_
      exact PointedCone.subset_hull ⟨z v hv, Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩), hzv v hv⟩
  choose Tf hTf_sub hTf_mem using hex
  let G_n : Finset (Fin n → ℤ) := T.attach.biUnion Tf
  refine ⟨G_n, le_antisymm ?_ (Submodule.span_le.mpr ?_)⟩
  · rw [← hT, Submodule.span_le]
    intro t ht
    refine Submodule.span_mono (Set.image_mono fun y hy ↦ ?_) (hTf_mem ⟨t, Finset.mem_coe.mp ht⟩)
    exact Finset.mem_coe.mpr
      (Finset.mem_biUnion.mpr ⟨⟨t, Finset.mem_coe.mp ht⟩, Finset.mem_attach _ _, hy⟩)
  · rintro _ ⟨z, hz, rfl⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hz) with ⟨t, _, hzt⟩
    rw [hS_n]
    exact PointedCone.subset_hull ⟨z, hTf_sub t (Finset.mem_coe.mpr hzt), rfl⟩

/-- **Corollary 6.3 (`c:stability-index-monoid`)**: for a stabilizing `Sym`-invariant chain of
pointed, finitely generated rational cones `C = (C_n)_{n ≥ 1}` with stability index `r`, the
associated lattice-point monoid chain `M_n = C_n ∩ ℤ^n` stabilizes with stability index at most
`max (3 * r ^ 2) ‖H_{3r²}‖`. -/
theorem monoidStabilityIndex_le_explicit {C : ∀ n : ℕ, PointedCone ℝ (Fin n → ℝ)}
    (hC : IsSymConeChain C) (hStab : IsStabilizingConeChain C)
    (hC_pointed : ∀ n : ℕ, 1 ≤ n → (C n).lineal = ⊥)
    (hC_fg : ∀ n : ℕ, 1 ≤ n → (C n).FG)
    (hC_rat : ∀ n : ℕ, 1 ≤ n → ∃ S_n : Set (Fin n → ℤ),
      C n = PointedCone.hull ℝ (Pi.intCastAddMonoidHom (Fin n) '' S_n)) :
    let M_n : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ) :=
      fun n ↦ (C n).latticePoints (Pi.intCastAddMonoidHom (Fin n))
    ∃ (hpos : ∀ n : ℕ, 1 ≤ n → Subsingleton (AddUnits (M_n n)))
      (hfg : ∀ n : ℕ, 1 ≤ n → (M_n n).FG),
      IsSymMonoidChain M_n ∧
        (∀ n : ℕ, 1 ≤ n → (M_n n).NSMulSaturated) ∧
        IsStabilizingMonoidChain M_n ∧
        monoidStabilityIndex M_n ≤
          max (3 * (coneStabilityIndex C) ^ 2)
            (chainHilbertBasisNorm M_n hpos hfg (3 * (coneStabilityIndex C) ^ 2)) := by
  let M_n : ∀ n : ℕ, AddSubmonoid (Fin n → ℤ) :=
    fun n ↦ (C n).latticePoints (Pi.intCastAddMonoidHom (Fin n))
  have hM_chain : IsSymMonoidChain M_n := by
    rw [isSymMonoidChain_def]
    refine ⟨fun n hn ↦ ?_, ?_⟩
    · rw [isLocalSymInvariantInt_def]
      intro σ u hu
      rw [SetLike.mem_coe, PointedCone.mem_latticePoints] at hu ⊢
      rw [piIntCast_localSymActInt]
      exact (hC.localSymInvariant hn).localSymAct_mem σ hu
    · rintro m n hmn hm _ ⟨u, hu, rfl⟩
      rw [PointedCone.mem_latticePoints, piIntCast_padIntHom]
      exact hC.pad_mem hmn hm (PointedCone.mem_latticePoints.mp hu)
  have hpos : ∀ n : ℕ, 1 ≤ n → Subsingleton (AddUnits (M_n n)) := by
    intro n hn
    rw [AddCommMonoid.subsingleton_addUnits_iff]
    intro a b hab
    have ha : Pi.intCastAddMonoidHom (Fin n) a.1 ∈ C n := PointedCone.mem_latticePoints.mp a.2
    have hb : -(Pi.intCastAddMonoidHom (Fin n) a.1) ∈ C n := by
      rw [← map_neg, neg_eq_of_add_eq_zero_right (congrArg Subtype.val hab)]
      exact PointedCone.mem_latticePoints.mp b.2
    have h0 : Pi.intCastAddMonoidHom (Fin n) a.1 = 0 := by
      have hx : Pi.intCastAddMonoidHom (Fin n) a.1 ∈ (C n).lineal :=
        PointedCone.mem_lineal.mpr ⟨ha, hb⟩
      rwa [hC_pointed n hn, Submodule.mem_bot] at hx
    exact Subtype.ext (funext fun j ↦ Int.cast_injective (α := ℝ) (by simpa using congr_fun h0 j))
  have hnorm : ∀ n : ℕ, 1 ≤ n → (M_n n).NSMulSaturated := fun n _ k u hku ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · exact Or.inl rfl
    · exact Or.inr (((C n).nsmul_mem_latticePoints_iff
        (Pi.intCastAddMonoidHom (Fin n)) (Nat.pos_of_ne_zero hk) u).mp hku)
  have hfg : ∀ n : ℕ, 1 ≤ n → (M_n n).FG := by
    intro n hn
    obtain ⟨G_n, hGn⟩ := fg_int_finset_of_fg_of_rational (hC_fg n hn) (hC_rat n hn)
    change ((C n).latticePoints (Pi.intCastAddMonoidHom (Fin n))).FG
    rw [hGn]
    exact (local_fg_latticePoints_of_finset_int G_n).1
  refine ⟨hpos, hfg, hM_chain, hnorm, ?_⟩
  let r : ℕ := coneStabilityIndex C
  have hr : 1 ≤ r := one_le_coneStabilityIndex hStab
  let p : ℕ := 3 * r ^ 2
  have hp : 1 ≤ p := by have := one_le_pow₀ (n := 2) hr; omega
  have hC_gen : ∀ n : ℕ, (hrn : r ≤ n) →
      C n = PointedCone.hull ℝ (localSymOrbit (padVecLinear hrn '' (C r : Set (Fin r → ℝ)))) :=
    ((stabilizesAtConeChain_iff_eq_hull_base hC).mp (stabilizesAt_coneStabilityIndex hStab)).2
  have hC_bound : ∀ (n : ℕ) (hn : p ≤ n),
      C n = (chainConeLimit C).comap (embedFinLinear n) ∧
        ∀ v ∈ C (n + 1), ∃ σ : Equiv.Perm (Fin (n + 1)),
          0 ≤ localSymAct (n + 1) σ v ⟨n - 1, by omega⟩ *
            localSymAct (n + 1) σ v (Fin.last n) ∧
          mergeLastTwo (Nat.succ_le_succ (hp.trans hn)) (localSymAct (n + 1) σ v) ∈ C n := by
    intro n hn
    obtain ⟨h1, h2⟩ := stabilizesAt_of_equiv_fg_bound hC hr hC_gen hn
    refine ⟨h1, fun v hv ↦ ?_⟩
    obtain ⟨σ, hprod, hmg⟩ := h2 v hv
    exact ⟨σ, hprod, hmg⟩
  have hlim_eq : chainMonoidLimit M_n = (chainConeLimit C).latticePoints intFinsuppHom := by
    ext x
    rw [mem_chainMonoidLimit_iff hM_chain, PointedCone.mem_latticePoints]
    constructor
    · rintro ⟨n, hn, u, hu, rfl⟩
      rw [intFinsuppHom_embedFinInt, mem_chainConeLimit_iff hC]
      exact ⟨n, hn, Pi.intCastAddMonoidHom (Fin n) u, PointedCone.mem_latticePoints.mp hu, rfl⟩
    · intro hx
      rcases (mem_chainConeLimit_iff hC).mp hx with ⟨m, hm, v, hv, hmv⟩
      let n : ℕ := max m (x.support.sup Nat.succ)
      have hmn : m ≤ n := le_max_left _ _
      have hn1 : 1 ≤ n := hm.trans hmn
      let u : Fin n → ℤ := fun i ↦ x i
      have hu_emb : embedFinInt n u = x := by
        ext j; by_cases hj : j < n
        · rw [embedFinInt_apply_lt _ hj]
        · rw [embedFinInt_apply_ge _ (not_lt.mp hj)]
          by_contra hnz
          have hlt : j + 1 ≤ n := (Finset.le_sup (f := Nat.succ)
            (Finsupp.mem_support_iff.mpr fun h ↦ hnz h.symm)).trans (le_max_right _ _)
          omega
      have huv : Pi.intCastAddMonoidHom (Fin n) u = padVecLinear hmn v := by
        apply embedFinLinear_injective n
        rw [embedFinLinear_padVecLinear, hmv, ← hu_emb, intFinsuppHom_embedFinInt]
      exact ⟨n, hn1, u, PointedCone.mem_latticePoints.mpr (huv ▸ hC.pad_mem hmn hm hv), hu_emb⟩
  have hM_bound := monoid_merge_bound_of_cone_merge_bound (fun _ ↦ rfl) hlim_eq hp hC_bound
  let q : ℕ := max p (chainHilbertBasisNorm M_n hpos hfg p)
  have hq : 1 ≤ q := hp.trans (le_max_left _ _)
  have hStab_M : StabilizesAtMonoidChain M_n q :=
    stabilizesAt_of_equiv_hilbertBasis hM_chain hpos hfg hq
      (fun n hqn ↦ equiv_hilbertBasis_of_merge_bound hM_chain hpos hnorm hfg hp hM_bound hqn)
  exact ⟨(isStabilizingMonoidChain_def M_n).mpr ⟨q, hStab_M⟩, monoidStabilityIndex_le hStab_M⟩

/-- Sharpness instantiation of `monoidStabilityIndex_le_explicit` on Example 6.4 for `a ≥ 11`:
`example64ConeChain a` satisfies all hypotheses of Corollary 6.3 and attains equality in the
stability-index bound. -/
theorem example64_satisfies_stability_bound_sharp {a : ℤ} (ha : 11 ≤ a) :
    let C := example64ConeChain a
    let M_n := example64MonoidChain a
    ∃ (hpos : ∀ n : ℕ, 1 ≤ n → Subsingleton (AddUnits (M_n n)))
      (hfg : ∀ n : ℕ, 1 ≤ n → (M_n n).FG),
      monoidStabilityIndex M_n =
        max (3 * (coneStabilityIndex C) ^ 2)
          (chainHilbertBasisNorm M_n hpos hfg (3 * (coneStabilityIndex C) ^ 2)) := by
  dsimp only
  have ha2 : 2 ≤ a := by omega
  have hpos : ∀ n : ℕ, 1 ≤ n → Subsingleton (AddUnits (example64MonoidChain a n)) :=
    subsingleton_addUnits_example64 a ha2
  have hfg : ∀ n : ℕ, 1 ≤ n → (example64MonoidChain a n).FG :=
    fg_example64MonoidChain a ha2
  refine ⟨hpos, hfg, ?_⟩
  let q : ℕ := 3 * (coneStabilityIndex (example64ConeChain a)) ^ 2
  have hq1 : 1 ≤ q := by
    dsimp only [q]
    rw [coneStabilityIndex_example64 a ha2]
    norm_num
  have hnorm_eq : chainHilbertBasisNorm (example64MonoidChain a) hpos hfg q =
      @hilbertBasisNorm q (example64MonoidChain a q) (hpos q hq1)
        ((AddMonoid.fg_iff_addSubmonoid_fg (example64MonoidChain a q)).mpr (hfg q hq1)) :=
    chainHilbertBasisNorm_of_pos (example64MonoidChain a) hpos hfg hq1
  rw [hnorm_eq]
  exact @example64_sharpness a ha (hpos q hq1)
    ((AddMonoid.fg_iff_addSubmonoid_fg (example64MonoidChain a q)).mpr (hfg q hq1))

end EquivariantGordan

end Papers.arxiv_2505_11786
