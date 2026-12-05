module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Segal, "On some relatively free pro-p
   groups", arXiv:2505.04816, https://arxiv.org/abs/2505.04816. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04816.IwasawaCoordinates

/-!
# General Skew-Symmetry Intersections (Lemmas `\ref{SsandSzeta}` & `\ref{RsmeetDelta}`)

This module establishes the full general completed-group-algebra versions of Lemmas
`\ref{SsandSzeta}` and `\ref{RsmeetDelta}` from Subsection 3.2 of Dan
Segal's *On some relatively free pro-$p$ groups* (`arXiv:2505.04816`), valid for every prime $p$
(including $p = 2$) and every continuous involutive automorphism of a finitely generated free
abelian pro-$p$ group $H$:

* `Papers.arxiv_2505_04816.freeAbelianTwoSwap`,
  `Papers.arxiv_2505_04816.prodContinuousMulEquiv`: continuous involutive generator swap on
  $X = \mathbb{Z}_p^2$ and product of continuous group isomorphisms.
* `Papers.arxiv_2505_04816.completedGroupAlgebra_skewSym_inter_zeta`: **Lemma `\ref{SsandSzeta}`**
  in full generality — for any finitely generated free abelian pro-$p$ group
  $H \cong \mathbb{Z}_p^r$ and any continuous involutive automorphism $\gamma_H : H \simeq_t^\ast H$
  ($\gamma_H^2 = 1$), letting $\gamma$ act diagonally on $S = \mathbb{Z}_p[[H \times X]]$ via
  $\gamma_H$ on $H$ and generator swap on $X = \overline{\langle x_1, x_2 \rangle}$,
  $S(1 - \gamma) \cap S\zeta = (S(1 - \gamma))\zeta = (S\zeta)(1 - \gamma)$.
* `Papers.arxiv_2505_04816.completedGroupAlgebra_skewSym_inter_tau_add_zeta_eq`:
  **Lemma `\ref{RsmeetDelta}`** as an exact set equality
  $R(1 - \gamma) \cap (R\tau + R\zeta) = (R\tau + R\zeta)(1 - \gamma)$ in
  $\mathbb{Z}_p[[X \times X]]$.

## Source correspondence

* `main.tex` (`arXiv:2505.04816`, Subsection 3.2 `\label{finalsec}`,
  lines 723–860):
  - Lemma `\ref{SsandSzeta}` (lines 726–819, arbitrary $\mathrm{Sym}_2$-action on $H$):
    `completedGroupAlgebra_skewSym_inter_zeta`.
  - Lemma `\ref{RsmeetDelta}` (lines 823–857, full set equality):
    `completedGroupAlgebra_skewSym_inter_tau_add_zeta_eq`.

## Formalization Notes

None.
-/

public section

open TauCeti

namespace Papers.arxiv_2505_04816

private lemma exists_skew_of_involution {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (γ : G ≃ₜ* G) (hγ : ∀ g, γ (γ g) = g)
    {b : completedGroupAlgebra ℤ_[p] G}
    (hb : completedGroupAlgebra.domCongr ℤ_[p] γ b = -b) :
    ∃ c : completedGroupAlgebra ℤ_[p] G,
      b = c - completedGroupAlgebra.domCongr ℤ_[p] γ c := by
  classical
  let C : OpenNormalSubgroup G → Set (completedGroupAlgebra ℤ_[p] G) := fun U ↦
    {c | completedGroupAlgebra.proj ℤ_[p] _ U (c - completedGroupAlgebra.domCongr ℤ_[p] γ c) =
      completedGroupAlgebra.proj ℤ_[p] _ U b}
  have hclosed : ∀ U, IsClosed (C U) := fun U ↦ by
    have hcont_c : Continuous
        (fun c : completedGroupAlgebra ℤ_[p] G ↦
          c - completedGroupAlgebra.domCongr ℤ_[p] γ c) := by
      rw [completedGroupAlgebra.coe_domCongr]
      exact continuous_id.sub
        (completedGroupAlgebra.continuous_map ℤ_[p] (γ : G →* G) (map_continuous γ))
    have heq : C U = ⋂ g, {c | (completedGroupAlgebra.proj ℤ_[p] _ U
        (c - completedGroupAlgebra.domCongr ℤ_[p] γ c)).coeff g =
        (completedGroupAlgebra.proj ℤ_[p] _ U b).coeff g} := by
      ext c
      simp only [C, Set.mem_iInter, ← MonoidAlgebra.coeff_inj, Finsupp.ext_iff]; exact Iff.rfl
    rw [heq]
    exact isClosed_iInter fun g ↦
      isClosed_eq ((completedGroupAlgebra.continuous_coeff_proj ℤ_[p] _ U g).comp hcont_c)
        continuous_const
  have hne : ∀ U, (C U).Nonempty := fun U ↦ by
    let W := U ⊓ U.comap (γ : G →* G) (map_continuous γ)
    have hW_inv : W.toSubgroup ≤ W.toSubgroup.comap (γ : G →* G) := fun x hx ↦ by
      rw [OpenNormalSubgroup.toSubgroup_inf, Subgroup.mem_inf] at hx
      rw [Subgroup.mem_comap, OpenNormalSubgroup.toSubgroup_inf, Subgroup.mem_inf]
      refine ⟨hx.2, ?_⟩
      change γ (γ x) ∈ U.toSubgroup; rw [hγ x]; exact hx.1
    let τ_W : Equiv.Perm (G ⧸ W.toSubgroup) :=
      { toFun := QuotientGroup.map W.toSubgroup W.toSubgroup (γ : G →* G) hW_inv
        invFun := QuotientGroup.map W.toSubgroup W.toSubgroup (γ : G →* G) hW_inv
        left_inv q := by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          rw [QuotientGroup.map_mk, QuotientGroup.map_mk]
          exact congrArg (QuotientGroup.mk' W.toSubgroup) (hγ x)
        right_inv q := by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          rw [QuotientGroup.map_mk, QuotientGroup.map_mk]
          exact congrArg (QuotientGroup.mk' W.toSubgroup) (hγ x) }
    have hτ_inv : ∀ q, τ_W (τ_W q) = q := τ_W.left_inv
    let w := completedGroupAlgebra.proj ℤ_[p] _ W b
    have hw_neg : MonoidAlgebra.mapDomain τ_W w = -w := by
      have h1 := congrArg (completedGroupAlgebra.proj ℤ_[p] _ W) hb
      rwa [completedGroupAlgebra.coe_domCongr,
        completedGroupAlgebra.proj_map_of_le ℤ_[p] (γ : G →* G) (map_continuous γ)
          W W hW_inv, map_neg] at h1
    let lo : LinearOrder (G ⧸ W.toSubgroup) := WellOrderingRel.isWellOrder.linearOrder
    let c_W : MonoidAlgebra ℤ_[p] (G ⧸ W.toSubgroup) :=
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
    change completedGroupAlgebra.proj ℤ_[p] _ U (c - completedGroupAlgebra.domCongr ℤ_[p] γ c) =
      completedGroupAlgebra.proj ℤ_[p] _ U b
    rw [← completedGroupAlgebra.mapDomain_mapOfLE_proj (inf_le_left : W ≤ U),
      ← completedGroupAlgebra.mapDomain_mapOfLE_proj (inf_le_left : W ≤ U)]
    congr 1
    rw [map_sub, completedGroupAlgebra.coe_domCongr,
      completedGroupAlgebra.proj_map_of_le ℤ_[p] (γ : G →* G) (map_continuous γ)
        W W hW_inv, hc]
    exact hc_W
  have hmono : ∀ ⦃U V : OpenNormalSubgroup G⦄, U ≤ V → C U ⊆ C V := fun U V hUV c hc ↦ by
    change completedGroupAlgebra.proj ℤ_[p] _ V (c - completedGroupAlgebra.domCongr ℤ_[p] γ c) =
      completedGroupAlgebra.proj ℤ_[p] _ V b
    rw [← completedGroupAlgebra.mapDomain_mapOfLE_proj hUV, hc,
      completedGroupAlgebra.mapDomain_mapOfLE_proj]
  obtain ⟨c', hc'⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (directed_of_isDirected_ge fun _ _ hUV ↦ hmono hUV) hne
    (fun U ↦ (hclosed U).isCompact) hclosed
  exact ⟨c', (completedGroupAlgebra.ext fun U ↦ Set.mem_iInter.mp hc' U).symm⟩

/-- Continuous involutive generator swap `(x₁, x₂) ↦ (x₂, x₁)` on the rank-2 free abelian pro-`p`
group `Multiplicative (Fin 2 → ℤ_[p])`. -/
def freeAbelianTwoSwap (p : ℕ) [Fact p.Prime] :
    Multiplicative (Fin 2 → ℤ_[p]) ≃ₜ* Multiplicative (Fin 2 → ℤ_[p]) where
  toFun g := Multiplicative.ofAdd ![g.toAdd 1, g.toAdd 0]
  invFun g := Multiplicative.ofAdd ![g.toAdd 1, g.toAdd 0]
  left_inv g := Multiplicative.toAdd.injective (funext fun i ↦ by fin_cases i <;> simp)
  right_inv g := Multiplicative.toAdd.injective (funext fun i ↦ by fin_cases i <;> simp)
  map_mul' a b := Multiplicative.toAdd.injective (funext fun i ↦ by
    simp only [toAdd_ofAdd, toAdd_mul, Pi.add_apply]; fin_cases i <;> simp)
  continuous_toFun := continuous_ofAdd.comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact (continuous_apply 1).comp continuous_toAdd
    · exact (continuous_apply 0).comp continuous_toAdd)
  continuous_invFun := continuous_ofAdd.comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact (continuous_apply 1).comp continuous_toAdd
    · exact (continuous_apply 0).comp continuous_toAdd)

/-- Product of two continuous group isomorphisms `H₁ ≃ₜ* H₂` and `K₁ ≃ₜ* K₂`. -/
def prodContinuousMulEquiv {H₁ H₂ K₁ K₂ : Type*} [Group H₁] [Group H₂] [Group K₁] [Group K₂]
    [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace K₁] [TopologicalSpace K₂]
    (eH : H₁ ≃ₜ* H₂) (eK : K₁ ≃ₜ* K₂) : (H₁ × K₁) ≃ₜ* (H₂ × K₂) where
  toFun x := (eH x.1, eK x.2)
  invFun x := (eH.symm x.1, eK.symm x.2)
  left_inv x := Prod.ext (eH.left_inv x.1) (eK.left_inv x.2)
  right_inv x := Prod.ext (eH.right_inv x.1) (eK.right_inv x.2)
  map_mul' a b := Prod.ext (map_mul eH a.1 b.1) (map_mul eK a.2 b.2)
  continuous_toFun := ((map_continuous eH).comp continuous_fst).prodMk
    ((map_continuous eK).comp continuous_snd)
  continuous_invFun := ((map_continuous eH.symm).comp continuous_fst).prodMk
    ((map_continuous eK.symm).comp continuous_snd)

private def freeAbelianProdAddEquiv (p r : ℕ) [Fact p.Prime] :
    (Multiplicative (Fin r → ℤ_[p]) × Multiplicative (Fin 2 → ℤ_[p])) ≃ₜ*
      Multiplicative (Fin (r + 2) → ℤ_[p]) where
  toFun x := Multiplicative.ofAdd (Fin.append x.1.toAdd x.2.toAdd)
  invFun g :=
    (Multiplicative.ofAdd (fun i : Fin r ↦ g.toAdd (Fin.castAdd 2 i)),
     Multiplicative.ofAdd (fun j : Fin 2 ↦ g.toAdd (Fin.natAdd r j)))
  left_inv x := by
    refine Prod.ext (Multiplicative.toAdd.injective (funext fun i ↦ ?_))
      (Multiplicative.toAdd.injective (funext fun j ↦ ?_))
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv g := by
    refine Multiplicative.toAdd.injective (funext fun k ↦ ?_)
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  map_mul' a b := by
    refine Multiplicative.toAdd.injective (funext fun k ↦ ?_)
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  continuous_toFun := continuous_ofAdd.comp (continuous_pi fun k ↦
    Fin.addCases
      (fun i ↦ by
        simp only [Fin.append_left]
        exact (continuous_apply i).comp (continuous_toAdd.comp continuous_fst))
      (fun j ↦ by
        simp only [Fin.append_right]
        exact (continuous_apply j).comp (continuous_toAdd.comp continuous_snd)) k)
  continuous_invFun :=
    (continuous_ofAdd.comp (continuous_pi fun i ↦
      (continuous_apply (Fin.castAdd 2 i)).comp continuous_toAdd)).prodMk
    (continuous_ofAdd.comp (continuous_pi fun j ↦
      (continuous_apply (Fin.natAdd r j)).comp continuous_toAdd))

/-- **Lemma `\ref{SsandSzeta}`** (full general form, Subsection 3.2 `\label{finalsec}`):
for any finitely generated free abelian pro-`p` group `H ≃ₜ* Multiplicative (Fin r → ℤ_[p])`
equipped with an arbitrary continuous involutive automorphism `γH : H ≃ₜ* H` (`γH² = id`), and
`X = Multiplicative (Fin 2 → ℤ_[p])` with the generator swap `x₁ ↔ x₂`, letting `γ` be the induced
diagonal involution on `S = completedGroupAlgebra ℤ_[p] (H × X)` and `ζ = x₁ x₂ - 1 ∈ S`, we have
`S(1 - γ) ∩ Sζ = (S(1 - γ))ζ = (Sζ)(1 - γ)` for every prime `p` (including `p = 2`). -/
theorem completedGroupAlgebra_skewSym_inter_zeta {p r : ℕ} [Fact p.Prime]
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H]
    (hH : Nonempty (H ≃ₜ* Multiplicative (Fin r → ℤ_[p])))
    (γH : H ≃ₜ* H) (hγH : ∀ h : H, γH (γH h) = h) :
    let X := Multiplicative (Fin 2 → ℤ_[p])
    let S := completedGroupAlgebra ℤ_[p] (H × X)
    let γ : S ≃ₐ[ℤ_[p]] S :=
      completedGroupAlgebra.domCongr ℤ_[p] (prodContinuousMulEquiv γH (freeAbelianTwoSwap p))
    let ζ : S :=
      completedGroupAlgebra.of ℤ_[p] (H × X) (1, Multiplicative.ofAdd (Pi.single 0 1)) *
        completedGroupAlgebra.of ℤ_[p] (H × X) (1, Multiplicative.ofAdd (Pi.single 1 1)) - 1
    ({x : S | ∃ a, x = a - γ a} ∩ {x : S | ∃ b, x = b * ζ} =
        {x : S | ∃ c, x = (c - γ c) * ζ}) ∧
      ({x : S | ∃ c, x = (c - γ c) * ζ} =
        {x : S | ∃ c, x = c * ζ - γ (c * ζ)}) := by
  intro X S γ ζ
  obtain ⟨eH⟩ := hH
  let γProd : (H × X) ≃ₜ* (H × X) := prodContinuousMulEquiv γH (freeAbelianTwoSwap p)
  have hγProd_inv : ∀ g : H × X, γProd (γProd g) = g := fun g ↦
    Prod.ext (hγH g.1) ((freeAbelianTwoSwap p).left_inv g.2)
  have hγ_inv : ∀ s : S, γ (γ s) = s := fun s ↦ by
    refine completedGroupAlgebra.ext fun U ↦ ?_
    let W := U ⊓ U.comap (γProd : H × X →* H × X) (map_continuous γProd)
    have hW_inv : W.toSubgroup ≤ W.toSubgroup.comap (γProd : H × X →* H × X) := fun x hx ↦ by
      rw [OpenNormalSubgroup.toSubgroup_inf, Subgroup.mem_inf] at hx
      rw [Subgroup.mem_comap, OpenNormalSubgroup.toSubgroup_inf, Subgroup.mem_inf]
      refine ⟨hx.2, ?_⟩
      change γProd (γProd x) ∈ U.toSubgroup; rw [hγProd_inv x]; exact hx.1
    rw [← completedGroupAlgebra.mapDomain_mapOfLE_proj (inf_le_left : W ≤ U),
      ← completedGroupAlgebra.mapDomain_mapOfLE_proj (inf_le_left : W ≤ U)]
    congr 1
    change completedGroupAlgebra.proj ℤ_[p] _ W
      (completedGroupAlgebra.domCongr ℤ_[p] γProd
        (completedGroupAlgebra.domCongr ℤ_[p] γProd s)) =
      completedGroupAlgebra.proj ℤ_[p] _ W s
    rw [completedGroupAlgebra.coe_domCongr,
      completedGroupAlgebra.proj_map_of_le ℤ_[p] (γProd : _ →* _) (map_continuous γProd)
        W W hW_inv,
      completedGroupAlgebra.proj_map_of_le ℤ_[p] (γProd : _ →* _) (map_continuous γProd)
        W W hW_inv]
    refine MonoidAlgebra.coeff_injective ?_
    rw [MonoidAlgebra.coeff_mapDomain, MonoidAlgebra.coeff_mapDomain, ← Finsupp.mapDomain_comp]
    have hid : ⇑(QuotientGroup.map W.toSubgroup W.toSubgroup (γProd : _ →* _) hW_inv) ∘
        ⇑(QuotientGroup.map W.toSubgroup W.toSubgroup (γProd : _ →* _) hW_inv) = id := by
      funext q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      simp [QuotientGroup.map_mk, hγProd_inv]
    rw [hid, Finsupp.mapDomain_id]
  have hγ_of : ∀ g : H × X,
      γ (completedGroupAlgebra.of ℤ_[p] (H × X) g) =
        completedGroupAlgebra.of ℤ_[p] (H × X) (γProd g) := fun g ↦
    completedGroupAlgebra.domCongr_of ℤ_[p] γProd g
  have hswap0 : freeAbelianTwoSwap p (Multiplicative.ofAdd (Pi.single 0 1)) =
      Multiplicative.ofAdd (Pi.single 1 1) :=
    Multiplicative.toAdd.injective (funext fun i ↦ by fin_cases i <;> simp [freeAbelianTwoSwap])
  have hswap1 : freeAbelianTwoSwap p (Multiplicative.ofAdd (Pi.single 1 1)) =
      Multiplicative.ofAdd (Pi.single 0 1) :=
    Multiplicative.toAdd.injective (funext fun i ↦ by fin_cases i <;> simp [freeAbelianTwoSwap])
  have hγ_ζ : γ ζ = ζ := by
    have h1 : γ (completedGroupAlgebra.of ℤ_[p] (H × X)
        (1, Multiplicative.ofAdd (Pi.single 0 1))) =
        completedGroupAlgebra.of ℤ_[p] (H × X) (1, Multiplicative.ofAdd (Pi.single 1 1)) := by
      rw [hγ_of]; congr 1; exact Prod.ext (map_one γH) hswap0
    have h2 : γ (completedGroupAlgebra.of ℤ_[p] (H × X)
        (1, Multiplicative.ofAdd (Pi.single 1 1))) =
        completedGroupAlgebra.of ℤ_[p] (H × X) (1, Multiplicative.ofAdd (Pi.single 0 1)) := by
      rw [hγ_of]; congr 1; exact Prod.ext (map_one γH) hswap1
    simp only [ζ, map_sub, map_mul, map_one, h1, h2]
    rw [← map_mul, ← map_mul]
    congr 2
    exact Prod.ext (by simp) (mul_comm _ _)
  let eAll : (H × X) ≃ₜ* Multiplicative (Fin (r + 2) → ℤ_[p]) :=
    (prodContinuousMulEquiv eH (ContinuousMulEquiv.refl X)).trans (freeAbelianProdAddEquiv p r)
  let Φ : S ≃ₐ[ℤ_[p]] MvPowerSeries (Fin (r + 2)) ℤ_[p] :=
    (completedGroupAlgebra.domCongr ℤ_[p] eAll).trans (mvIwasawaAlgEquiv p (r + 2))
  have hΦ_ζ : Φ ζ = zetaElem p r := by
    have hidx1_val : (idxX1 r).val = r := rfl
    have hidx2_val : (idxX2 r).val = r + 1 := rfl
    have h_nat0 : Fin.natAdd r (0 : Fin 2) = idxX1 r := Fin.ext (by simp [Fin.natAdd, hidx1_val])
    have h_nat1 : Fin.natAdd r (1 : Fin 2) = idxX2 r := Fin.ext (by simp [Fin.natAdd, hidx2_val])
    have h_cast_ne1 : ∀ i : Fin r, Fin.castAdd 2 i ≠ idxX1 r := fun i h ↦ by
      have hv : i.val = r := by simpa [hidx1_val] using congrArg Fin.val h
      omega
    have h_cast_ne2 : ∀ i : Fin r, Fin.castAdd 2 i ≠ idxX2 r := fun i h ↦ by
      have hv : i.val = r + 1 := by simpa [hidx2_val] using congrArg Fin.val h
      omega
    have he0 : eAll (1, Multiplicative.ofAdd (Pi.single 0 1)) =
        Multiplicative.ofAdd (Pi.single (idxX1 r) 1) := by
      refine Multiplicative.toAdd.injective (funext fun k ↦ ?_)
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [eAll, prodContinuousMulEquiv, freeAbelianProdAddEquiv, Fin.append_left,
          Pi.single_eq_of_ne (h_cast_ne1 i)]
      · fin_cases j
        · have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
          rw [h0]
          simp only [eAll, prodContinuousMulEquiv, freeAbelianProdAddEquiv,
            ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.coe_mk, MulEquiv.coe_mk,
            Equiv.coe_fn_mk, map_one, ContinuousMulEquiv.refl_apply, toAdd_ofAdd, toAdd_one,
            Fin.append_right]
          rw [h_nat0, Pi.single_eq_same, Pi.single_eq_same]
        · have h1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
          rw [h1]
          simp only [eAll, prodContinuousMulEquiv, freeAbelianProdAddEquiv,
            ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.coe_mk, MulEquiv.coe_mk,
            Equiv.coe_fn_mk, map_one, ContinuousMulEquiv.refl_apply, toAdd_ofAdd, toAdd_one,
            Fin.append_right]
          rw [h_nat1, Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (idxX1_ne_idxX2 r).symm]
    have he1 : eAll (1, Multiplicative.ofAdd (Pi.single 1 1)) =
        Multiplicative.ofAdd (Pi.single (idxX2 r) 1) := by
      refine Multiplicative.toAdd.injective (funext fun k ↦ ?_)
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [eAll, prodContinuousMulEquiv, freeAbelianProdAddEquiv, Fin.append_left,
          Pi.single_eq_of_ne (h_cast_ne2 i)]
      · fin_cases j
        · have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
          rw [h0]
          simp only [eAll, prodContinuousMulEquiv, freeAbelianProdAddEquiv,
            ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.coe_mk, MulEquiv.coe_mk,
            Equiv.coe_fn_mk, map_one, ContinuousMulEquiv.refl_apply, toAdd_ofAdd, toAdd_one,
            Fin.append_right]
          rw [h_nat0, Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (idxX1_ne_idxX2 r)]
        · have h1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
          rw [h1]
          simp only [eAll, prodContinuousMulEquiv, freeAbelianProdAddEquiv,
            ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.coe_mk, MulEquiv.coe_mk,
            Equiv.coe_fn_mk, map_one, ContinuousMulEquiv.refl_apply, toAdd_ofAdd, toAdd_one,
            Fin.append_right]
          rw [h_nat1, Pi.single_eq_same, Pi.single_eq_same]
    have hdom0 : completedGroupAlgebra.domCongr ℤ_[p] eAll
        (completedGroupAlgebra.of ℤ_[p] (H × X) (1, Multiplicative.ofAdd (Pi.single 0 1))) =
        completedGroupAlgebra.of ℤ_[p] (Multiplicative (Fin (r + 2) → ℤ_[p]))
          (Multiplicative.ofAdd (Pi.single (idxX1 r) 1)) := by
      rw [completedGroupAlgebra.domCongr_of, he0]
    have hdom1 : completedGroupAlgebra.domCongr ℤ_[p] eAll
        (completedGroupAlgebra.of ℤ_[p] (H × X) (1, Multiplicative.ofAdd (Pi.single 1 1))) =
        completedGroupAlgebra.of ℤ_[p] (Multiplicative (Fin (r + 2) → ℤ_[p]))
          (Multiplicative.ofAdd (Pi.single (idxX2 r) 1)) := by
      rw [completedGroupAlgebra.domCongr_of, he1]
    simp only [Φ, ζ, AlgEquiv.trans_apply, map_sub, map_mul, map_one, hdom0, hdom1,
      mvIwasawaAlgEquiv_of_single, zetaElem_def, varXi1_def, varXi2_def]
    ring
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    have hΦ0 : zetaElem p r = 0 := by rw [← hΦ_ζ, h0, map_zero]
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (idxX1 r) 1)) hΦ0
    have hne12 : idxX1 r ≠ idxX2 r := idxX1_ne_idxX2 r
    have hmul0 : MvPowerSeries.coeff (Finsupp.single (idxX1 r) 1)
        (MvPowerSeries.X (idxX1 r) * MvPowerSeries.X (idxX2 r) :
          MvPowerSeries (Fin (r + 2)) ℤ_[p]) = 0 := by
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
      split_ifs with h1 h2
      · exfalso
        have hsum := Finset.mem_antidiagonal.mp hx
        rw [h1, h2] at hsum
        have h2' := congrArg (fun f : Fin (r + 2) →₀ ℕ ↦ f (idxX2 r)) hsum
        simp [Finsupp.single_eq_of_ne hne12.symm] at h2'
      · ring
      · ring
      · ring
    have hc_zeta : MvPowerSeries.coeff (Finsupp.single (idxX1 r) 1) (zetaElem p r) = 1 := by
      simp only [zetaElem_def, varXi1_def, varXi2_def, map_add, hmul0, add_zero,
        MvPowerSeries.coeff_X, Finsupp.single_left_inj (by norm_num : (1 : ℕ) ≠ 0),
        ↓reduceIte, hne12, add_zero]
    rw [hc_zeta, map_zero] at hc
    exact one_ne_zero hc
  have hS_noZeroDiv : ∀ u v : S, u * v = 0 → u = 0 ∨ v = 0 := fun u v huv ↦ by
    have hΦuv : Φ u * Φ v = 0 := by rw [← map_mul, huv, map_zero]
    rcases mul_eq_zero.mp hΦuv with hu | hv
    · exact Or.inl (Φ.injective (by rw [hu, map_zero]))
    · exact Or.inr (Φ.injective (by rw [hv, map_zero]))
  have hsecond : {x : S | ∃ c, x = (c - γ c) * ζ} = {x : S | ∃ c, x = c * ζ - γ (c * ζ)} := by
    ext x
    constructor <;> (rintro ⟨c, rfl⟩; refine ⟨c, ?_⟩; rw [map_mul, hγ_ζ, sub_mul])
  refine ⟨?_, hsecond⟩
  ext x
  constructor
  · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    have hγ_eq := congrArg γ hb
    rw [map_sub, hγ_inv, map_mul, hγ_ζ] at hγ_eq
    have hsum : (γ b + b) * ζ = 0 := by
      rw [add_mul, ← hγ_eq, ← hb]; abel
    have hγb : γ b = -b := eq_neg_of_add_eq_zero_left
      ((hS_noZeroDiv (γ b + b) ζ hsum).resolve_right hζ_ne)
    obtain ⟨c, hc⟩ := exists_skew_of_involution γProd hγProd_inv hγb
    exact ⟨c, by rw [hb, hc]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c * ζ, by rw [map_mul, hγ_ζ, sub_mul]⟩, ⟨c - γ c, rfl⟩⟩

/-- Set-equality completed-group-algebra version of Lemma `\ref{RsmeetDelta}`:
`R(1 - γ) ∩ (Rτ + Rζ) = (Rτ + Rζ)(1 - γ)` in
`completedGroupAlgebra ℤ_[p] (AbelianQuot p × AbelianQuot p)`. -/
theorem completedGroupAlgebra_skewSym_inter_tau_add_zeta_eq (p : ℕ) [Fact p.Prime] :
    let R := completedGroupAlgebra ℤ_[p] (AbelianQuot p × AbelianQuot p)
    let γ : R ≃ₐ[ℤ_[p]] R :=
      (iwasawaTwoProdMvPowerSeriesEquiv p).trans
        ((gammaAlgEquiv sigmaTwo).trans (iwasawaTwoProdMvPowerSeriesEquiv p).symm)
    let τ : R :=
      completedGroupAlgebra.of ℤ_[p] _ ((genX p : AbelianQuot p), 1) *
        completedGroupAlgebra.of ℤ_[p] _ ((genY p : AbelianQuot p), 1) - 1
    let ζ : R :=
      completedGroupAlgebra.of ℤ_[p] _ (1, (genX p : AbelianQuot p)) *
        completedGroupAlgebra.of ℤ_[p] _ (1, (genY p : AbelianQuot p)) - 1
    {x : R | ∃ r_el, x = r_el - γ r_el} ∩ {x : R | ∃ a b, x = a * τ + b * ζ} =
      {x : R | ∃ u v, x = (u * τ + v * ζ) - γ (u * τ + v * ζ)} := by
  intro R γ τ ζ
  let Φ := iwasawaTwoProdMvPowerSeriesEquiv p
  have htau_def : tauElem p =
      MvPowerSeries.X (0 : Fin 4) + MvPowerSeries.X 1 +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 := rfl
  have hτ : Φ τ = tauElem p := by
    rw [htau_def]
    simp only [τ, Φ, map_sub, map_mul, map_one,
      iwasawaTwoProdMvPowerSeriesEquiv_genX_fst, iwasawaTwoProdMvPowerSeriesEquiv_genY_fst]
    ring
  have hζ : Φ ζ = zetaElem p 2 := by
    have h2 : idxX1 2 = 2 := rfl
    have h3 : idxX2 2 = 3 := rfl
    simp only [ζ, Φ, map_sub, map_mul, map_one,
      iwasawaTwoProdMvPowerSeriesEquiv_genX_snd, iwasawaTwoProdMvPowerSeriesEquiv_genY_snd,
      zetaElem_def, varXi1_def, varXi2_def, h2, h3]; ring
  have hγ : ∀ x, Φ (γ x) = gammaAlgEquiv sigmaTwo (Φ x) := fun x ↦ by simp [γ, Φ]
  ext x
  constructor
  · rintro ⟨⟨r_el, rfl⟩, ⟨a, b, hab⟩⟩
    exact completedGroupAlgebra_skewSym_inter_tau_add_zeta p r_el a b hab
  · rintro ⟨u, v, rfl⟩
    have hmem := (mem_skewSym_inter_tau_add_zeta_iff (Φ ((u * τ + v * ζ) - γ (u * τ + v * ζ)))).mpr
      ⟨Φ u, Φ v, by rw [map_sub, hγ, map_add, map_mul, map_mul, hτ, hζ, skew_def]⟩
    obtain ⟨_, ⟨a', b', hab'⟩⟩ := hmem
    refine ⟨⟨u * τ + v * ζ, rfl⟩, ⟨Φ.symm a', Φ.symm b', ?_⟩⟩
    apply Φ.injective
    rw [hab', map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
      hτ, hζ]

end Papers.arxiv_2505_04816
