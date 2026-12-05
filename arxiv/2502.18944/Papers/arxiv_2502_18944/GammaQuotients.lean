module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, "Automorphisms and
   quotients of 2-colored quasi best match graphs", arXiv:2502.18944 (v1),
   https://arxiv.org/abs/2502.18944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18944.Basic
public import Papers.arxiv_2502_18944.CompleteBipartite
public import PaperLib.Combinatorics.Digraph.Quotient

/-!
# Color-Preserving Orbit Quotients and Subnormal Series of 2-qBMGs

This module formalizes the hereditary quotient theorem (Section 3) and the subnormal/normal
quotient-series results (Sections 1 and 2.2) of Annachiara Korchmaros, "Automorphisms and quotients
of 2-colored quasi best match graphs" (`arXiv:2502.18944v1`), placed in
`namespace Papers.arxiv_2502_18944`:

1. **Hereditary theorem for `Γ`-quotients (`isTwoQBMG_orbitQuotient`)**: for any 2-qBMG
   `(D, U, W)` and subgroup `Γ ≤ D.colorPreservingAut U`, the orbit quotient `D.orbitQuotient Γ`
   is again a 2-qBMG with color classes `D.orbitQuotientHom Γ '' U` and
   `D.orbitQuotientHom Γ '' W`.
2. **Subnormal and normal series (`orbitQuotientActHom_mem_colorPreservingAut`,
   `colorPreservingAutOrbitQuotientActHom`, `isTwoQBMG_subnormal_series`,
   `isTwoQBMG_normal_series`, `isTwoQBMG_intermediate_quotient`)**: intermediate quotients along
   a subnormal or normal series of `D.colorPreservingAut U` (and general intermediate subgroups
   `Γ ≤ Δ ≤ Aut_I(D)`) form 2-qBMGs with inherited color-preserving actions and cover coherence.
3. **Color-preserving and normality requirements
   (`exists_nonColorPreserving_orbitQuotient_not_isBipartite`,
   `exists_nonNormal_subgroup_not_preserve_orbits`)**: orbit quotients by non-color-preserving
   subgroups need not be bipartite, and non-normal subgroups `Γ ≤ Δ` fail to preserve orbits.

## Main declarations

- `Papers.arxiv_2502_18944.isBipartiteWith_orbitQuotient`,
  `Papers.arxiv_2502_18944.isTwoQBMG_orbitQuotient`
- `Papers.arxiv_2502_18944.orbitQuotientActHom_mem_colorPreservingAut`,
  `Papers.arxiv_2502_18944.colorPreservingAutOrbitQuotientActHom`,
  `Papers.arxiv_2502_18944.isTwoQBMG_subnormal_step`,
  `Papers.arxiv_2502_18944.isTwoQBMG_subnormal_series`,
  `Papers.arxiv_2502_18944.isTwoQBMG_normal_series`,
  `Papers.arxiv_2502_18944.isTwoQBMG_intermediate_quotient`,
  `Papers.arxiv_2502_18944.isTwoQBMG_intermediate_quotient_normal`
- `Papers.arxiv_2502_18944.exists_nonColorPreserving_orbitQuotient_not_isBipartite`,
  `Papers.arxiv_2502_18944.exists_nonNormal_subgroup_not_preserve_orbits`

## Source correspondence (`main_arxiv.tex`)

- `L107-108`, `L155-156`: `orbitQuotientActHom_mem_colorPreservingAut`,
  `colorPreservingAutOrbitQuotientActHom`, `isTwoQBMG_subnormal_step`,
  `isTwoQBMG_subnormal_series`, `isTwoQBMG_normal_series`,
  `isTwoQBMG_intermediate_quotient`, `isTwoQBMG_intermediate_quotient_normal`,
  `exists_nonColorPreserving_orbitQuotient_not_isBipartite`,
  `exists_nonNormal_subgroup_not_preserve_orbits`.
- `L175-187` (`Theorem pro02112024`): `isBipartiteWith_orbitQuotient`, `isTwoQBMG_orbitQuotient`.

## Formalization Notes

None in this module (counterexamples to injectivity of `Aut_I(D) / Γ` appear in
`QuotientInjectivity.lean` and Figures 1–3 appear in `QuotientWitnesses.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2502_18944

open Digraph

/-! ### 1. Bipartiteness and 2-qBMG Hereditary Theorem for `Γ`-Quotients -/

section GammaQuotient
variable {V : Type*}

/-- Every color-preserving orbit quotient `D.orbitQuotient Γ` (`Γ ≤ D.colorPreservingAut U`) of a
bipartite digraph `(D, U, W)` is bipartite with image parts `D.orbitQuotientHom Γ '' U` and
`D.orbitQuotientHom Γ '' W`. -/
theorem isBipartiteWith_orbitQuotient {D : Digraph V} {U W : Set V} (hbip : D.IsBipartiteWith U W)
    {Γ : Subgroup (D.Iso D)} (hΓ : Γ ≤ D.colorPreservingAut U) :
    (D.orbitQuotient Γ).IsBipartiteWith
      (D.orbitQuotientHom Γ '' U) (D.orbitQuotientHom Γ '' W) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, hEq⟩
    change (⟦w⟧ : MulAction.orbitRel.Quotient Γ V) = ⟦u⟧ at hEq
    rw [Quotient.eq] at hEq
    rcases hEq with ⟨γ, hγ⟩
    change (γ : D.Iso D) u = w at hγ
    have hγu : (γ : D.Iso D) u ∈ U := (hΓ γ.2 u).mpr hu
    exact hbip.not_mem_right_of_mem_left (hγ ▸ hγu) hw
  union_eq := by
    rw [← Set.image_union, hbip.union_eq, Set.image_univ]
    exact Set.range_eq_univ.mpr Quotient.mk_surjective
  mem_of_adj a b hadj := by
    rw [orbitQuotient_adj] at hadj
    rcases hadj with ⟨u, v, rfl, rfl, huv⟩
    rcases hbip.mem_of_adj huv with ⟨huU, hvW⟩ | ⟨huW, hvU⟩
    · exact .inl ⟨⟨u, huU, rfl⟩, ⟨v, hvW, rfl⟩⟩
    · exact .inr ⟨⟨u, huW, rfl⟩, ⟨v, hvU, rfl⟩⟩

/-- Every orbit quotient `D.orbitQuotient Γ` of a digraph satisfying `(N1)` satisfies `(N1)`. -/
theorem hasN1_orbitQuotient {D : Digraph V} (h1 : HasN1 D) (Γ : Subgroup (D.Iso D)) :
    HasN1 (D.orbitQuotient Γ) := by
  intro A B C T hAT hBC hTC
  obtain ⟨u₁, rfl⟩ := Quotient.exists_rep A
  obtain ⟨w₂, rfl⟩ := Quotient.exists_rep B
  obtain ⟨u₂, rfl⟩ := Quotient.exists_rep C
  obtain ⟨w₁, rfl⟩ := Quotient.exists_rep T
  rw [orbitQuotient_adj_mk] at hAT hTC
  rw [orbitQuotient_adj_mk_left] at hBC
  rcases hAT with ⟨γ₁, h₁⟩
  rcases hTC with ⟨γ₂, h₂⟩
  rcases hBC with ⟨γ₃, h₃⟩
  have h₂' : D.Adj (γ₁ • w₁) ((γ₁ * γ₂) • u₂) := by
    rw [mul_smul, Subgroup.smul_def, Subgroup.smul_def, RelIso.smul_def, RelIso.smul_def]
    exact γ₁.1.map_rel_iff.mpr h₂
  have h₃' : D.Adj ((γ₁ * γ₂ * γ₃) • w₂) ((γ₁ * γ₂) • u₂) := by
    rw [mul_smul, Subgroup.smul_def, RelIso.smul_def]
    exact (γ₁ * γ₂).1.map_rel_iff.mpr h₃
  rcases h1 h₁ h₃' h₂' with huw | hwu
  · exact .inl (orbitQuotient_adj_mk.mpr ⟨γ₁ * γ₂ * γ₃, huw⟩)
  · exact .inr (orbitQuotient_adj_mk_left.mpr ⟨γ₁ * γ₂ * γ₃, hwu⟩)

/-- Every orbit quotient `D.orbitQuotient Γ` of a digraph satisfying `(N2)` satisfies `(N2)`. -/
theorem hasN2_orbitQuotient {D : Digraph V} (h2 : HasN2 D) (Γ : Subgroup (D.Iso D)) :
    HasN2 (D.orbitQuotient Γ) := by
  intro A B C E hAB hBC hCE
  obtain ⟨u, rfl⟩ := Quotient.exists_rep A
  obtain ⟨v, rfl⟩ := Quotient.exists_rep B
  obtain ⟨w, rfl⟩ := Quotient.exists_rep C
  obtain ⟨t, rfl⟩ := Quotient.exists_rep E
  rw [orbitQuotient_adj_mk] at hAB hBC hCE
  rcases hAB with ⟨γ₁, h₁⟩
  rcases hBC with ⟨γ₂, h₂⟩
  rcases hCE with ⟨γ₃, h₃⟩
  have h₂' : D.Adj (γ₁ • v) ((γ₁ * γ₂) • w) := by
    rw [mul_smul, Subgroup.smul_def, Subgroup.smul_def, RelIso.smul_def, RelIso.smul_def]
    exact γ₁.1.map_rel_iff.mpr h₂
  have h₃' : D.Adj ((γ₁ * γ₂) • w) ((γ₁ * γ₂ * γ₃) • t) := by
    rw [mul_smul, Subgroup.smul_def, Subgroup.smul_def, RelIso.smul_def, RelIso.smul_def]
    exact (γ₁ * γ₂).1.map_rel_iff.mpr h₃
  exact orbitQuotient_adj_mk.mpr ⟨γ₁ * γ₂ * γ₃, h2 h₁ h₂' h₃'⟩

/-- Every orbit quotient `D.orbitQuotient Γ` of a digraph satisfying `(N3)` satisfies `(N3)`. -/
theorem hasN3_orbitQuotient {D : Digraph V} (h3 : HasN3 D) (Γ : Subgroup (D.Iso D)) :
    HasN3 (D.orbitQuotient Γ) := by
  rw [hasN3_iff_adj] at h3 ⊢
  intro A B C hAC hBC
  obtain ⟨u, rfl⟩ := Quotient.exists_rep A
  obtain ⟨v, rfl⟩ := Quotient.exists_rep B
  obtain ⟨w, rfl⟩ := Quotient.exists_rep C
  rw [orbitQuotient_adj_mk] at hAC
  rw [orbitQuotient_adj_mk_left] at hBC
  rcases hAC with ⟨γ₁, h₁⟩
  rcases hBC with ⟨γ₂, h₂⟩
  have h₂' : D.Adj ((γ₁ * γ₂) • v) (γ₁ • w) := by
    rw [mul_smul, Subgroup.smul_def, Subgroup.smul_def, RelIso.smul_def, RelIso.smul_def]
    exact γ₁.1.map_rel_iff.mpr h₂
  rcases h3 h₁ h₂' with hsub | hsub
  · left; intro X hAX
    obtain ⟨x, rfl⟩ := Quotient.exists_rep X
    rcases orbitQuotient_adj_mk.mp hAX with ⟨γ, hux⟩
    exact orbitQuotient_mk_adj_iff.mpr
      ⟨(γ₁ * γ₂) • v, MulAction.mem_orbit _ _, γ • x, MulAction.mem_orbit _ _, hsub (γ • x) hux⟩
  · right; intro X hBX
    obtain ⟨x, rfl⟩ := Quotient.exists_rep X
    rcases orbitQuotient_adj_mk.mp hBX with ⟨γ, hvx⟩
    have hvx' : D.Adj ((γ₁ * γ₂) • v) ((γ₁ * γ₂ * γ) • x) := by
      rw [mul_smul, Subgroup.smul_def, Subgroup.smul_def, RelIso.smul_def, RelIso.smul_def]
      exact (γ₁ * γ₂).1.map_rel_iff.mpr hvx
    exact orbitQuotient_adj_mk.mpr ⟨γ₁ * γ₂ * γ, hsub ((γ₁ * γ₂ * γ) • x) hvx'⟩

/-- **Theorem 3.1 (`pro02112024`)**: if `(D, U, W)` is a 2-qBMG and `Γ ≤ D.colorPreservingAut U`,
then the `Γ`-quotient `D.orbitQuotient Γ` is also a 2-qBMG with parts `D.orbitQuotientHom Γ '' U`
and `D.orbitQuotientHom Γ '' W`. -/
theorem isTwoQBMG_orbitQuotient {D : Digraph V} {U W : Set V} (h : IsTwoQBMG D U W)
    {Γ : Subgroup (D.Iso D)} (hΓ : Γ ≤ D.colorPreservingAut U) :
    IsTwoQBMG (D.orbitQuotient Γ)
      (D.orbitQuotientHom Γ '' U) (D.orbitQuotientHom Γ '' W) :=
  have hbip := isBipartiteWith_orbitQuotient h.isBipartiteWith hΓ
  ⟨hbip, hbip.isLoopless, hasN1_orbitQuotient h.hasN1 Γ, hasN2_orbitQuotient h.hasN2 Γ,
    hasN3_orbitQuotient h.hasN3 Γ⟩

end GammaQuotient

/-! ### 2. Subnormal Series, Normal Series, and Inherited Color-Preserving Actions -/

section Series
variable {V : Type*}

/-- For `N ≤ G ≤ D.colorPreservingAut U` with `N.subgroupOf G` normal in `G`, the inherited
action `D.orbitQuotientActHom hNG` maps into `(D.orbitQuotient N).colorPreservingAut
(D.orbitQuotientHom N '' U)`. -/
theorem orbitQuotientActHom_mem_colorPreservingAut {D : Digraph V} {U : Set V}
    {N G : Subgroup (D.Iso D)} (hNG : N ≤ G) [(N.subgroupOf G).Normal]
    (hG : G ≤ D.colorPreservingAut U) (q : G ⧸ N.subgroupOf G) :
    D.orbitQuotientActHom hNG q ∈
      (D.orbitQuotient N).colorPreservingAut (D.orbitQuotientHom N '' U) := by
  refine QuotientGroup.induction_on q fun g a ↦ ?_
  obtain ⟨v, rfl⟩ := Quotient.exists_rep a
  rw [orbitQuotientActHom_mk_apply]
  constructor
  · rintro ⟨u, hu, hEq⟩
    change (⟦u⟧ : MulAction.orbitRel.Quotient N V) = ⟦(g : D.Iso D) v⟧ at hEq
    rw [Quotient.eq] at hEq
    rcases hEq with ⟨n, hn⟩
    change (n : D.Iso D) ((g : D.Iso D) v) = u at hn
    have hgv : (g : D.Iso D) v ∈ U := (hG (hNG n.2) ((g : D.Iso D) v)).mp (hn ▸ hu)
    exact ⟨v, (hG g.2 v).mp hgv, rfl⟩
  · rintro ⟨u, hu, hEq⟩
    change (⟦u⟧ : MulAction.orbitRel.Quotient N V) = ⟦v⟧ at hEq
    rw [Quotient.eq] at hEq
    rcases hEq with ⟨n, hn⟩
    change (n : D.Iso D) v = u at hn
    have hvU : v ∈ U := (hG (hNG n.2) v).mp (hn ▸ hu)
    exact ⟨(g : D.Iso D) v, (hG g.2 v).mpr hvU, rfl⟩

/-- The inherited color-preserving action homomorphism
`(G ⧸ N.subgroupOf G) →* (D.orbitQuotient N).colorPreservingAut (D.orbitQuotientHom N '' U)`. -/
def colorPreservingAutOrbitQuotientActHom {D : Digraph V} {U : Set V}
    {N G : Subgroup (D.Iso D)} (hNG : N ≤ G) [(N.subgroupOf G).Normal]
    (hG : G ≤ D.colorPreservingAut U) :
    (G ⧸ N.subgroupOf G) →*
      ((D.orbitQuotient N).colorPreservingAut (D.orbitQuotientHom N '' U)) :=
  (D.orbitQuotientActHom hNG).codRestrict
    ((D.orbitQuotient N).colorPreservingAut (D.orbitQuotientHom N '' U))
    (orbitQuotientActHom_mem_colorPreservingAut hNG hG)

@[simp] theorem colorPreservingAutOrbitQuotientActHom_apply {D : Digraph V} {U : Set V}
    {N G : Subgroup (D.Iso D)} (hNG : N ≤ G) [(N.subgroupOf G).Normal]
    (hG : G ≤ D.colorPreservingAut U) (g : G) (v : V) :
    ((colorPreservingAutOrbitQuotientActHom hNG hG (g : G ⧸ N.subgroupOf G) :
      (D.orbitQuotient N).Iso (D.orbitQuotient N)) ⟦v⟧) = ⟦(g : D.Iso D) v⟧ := rfl

/-- Intermediate step in a subnormal tower: for `Γ ≤ Δ ≤ D.colorPreservingAut U` with
`Γ.subgroupOf Δ` normal in `Δ`, `D.orbitQuotient Δ` is isomorphic to the quotient of the 2-qBMG
`D.orbitQuotient Γ` by `(D.orbitQuotientActHom hΓΔ).range`, which preserves color classes. -/
theorem isTwoQBMG_subnormal_step {D : Digraph V} {U W : Set V} (h : IsTwoQBMG D U W)
    {Γ Δ : Subgroup (D.Iso D)} (hΓΔ : Γ ≤ Δ) [(Γ.subgroupOf Δ).Normal]
    (hΔ : Δ ≤ D.colorPreservingAut U) :
    IsTwoQBMG (D.orbitQuotient Γ) (D.orbitQuotientHom Γ '' U) (D.orbitQuotientHom Γ '' W) ∧
    IsTwoQBMG (D.orbitQuotient Δ) (D.orbitQuotientHom Δ '' U) (D.orbitQuotientHom Δ '' W) ∧
    Nonempty (((D.orbitQuotient Γ).orbitQuotient (D.orbitQuotientActHom hΓΔ).range).Iso
      (D.orbitQuotient Δ)) ∧
    (D.orbitQuotientActHom hΓΔ).range ≤
      (D.orbitQuotient Γ).colorPreservingAut (D.orbitQuotientHom Γ '' U) :=
  ⟨isTwoQBMG_orbitQuotient h (hΓΔ.trans hΔ),
   isTwoQBMG_orbitQuotient h hΔ,
   ⟨D.orbitQuotientOrbitQuotientIso hΓΔ⟩,
   fun _ ⟨_, hg⟩ ↦ hg ▸ orbitQuotientActHom_mem_colorPreservingAut hΓΔ hΔ _⟩

/-- **Subnormal series of 2-qBMGs (`L107-108`)**: along any subnormal chain
`⊥ = Γ 0 ≤ Γ 1 ≤ ⋯ ≤ Γ k ≤ D.colorPreservingAut U`, each quotient `D.orbitQuotient (Γ i)` is a
2-qBMG, each step `Γ i.castSucc ≤ Γ i.succ` yields an inherited color-preserving action of
`Γ i.succ ⧸ (Γ i.castSucc).subgroupOf (Γ i.succ)` on `D.orbitQuotient (Γ i.castSucc)`, and
`D.orbitQuotient (Γ i.succ)` is isomorphic to the corresponding quotient of
`D.orbitQuotient (Γ i.castSucc)`. -/
theorem isTwoQBMG_subnormal_series {D : Digraph V} {U W : Set V} (h : IsTwoQBMG D U W)
    {k : ℕ} (Γ : Fin (k + 1) → Subgroup (D.Iso D))
    (hmono : Monotone Γ) (htop : Γ (Fin.last k) ≤ D.colorPreservingAut U)
    (hnorm : ∀ i : Fin k, ((Γ i.castSucc).subgroupOf (Γ i.succ)).Normal) :
    (∀ i : Fin (k + 1), IsTwoQBMG (D.orbitQuotient (Γ i))
      (D.orbitQuotientHom (Γ i) '' U) (D.orbitQuotientHom (Γ i) '' W)) ∧
    ∀ i : Fin k,
      let _ := hnorm i
      (D.orbitQuotientActHom (hmono (Fin.castSucc_le_succ i))).range ≤
        (D.orbitQuotient (Γ i.castSucc)).colorPreservingAut
          (D.orbitQuotientHom (Γ i.castSucc) '' U) ∧
      Nonempty (((D.orbitQuotient (Γ i.castSucc)).orbitQuotient
        (D.orbitQuotientActHom (hmono (Fin.castSucc_le_succ i))).range).Iso
          (D.orbitQuotient (Γ i.succ))) := by
  refine ⟨fun i ↦ isTwoQBMG_orbitQuotient h ((hmono (Fin.le_last i)).trans htop), fun i ↦ ?_⟩
  let _ := hnorm i
  have hle : Γ i.castSucc ≤ Γ i.succ := hmono (Fin.castSucc_le_succ i)
  have hstep := isTwoQBMG_subnormal_step h hle ((hmono (Fin.le_last i.succ)).trans htop)
  exact ⟨hstep.2.2.2, hstep.2.2.1⟩

/-- **Normal series of 2-qBMGs (`L107-108`)**: along a normal series
`{1} = Γ₀ ≤ Γ₁ ≤ ⋯ ≤ Γ_k = Aut_I(D)` with `Γ i ⊴ Aut_I(D)`, every `Γ_i`-quotient
`D.orbitQuotient (Γ i)` is a 2-qBMG, receives the inherited color-preserving action of
`Aut_I(D) ⧸ Γ_i`, and quotients further by its image to `D.orbitQuotient (Aut_I(D))`. -/
theorem isTwoQBMG_normal_series {D : Digraph V} {U W : Set V} (h : IsTwoQBMG D U W)
    {k : ℕ} (Γ : Fin (k + 1) → Subgroup (D.Iso D))
    (hle : ∀ i : Fin (k + 1), Γ i ≤ D.colorPreservingAut U)
    (hnorm : ∀ i : Fin (k + 1), ((Γ i).subgroupOf (D.colorPreservingAut U)).Normal) :
    ∀ i : Fin (k + 1),
      let _ := hnorm i
      IsTwoQBMG (D.orbitQuotient (Γ i))
        (D.orbitQuotientHom (Γ i) '' U) (D.orbitQuotientHom (Γ i) '' W) ∧
      (D.orbitQuotientActHom (hle i)).range ≤
        (D.orbitQuotient (Γ i)).colorPreservingAut (D.orbitQuotientHom (Γ i) '' U) ∧
      Nonempty (((D.orbitQuotient (Γ i)).orbitQuotient (D.orbitQuotientActHom (hle i)).range).Iso
        (D.orbitQuotient (D.colorPreservingAut U))) := fun i ↦ by
  let _ := hnorm i
  have hstep := isTwoQBMG_subnormal_step h (hle i) le_rfl
  exact ⟨hstep.1, hstep.2.2.2, hstep.2.2.1⟩

/-- **Intermediate `Δ`-cover coherence (`L156`)**: for any intermediate subgroup
`Γ ≤ Δ ≤ D.colorPreservingAut U`, both `D.orbitQuotient Γ` and `D.orbitQuotient Δ` are 2-qBMGs,
the canonical projection `D.orbitQuotientHomOfLe hΓΔ` is surjective, and `D.orbitQuotient Δ` is
isomorphic to the quotient of `D.orbitQuotient Γ` by the kernel of `D.orbitQuotientHomOfLe hΓΔ`.
-/
theorem isTwoQBMG_intermediate_quotient {D : Digraph V} {U W : Set V} (h : IsTwoQBMG D U W)
    {Γ Δ : Subgroup (D.Iso D)} (hΓΔ : Γ ≤ Δ) (hΔ : Δ ≤ D.colorPreservingAut U) :
    IsTwoQBMG (D.orbitQuotient Γ) (D.orbitQuotientHom Γ '' U) (D.orbitQuotientHom Γ '' W) ∧
    IsTwoQBMG (D.orbitQuotient Δ) (D.orbitQuotientHom Δ '' U) (D.orbitQuotientHom Δ '' W) ∧
    Function.Surjective (D.orbitQuotientHomOfLe hΓΔ) ∧
    Nonempty (((D.orbitQuotient Γ).quotientSetoid
      (Setoid.ker (D.orbitQuotientHomOfLe hΓΔ))).Iso (D.orbitQuotient Δ)) :=
  ⟨isTwoQBMG_orbitQuotient h (hΓΔ.trans hΔ), isTwoQBMG_orbitQuotient h hΔ,
   D.surjective_orbitQuotientHomOfLe hΓΔ, ⟨D.orbitQuotientCoherenceIso hΓΔ⟩⟩

/-- When `Γ.subgroupOf Δ` is normal in `Δ ≤ D.colorPreservingAut U`, `D.orbitQuotient Δ` is
additionally the orbit quotient of `D.orbitQuotient Γ` under the inherited color-preserving action
of `Δ ⧸ Γ.subgroupOf Δ` (`L156`). -/
theorem isTwoQBMG_intermediate_quotient_normal {D : Digraph V} {U W : Set V} (h : IsTwoQBMG D U W)
    {Γ Δ : Subgroup (D.Iso D)} (hΓΔ : Γ ≤ Δ) [(Γ.subgroupOf Δ).Normal]
    (hΔ : Δ ≤ D.colorPreservingAut U) :
    (D.orbitQuotientActHom hΓΔ).range ≤
      (D.orbitQuotient Γ).colorPreservingAut (D.orbitQuotientHom Γ '' U) ∧
    Nonempty (((D.orbitQuotient Γ).orbitQuotient (D.orbitQuotientActHom hΓΔ).range).Iso
      (D.orbitQuotient Δ)) :=
  let hstep := isTwoQBMG_subnormal_step h hΓΔ hΔ
  ⟨hstep.2.2.2, hstep.2.2.1⟩

/-- On `K_{3,1}`, taking `Γ = ⟨(0 1)⟩ ≤ Aut_I(K_{3,1})` gives a non-normal subgroup `Γ`: the
transposition `(0 2) ∈ Aut_I(K_{3,1})` fails to preserve `Γ`-orbits (`0 ~_Γ 1`, yet `(0 2)(0) = 2`
and `(0 2)(1) = 1` lie in distinct `Γ`-orbits), demonstrating why normality is required in `L156`
for `Δ` to descend to an automorphism group of `D / Γ`. -/
theorem exists_nonNormal_subgroup_not_preserve_orbits :
    ∃ (V : Type) (D : Digraph V) (U W : Set V) (Γ Δ : Subgroup (D.Iso D)),
      IsTwoQBMG D U W ∧ Γ ≤ Δ ∧ Δ ≤ D.colorPreservingAut U ∧
      ¬ (Γ.subgroupOf Δ).Normal ∧
      ∃ (σ : D.Iso D) (_ : σ ∈ Δ) (u v : V),
        MulAction.orbitRel Γ V u v ∧ ¬ MulAction.orbitRel Γ V (σ u) (σ v) := by
  let D := Digraph.completeBipartiteGraph (Fin 3) (Fin 1)
  let U : Set (Fin 3 ⊕ Fin 1) := Set.range Sum.inl
  let W : Set (Fin 3 ⊕ Fin 1) := Set.range Sum.inr
  let e := colorPreservingAutCompleteBipartiteEquiv (Fin 3) (Fin 1)
  let g01 : D.colorPreservingAut U := e.symm (Equiv.swap 0 1, 1)
  let g02 : D.colorPreservingAut U := e.symm (Equiv.swap 0 2, 1)
  let Γ : Subgroup (D.Iso D) := Subgroup.zpowers (g01 : D.Iso D)
  let Δ : Subgroup (D.Iso D) := D.colorPreservingAut U
  have hg01_sq : (g01 : D.Iso D) ^ 2 = 1 := RelIso.ext fun x ↦ by
    rw [pow_two, RelIso.mul_apply]
    change ((colorPreservingAutCompleteBipartiteEquiv (Fin 3) (Fin 1)).symm
      (Equiv.swap 0 1, 1)).1 (((colorPreservingAutCompleteBipartiteEquiv (Fin 3) (Fin 1)).symm
        (Equiv.swap 0 1, 1)).1 x) = x
    rcases x with u | w <;> simp
  have hmemΓ : ∀ g : D.Iso D, g ∈ Γ ↔ g = 1 ∨ g = g01 := fun g ↦ by
    rw [Subgroup.mem_zpowers_iff]; constructor
    · rintro ⟨k, rfl⟩
      rcases (show k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 by omega) with hk | hk
      · left; rw [hk, zpow_mul, zpow_ofNat, hg01_sq, one_zpow]
      · right; rw [hk, zpow_add, zpow_mul, zpow_ofNat, hg01_sq, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact ⟨0, zpow_zero _⟩
      · exact ⟨1, zpow_one _⟩
  have hΓΔ : Γ ≤ Δ := Subgroup.zpowers_le.mpr g01.2
  have hv01 : g01.1 = ((colorPreservingAutCompleteBipartiteEquiv (Fin 3) (Fin 1)).symm
      (Equiv.swap 0 1, 1)).1 := rfl
  have hv02 : g02.1 = ((colorPreservingAutCompleteBipartiteEquiv (Fin 3) (Fin 1)).symm
      (Equiv.swap 0 2, 1)).1 := rfl
  have horb01 : MulAction.orbitRel Γ (Fin 3 ⊕ Fin 1) (Sum.inl 0) (Sum.inl 1) := by
    refine ⟨⟨g01, Subgroup.mem_zpowers _⟩, ?_⟩
    change g01.1 (Sum.inl 1) = Sum.inl 0
    rw [hv01, colorPreservingAutCompleteBipartiteEquiv_symm_apply_inl]; simp
  have hnot_orb :
      ¬ MulAction.orbitRel Γ (Fin 3 ⊕ Fin 1) (g02.1 (Sum.inl 0)) (g02.1 (Sum.inl 1)) := by
    rintro ⟨⟨g, hg⟩, hEq⟩
    rw [hv02, colorPreservingAutCompleteBipartiteEquiv_symm_apply_inl,
      colorPreservingAutCompleteBipartiteEquiv_symm_apply_inl] at hEq
    change g (Sum.inl 1) = Sum.inl 2 at hEq
    rcases (hmemΓ g).mp hg with rfl | rfl
    · simp at hEq
    · rw [hv01, colorPreservingAutCompleteBipartiteEquiv_symm_apply_inl] at hEq
      simp at hEq
  have hnot_norm : ¬ (Γ.subgroupOf Δ).Normal := by
    intro hn
    have hc := hn.conj_mem g01 (Subgroup.mem_zpowers _) g02
    rw [Subgroup.mem_subgroupOf] at hc
    have h2 : ((g02 * g01 * g02⁻¹ : Δ) : D.Iso D) (Sum.inl 2) = Sum.inl 1 := by
      change g02.1 (g01.1 (g02⁻¹.1 (Sum.inl 2))) = Sum.inl 1
      have hinv : g02⁻¹.1 (Sum.inl 2) = Sum.inl 0 := by
        apply g02.1.injective
        change (g02 * g02⁻¹).1 (Sum.inl 2) = g02.1 (Sum.inl 0)
        rw [mul_inv_cancel, Subgroup.coe_one, RelIso.coe_one, id_eq]
        rw [hv02, colorPreservingAutCompleteBipartiteEquiv_symm_apply_inl]; simp
      rw [hinv, hv01, colorPreservingAutCompleteBipartiteEquiv_symm_apply_inl]
      have h10 : Equiv.swap (0 : Fin 3) 1 0 = 1 := Equiv.swap_apply_left 0 1
      rw [h10, hv02, colorPreservingAutCompleteBipartiteEquiv_symm_apply_inl]
      simp [Equiv.swap_apply_of_ne_of_ne]
    rcases (hmemΓ _).mp hc with heq | heq
    · have h' := RelIso.ext_iff.mp heq (Sum.inl 2); rw [h2] at h'; simp at h'
    · have h' := RelIso.ext_iff.mp heq (Sum.inl 2)
      rw [h2, hv01, colorPreservingAutCompleteBipartiteEquiv_symm_apply_inl] at h'
      simp only [Sum.inl.injEq] at h'; revert h'; decide
  exact ⟨Fin 3 ⊕ Fin 1, D, U, W, Γ, Δ, isTwoQBMG_completeBipartiteGraph _ _, hΓΔ, le_rfl,
    hnot_norm, g02.1, g02.2, Sum.inl 0, Sum.inl 1, horb01, hnot_orb⟩

end Series

/-! ### 3. Non-Color-Preserving Orbit Quotients -/

section NonColorPreserving

/-- Taking a non-color-preserving automorphism group (`⊤ ≤ Aut(symmEdgeFinTwo)`) collapses
`symmEdgeFinTwo` to a 1-vertex looped quotient, which is not bipartite (`L156`). -/
theorem exists_nonColorPreserving_orbitQuotient_not_isBipartite :
    ∃ (V : Type) (D : Digraph V) (U W : Set V) (Γ : Subgroup (D.Iso D)),
      IsTwoQBMG D U W ∧ ¬ Γ ≤ D.colorPreservingAut U ∧
        ∀ U' W', ¬ (D.orbitQuotient Γ).IsBipartiteWith U' W' := by
  refine ⟨Fin 2, symmEdgeFinTwo, {0}, {1}, ⊤, isTwoQBMG_symmEdgeFinTwo, ?_, ?_⟩
  · intro hle
    have hmem : symmEdgeFinTwoSwap 0 ∈ ({0} : Set (Fin 2)) :=
      ((hle (Subgroup.mem_top symmEdgeFinTwoSwap)) 0).mpr rfl
    simp only [Set.mem_singleton_iff, symmEdgeFinTwoSwap_apply, Equiv.swap_apply_left] at hmem
    exact Fin.zero_ne_one hmem.symm
  · intro U' W' hbip
    have hadj : (symmEdgeFinTwo.orbitQuotient ⊤).Adj ⟦0⟧ ⟦0⟧ :=
      orbitQuotient_adj_mk.mpr ⟨⟨symmEdgeFinTwoSwap, trivial⟩, by
        simp [Subgroup.smul_def, RelIso.smul_def]⟩
    exact hbip.isLoopless ⟦0⟧ hadj

end NonColorPreserving

end Papers.arxiv_2502_18944
