module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han, "An
   Elementary Approach to MacWilliams Extension Property and Constant Weight Code with Respect
   to Weighted Hamming Metric", arXiv:2511.00809 (v1), https://arxiv.org/abs/2511.00809.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00809.LocalEquivalence
public import TauCeti.InformationTheory.Coding.Equivalence

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Isometries, Local-to-Global Equivalence, and MEP (`arXiv:2511.00809v1`, Section 2.2 & Section 3)

This module formalizes Lemma 3.1, Theorem 2.2, Theorem 2.3, and Remark 2.1 from Yang Xu, Haibin
Kan, and Guangyue Han, *"An Elementary Approach to MacWilliams Extension Property and Constant
Weight Code with Respect to Weighted Hamming Metric"* (`arXiv:2511.00809v1`):

1. **Lemma 3.1 (Characterization of $\omega$-weight isometries, Section 3, p. 5)**:
   * `isWeightIsometry_iff_exists_equiv_supp` and `isWeightIsometry_iff_exists_monomialEquiv`:
     $\varphi \in \mathrm{End}_{\mathbb{F}}(\mathbf{H})$ is an $\omega$-weight isometry if and
     only if there exists a bijection $\lambda : \Omega \simeq \Omega$ such that
     $\omega(i) = \omega(\lambda(i))$ for all $i \in \Omega$ and
     $\mathrm{supp}(\varphi(\alpha)) = \lambda[\mathrm{supp}(\alpha)]$ for all $\alpha \in
     \mathbf{H}$ (equivalently, $\varphi$ is a `TauCeti.monomialEquiv` preserving $\omega$).
2. **Theorem 2.2 (Local $\omega$-equivalence + local UDP implies global $\omega$-equivalence,
   Section 2.2, p. 3 & Section 3, p. 5)**:
   * `LocallyEquivalent.globallyEquivalent_of_satisfiesUDP`: if $f, g \in
     \mathrm{Hom}_{\mathbb{F}}(X, \mathbf{H})$ are locally $\omega$-equivalent and
     $(\chi(f[X]), \chi(g[X]), \omega)$ satisfies UDP, then $f$ and $g$ are globally
     $\omega$-equivalent.
3. **Theorem 2.3 and Remark 2.1 (Characterization of the MacWilliams extension property,
   Section 2.2, p. 4 & Section 3, p. 5–6)**:
   * `SatisfiesMEP.isTransitiveWeight`, `IsTransitiveWeight.satisfiesSingleUDP`,
     `SatisfiesSingleUDP.satisfiesMEP`, `satisfiesMEP_iff_isTransitiveWeight`,
     `satisfiesMEP_iff_satisfiesSingleUDP`, `isTransitiveWeight_iff_satisfiesSingleUDP`,
     `SatisfiesMEP.globallyEquivalent_of_locallyEquivalent`, and
     `satisfiesMEP_iff_locallyEquivalent_imp_globallyEquivalent`.
   * Classical Hamming metric MEP recovery from both Theorem 2.2 and Theorem 2.3
     (`locallyEquivalent_const_one_imp_globallyEquivalent`, `satisfiesMEP_const_one`,
     `isTransitiveWeight_const_one`, `macWilliams_extension_hamming`), together with a
     positive-weight non-MEP counterexample and local-UDP witness (`remark2_1_weight`,
     Remark 2.1(1)–(2)).
-/

public section

namespace Papers.arxiv_2511_00809

open Finset Function Matrix Submodule TauCeti

/-! ### Lemma 3.1: Support-permutation characterization of $\omega$-weight isometries -/

section Lemma3_1

variable {F Ω : Type*} [Field F] [Fintype Ω]

/-- The support of the sum of two $1$-dimensional spans $(F \cdot u) \sqcup (F \cdot v)$ is the
union of their supports $\mathrm{supp}(u) \cup \mathrm{supp}(v)$. -/
theorem subspaceChi_sup_span_singleton [DecidableEq Ω] (u v : Ω → F) :
    subspaceChi ((F ∙ u) ⊔ (F ∙ v)) = supp u ∪ supp v := by
  ext j
  rw [mem_subspaceChi, Finset.mem_union, mem_supp, mem_supp]
  constructor
  · rintro ⟨β, hβ, hβj⟩
    rcases Submodule.mem_sup.mp hβ with ⟨u', hu', v', hv', rfl⟩
    rcases Submodule.mem_span_singleton.mp hu' with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv' with ⟨b, rfl⟩
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hβj
    by_contra h
    push Not at h
    exact hβj (by rw [h.1, h.2, mul_zero, mul_zero, add_zero])
  · rintro (huj | hvj)
    · exact ⟨u, Submodule.mem_sup_left (Submodule.mem_span_singleton_self u), huj⟩
    · exact ⟨v, Submodule.mem_sup_right (Submodule.mem_span_singleton_self v), hvj⟩

@[simp]
theorem supp_single_one [DecidableEq Ω] (i : Ω) :
    supp (Pi.single i (1 : F)) = {i} := by
  ext j
  rw [mem_supp, Finset.mem_singleton, Pi.single_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ one_ne_zero⟩
  · exact ⟨fun h0 ↦ False.elim (h0 rfl), fun hj ↦ False.elim (h hj)⟩

@[simp]
theorem wt_single_one [DecidableEq Ω] (ω : Ω → ℝ) (i : Ω) :
    wt ω (Pi.single i (1 : F)) = ω i := by
  rw [wt_def, supp_single_one, Finset.sum_singleton]

/-- Under an $\omega$-weight isometry $\varphi$ with $\omega > 0$, the images of distinct standard
basis vectors $e_{i_1}, e_{i_2}$ have disjoint supports. -/
private theorem disjoint_supp_map_single_of_isWeightIsometry [Finite F] [DecidableEq Ω]
    {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i) {φ : Module.End F (Ω → F)}
    (hφ : IsWeightIsometry ω φ) {i₁ i₂ : Ω} (hne : i₁ ≠ i₂) :
    Disjoint (supp (φ (Pi.single i₁ (1 : F)))) (supp (φ (Pi.single i₂ (1 : F)))) := by
  have hloc : LocallyEquivalent ω φ LinearMap.id := fun α ↦ hφ.2 α
  let e₁ : Ω → F := Pi.single i₁ 1
  let e₂ : Ω → F := Pi.single i₂ 1
  let B : Submodule F (Ω → F) := (F ∙ e₁) ⊔ (F ∙ e₂)
  have hB_wt := hloc.subspaceWt_map_eq B
  have hmap_B : B.map φ = (F ∙ φ e₁) ⊔ (F ∙ φ e₂) := by
    simp [B, Submodule.map_sup, Submodule.map_span]
  have hmap_id : B.map LinearMap.id = B := Submodule.map_id B
  rw [hmap_B, hmap_id, subspaceWt_def, subspaceWt_def,
    subspaceChi_sup_span_singleton, subspaceChi_sup_span_singleton] at hB_wt
  have hdisj12 : Disjoint (supp e₁) (supp e₂) := by
    rw [supp_single_one, supp_single_one, Finset.disjoint_singleton]
    exact hne
  rw [Finset.sum_union hdisj12, ← wt_def, ← wt_def, ← hφ.2 e₁, ← hφ.2 e₂, wt_def, wt_def]
    at hB_wt
  have hunion :=
    Finset.sum_union_inter (s₁ := supp (φ e₁)) (s₂ := supp (φ e₂)) (f := ω)
  have hinter_zero : ∑ j ∈ supp (φ e₁) ∩ supp (φ e₂), ω j = 0 := by
    linarith
  have hinter_empty : supp (φ e₁) ∩ supp (φ e₂) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    have h0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ le_of_lt (hω k))).mp hinter_zero j hj
    exact ne_of_gt (hω j) h0
  exact Finset.disjoint_iff_inter_eq_empty.mpr hinter_empty

/-- **Lemma 3.1 (Section 3, p. 5)**: Let $\varphi \in \mathrm{End}_{\mathbb{F}}(\mathbf{H})$ and
$\omega : \Omega \to \mathbb{R}^+$. Then $\varphi$ is an $\omega$-weight isometry of $\mathbf{H}$
if and only if there exists a bijection $\lambda : \Omega \simeq \Omega$ such that
$\omega(i) = \omega(\lambda(i))$ for all $i \in \Omega$ and
$\mathrm{supp}(\varphi(\alpha)) = \lambda[\mathrm{supp}(\alpha)]$ for all $\alpha \in
\mathbf{H}$. -/
theorem isWeightIsometry_iff_exists_equiv_supp [Finite F] {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i)
    (φ : Module.End F (Ω → F)) :
    IsWeightIsometry ω φ ↔
      ∃ e : Ω ≃ Ω,
        (∀ i : Ω, ω i = ω (e i)) ∧
          ∀ α : Ω → F, supp (φ α) = (supp α).map e.toEmbedding := by
  classical
  constructor
  · intro hφ
    -- Every coordinate j ∈ Ω belongs to supp(φ(e_i)) for some i ∈ Ω because φ is surjective.
    have hex_i (j : Ω) : ∃ i : Ω, j ∈ supp (φ (Pi.single i (1 : F))) := by
      obtain ⟨α, hα⟩ := hφ.1.2 (Pi.single j (1 : F))
      have hα_sum : α = ∑ i : Ω, α i • Pi.single i (1 : F) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      have hφ_sum : φ α = ∑ i : Ω, α i • φ (Pi.single i (1 : F)) := by
        conv_lhs => rw [hα_sum]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul φ (α i) _
      have hj1 : (φ α) j ≠ 0 := by
        rw [hα, Pi.single_eq_same]
        exact one_ne_zero
      rw [hφ_sum, Finset.sum_apply] at hj1
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj1
      rw [Pi.smul_apply, smul_eq_mul] at hi
      exact ⟨i, mem_supp.mpr (right_ne_zero_of_mul hi)⟩
    let μ : Ω → Ω := fun j ↦ Classical.choose (hex_i j)
    have hμ_mem (j : Ω) : j ∈ supp (φ (Pi.single (μ j) (1 : F))) :=
      Classical.choose_spec (hex_i j)
    have hμ_eq {i j : Ω} (hj : j ∈ supp (φ (Pi.single i (1 : F)))) : μ j = i := by
      by_contra hne
      have hdisj := disjoint_supp_map_single_of_isWeightIsometry hω hφ hne
      exact Finset.disjoint_left.mp hdisj (hμ_mem j) hj
    have hμ_surj : Function.Surjective μ := by
      intro i
      have hne : φ (Pi.single i (1 : F)) ≠ 0 := by
        intro h0
        have h0' : φ (Pi.single i (1 : F)) = φ 0 := by rw [h0, map_zero]
        have h10 : (1 : F) = 0 := by simpa using congrFun (hφ.1.1 h0') i
        exact one_ne_zero h10
      have hsupp_ne : (supp (φ (Pi.single i (1 : F)))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, supp_eq_empty_iff]
        exact hne
      obtain ⟨j, hj⟩ := hsupp_ne
      exact ⟨j, hμ_eq hj⟩
    let e : Ω ≃ Ω := (Equiv.ofBijective μ (Finite.surjective_iff_bijective.mp hμ_surj)).symm
    have he_μ (j : Ω) : e (μ j) = j :=
      (Equiv.ofBijective μ (Finite.surjective_iff_bijective.mp hμ_surj)).symm_apply_apply j
    have hμ_e (i : Ω) : μ (e i) = i :=
      (Equiv.ofBijective μ (Finite.surjective_iff_bijective.mp hμ_surj)).apply_symm_apply i
    have hsupp_single (i : Ω) : supp (φ (Pi.single i (1 : F))) = {e i} := by
      ext j
      rw [Finset.mem_singleton]
      constructor
      · intro hj
        rw [← hμ_eq hj, he_μ]
      · rintro rfl
        have := hμ_mem (e i)
        rwa [hμ_e] at this
    refine ⟨e, ?_, ?_⟩
    · intro i
      have hwt := (hφ.2 (Pi.single i (1 : F))).symm
      rw [wt_single_one, wt_def, hsupp_single, Finset.sum_singleton] at hwt
      exact hwt
    · intro α
      ext j
      obtain ⟨i, rfl⟩ := e.surjective j
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_supp]
      have hα_sum : α = ∑ k : Ω, α k • Pi.single k (1 : F) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      have hφ_apply :
          φ α (e i) = α i * φ (Pi.single i (1 : F)) (e i) := by
        conv_lhs => rw [hα_sum, map_sum]
        rw [Finset.sum_apply, Finset.sum_eq_single i]
        · simp [Pi.smul_apply, smul_eq_mul]
        · intro k _ hki
          have hnot : e i ∉ supp (φ (Pi.single k (1 : F))) := by
            rw [hsupp_single k, Finset.mem_singleton]
            exact fun h ↦ hki (e.injective h).symm
          rw [mem_supp, not_not] at hnot
          simp [Pi.smul_apply, smul_eq_mul, hnot]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      have hφ_ei_ne : φ (Pi.single i (1 : F)) (e i) ≠ 0 := by
        rw [← mem_supp, hsupp_single, Finset.mem_singleton]
      rw [hφ_apply, mul_ne_zero_iff, and_iff_left hφ_ei_ne]
  · rintro ⟨e, hωe, hsupp⟩
    rw [isWeightIsometry_iff_forall_wt_eq hω]
    intro α
    rw [wt_def, wt_def, hsupp α, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ (hωe i).symm

@[simp]
theorem supp_monomialEquiv (u : Ω → Fˣ) (e : Ω ≃ Ω) (α : Ω → F) :
    supp (TauCeti.monomialEquiv u e α) = (supp α).map e.toEmbedding := by
  ext j
  rw [Finset.mem_map_equiv, mem_supp, mem_supp, TauCeti.monomialEquiv_apply, mul_ne_zero_iff,
    and_iff_right (Units.ne_zero _)]

theorem isWeightIsometry_monomialEquiv [Finite F] {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i)
    (u : Ω → Fˣ) (e : Ω ≃ Ω) (hωe : ∀ i, ω i = ω (e i)) :
    IsWeightIsometry ω (TauCeti.monomialEquiv u e : (Ω → F) →ₗ[F] (Ω → F)) :=
  (isWeightIsometry_iff_exists_equiv_supp hω _).mpr ⟨e, hωe, supp_monomialEquiv u e⟩

/-- Monomial-map characterization of $\omega$-weight isometries (Lemma 3.1 via
`TauCeti.monomialEquiv`): $\varphi \in \mathrm{End}_{\mathbb{F}}(\mathbf{H})$ is an
$\omega$-weight isometry if and only if $\varphi = \mathrm{monomialEquiv}\, u\, e$ for some
coordinate units $u : \Omega \to \mathbb{F}^\times$ and $\omega$-preserving coordinate permutation
$e : \Omega \simeq \Omega$. -/
theorem isWeightIsometry_iff_exists_monomialEquiv [Finite F] {ω : Ω → ℝ}
    (hω : ∀ i, 0 < ω i) (φ : Module.End F (Ω → F)) :
    IsWeightIsometry ω φ ↔
      ∃ (u : Ω → Fˣ) (e : Ω ≃ Ω),
        (∀ i : Ω, ω i = ω (e i)) ∧
          φ = (TauCeti.monomialEquiv u e : (Ω → F) →ₗ[F] (Ω → F)) := by
  classical
  constructor
  · intro hφ
    obtain ⟨e, hωe, hsupp⟩ := (isWeightIsometry_iff_exists_equiv_supp hω φ).mp hφ
    have hc_ne (i : Ω) : φ (Pi.single i (1 : F)) (e i) ≠ 0 := by
      rw [← mem_supp, hsupp (Pi.single i 1), supp_single_one, Finset.map_singleton,
        Equiv.coe_toEmbedding, Finset.mem_singleton]
    let u : Ω → Fˣ := fun i ↦ Units.mk0 (φ (Pi.single i (1 : F)) (e i)) (hc_ne i)
    refine ⟨u, e, hωe, LinearMap.ext fun α ↦ funext fun j ↦ ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    have hα_sum : α = ∑ k : Ω, α k • Pi.single k (1 : F) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hφ_apply : φ α (e i) = α i * φ (Pi.single i (1 : F)) (e i) := by
      conv_lhs => rw [hα_sum, map_sum]
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [Pi.smul_apply, smul_eq_mul]
      · intro k _ hki
        have hnot : e i ∉ supp (φ (Pi.single k (1 : F))) := by
          rw [hsupp, supp_single_one, Finset.map_singleton, Equiv.coe_toEmbedding,
            Finset.mem_singleton]
          exact fun h ↦ hki (e.injective h).symm
        rw [mem_supp, not_not] at hnot
        simp [Pi.smul_apply, smul_eq_mul, hnot]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [hφ_apply, LinearEquiv.coe_coe, TauCeti.monomialEquiv_apply, Equiv.symm_apply_apply]
    simp [u, mul_comm]
  · rintro ⟨u, e, hωe, rfl⟩
    exact isWeightIsometry_monomialEquiv hω u e hωe

end Lemma3_1

/-! ### Theorem 2.2: Local equivalence + local UDP implies global equivalence -/

section Theorem2_2

variable {F Ω X : Type*} [Field F] [Fintype Ω] [AddCommGroup X] [Module F X]

/-- If two functions $\Phi_1, \Phi_2 : \Omega \to Y$ on a finite type $\Omega$ have equal fiber
cardinalities at every point of $Y$, then there exists a bijection $e : \Omega \simeq \Omega$ such
that $\Phi_2(e(i)) = \Phi_1(i)$ for all $i \in \Omega$. -/
private theorem exists_equiv_of_card_fiber_eq {Y : Type*}
    (Φ₁ Φ₂ : Ω → Y)
    [∀ y : Y, DecidablePred (fun i : Ω ↦ Φ₁ i = y)]
    [∀ y : Y, DecidablePred (fun i : Ω ↦ Φ₂ i = y)]
    (hcard : ∀ y : Y,
      (Finset.univ.filter (fun i : Ω ↦ Φ₁ i = y)).card =
        (Finset.univ.filter (fun i : Ω ↦ Φ₂ i = y)).card) :
    ∃ e : Ω ≃ Ω, ∀ i : Ω, Φ₂ (e i) = Φ₁ i := by
  classical
  have hfiber (y : Y) :
      Nonempty ({i : Ω // Φ₁ i = y} ≃ {i : Ω // Φ₂ i = y}) := by
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype]
    exact hcard y
  let e_fiber (y : Y) : {i : Ω // Φ₁ i = y} ≃ {i : Ω // Φ₂ i = y} :=
    Classical.choice (hfiber y)
  let e : Ω ≃ Ω :=
    (Equiv.sigmaFiberEquiv Φ₁).symm.trans
      ((Equiv.sigmaCongrRight e_fiber).trans (Equiv.sigmaFiberEquiv Φ₂))
  refine ⟨e, fun i ↦ ?_⟩
  exact (e_fiber (Φ₁ i) ⟨i, rfl⟩).2

/-- **Theorem 2.2 (Section 2.2, p. 3 & Section 3, p. 5)**:
Let $X$ be a finite-dimensional $\mathbb{F}$-vector space and $f, g \in
\mathrm{Hom}_{\mathbb{F}}(X, \mathbf{H})$. If $f$ and $g$ are locally $\omega$-equivalent and
$(\chi(f[X]), \chi(g[X]), \omega)$ satisfies UDP, then $f$ and $g$ are globally
$\omega$-equivalent. -/
theorem LocallyEquivalent.globallyEquivalent_of_satisfiesUDP
    [Finite F] [FiniteDimensional F X] {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i)
    {f g : X →ₗ[F] (Ω → F)} (hfg : LocallyEquivalent ω f g)
    (hudp : SatisfiesUDP ω
      (subspaceChi ((⊤ : Submodule F X).map f))
      (subspaceChi ((⊤ : Submodule F X).map g))) :
    GloballyEquivalent ω f g := by
  classical
  cases nonempty_fintype F
  set k := Module.finrank F X
  rcases eq_or_ne k 0 with hk0 | hk_ne
  · -- Degenerate case k = 0: X is trivial, so f = g = 0 and φ = id works.
    have htop_bot : (⊤ : Submodule F X) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by rw [finrank_top]; exact hk0)
    refine ⟨LinearMap.id, isWeightIsometry_id ω, ?_⟩
    ext θ i
    have hθ0 : θ = 0 := (Submodule.mem_bot F).mp (htop_bot ▸ Submodule.mem_top)
    rw [hθ0, map_zero, map_zero]
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
    let b : Module.Basis (Fin k) F X := Module.finBasis F X
    let L : Matrix (Fin k) Ω F := fun r i ↦ f (b r) i
    let M : Matrix (Fin k) Ω F := fun r i ↦ g (b r) i
    have hf (γ : Fin k → F) : f (b.equivFun.symm γ) = γ ᵥ* L := by
      ext i
      rw [Module.Basis.equivFun_symm_apply, map_sum, Finset.sum_apply,
        vecMul_apply_eq_dotProduct_colMap, dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [colMap_apply]
      simp [L, Pi.smul_apply, smul_eq_mul]
    have hg (γ : Fin k → F) : g (b.equivFun.symm γ) = γ ᵥ* M := by
      ext i
      rw [Module.Basis.equivFun_symm_apply, map_sum, Finset.sum_apply,
        vecMul_apply_eq_dotProduct_colMap, dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [colMap_apply]
      simp [M, Pi.smul_apply, smul_eq_mul]
    set χf := subspaceChi ((⊤ : Submodule F X).map f)
    set χg := subspaceChi ((⊤ : Submodule F X).map g)
    let τ := colMap L
    let η := colMap M
    have hχf_iff (i : Ω) : i ∈ χf ↔ τ i ≠ 0 :=
      mem_subspaceChi_top_map_iff_colMap_ne_zero b f L hf i
    have hχg_iff (i : Ω) : i ∈ χg ↔ η i ≠ 0 :=
      mem_subspaceChi_top_map_iff_colMap_ne_zero b g M hg i
    have h29 :=
      (locallyEquivalent_iff_sum_colMap_mem_line_eq ω hk b f g L M hf hg).mp hfg
    -- Equation (3.31): By Theorem 2.1(2) and UDP, fiber counts match on every 1D subspace I.
    have hline_card (I : Submodule F (Fin k → F)) (hI : Module.finrank F I = 1) (w : ℝ) :
        (Finset.univ.filter (fun i : Ω ↦ (F ∙ τ i) = I ∧ ω i = w)).card =
          (Finset.univ.filter (fun i : Ω ↦ (F ∙ η i) = I ∧ ω i = w)).card := by
      have hsum_I := h29 I hI
      have hcard_I :=
        hudp (χf.filter (fun i ↦ τ i ∈ I)) (Finset.filter_subset _ _)
          (χg.filter (fun i ↦ η i ∈ I)) (Finset.filter_subset _ _) hsum_I w
      rw [Finset.filter_congr_decidable, Finset.filter_congr_decidable] at hcard_I
      have heq_f :
          (χf.filter (fun i ↦ τ i ∈ I)).filter (fun i ↦ ω i = w) =
            Finset.univ.filter (fun i : Ω ↦ (F ∙ τ i) = I ∧ ω i = w) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hχf_iff]
        refine ⟨fun ⟨⟨hne, hmem⟩, hw⟩ ↦ ⟨?_, hw⟩, fun ⟨hspan, hw⟩ ↦ ⟨⟨?_, ?_⟩, hw⟩⟩
        · have hle : (F ∙ τ i) ≤ I := by rwa [Submodule.span_singleton_le_iff_mem]
          exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hne, hI])
        · intro h0
          have : Module.finrank F I = 0 := by
            rw [← hspan, h0, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
          omega
        · rw [← hspan]
          exact Submodule.mem_span_singleton_self (τ i)
      have heq_g :
          (χg.filter (fun i ↦ η i ∈ I)).filter (fun i ↦ ω i = w) =
            Finset.univ.filter (fun i : Ω ↦ (F ∙ η i) = I ∧ ω i = w) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hχg_iff]
        refine ⟨fun ⟨⟨hne, hmem⟩, hw⟩ ↦ ⟨?_, hw⟩, fun ⟨hspan, hw⟩ ↦ ⟨⟨?_, ?_⟩, hw⟩⟩
        · have hle : (F ∙ η i) ≤ I := by rwa [Submodule.span_singleton_le_iff_mem]
          exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hne, hI])
        · intro h0
          have : Module.finrank F I = 0 := by
            rw [← hspan, h0, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
          omega
        · rw [← hspan]
          exact Submodule.mem_span_singleton_self (η i)
      rw [← heq_f, ← heq_g]
      exact hcard_I
    -- Also fiber counts match on χf and χg as a whole, and hence on their complements (I = ⊥).
    have hbot_card (w : ℝ) :
        (Finset.univ.filter (fun i : Ω ↦ (F ∙ τ i) = ⊥ ∧ ω i = w)).card =
          (Finset.univ.filter (fun i : Ω ↦ (F ∙ η i) = ⊥ ∧ ω i = w)).card := by
      have htop_wt := hfg.subspaceWt_map_eq ⊤
      have hχ_card :=
        hudp χf (Subset.refl _) χg (Subset.refl _) htop_wt w
      rw [Finset.filter_congr_decidable, Finset.filter_congr_decidable] at hχ_card
      have hpart_f :=
        Finset.card_filter_add_card_filter_not
          (s := Finset.univ.filter (fun i : Ω ↦ ω i = w)) (p := fun i ↦ i ∈ χf)
      have hpart_g :=
        Finset.card_filter_add_card_filter_not
          (s := Finset.univ.filter (fun i : Ω ↦ ω i = w)) (p := fun i ↦ i ∈ χg)
      have hin_f :
          (Finset.univ.filter (fun i : Ω ↦ ω i = w)).filter (fun i ↦ i ∈ χf) =
            χf.filter (fun i ↦ ω i = w) := by
        ext i
        simp [and_comm]
      have hin_g :
          (Finset.univ.filter (fun i : Ω ↦ ω i = w)).filter (fun i ↦ i ∈ χg) =
            χg.filter (fun i ↦ ω i = w) := by
        ext i
        simp [and_comm]
      have hout_f :
          (Finset.univ.filter (fun i : Ω ↦ ω i = w)).filter (fun i ↦ i ∉ χf) =
            Finset.univ.filter (fun i : Ω ↦ (F ∙ τ i) = ⊥ ∧ ω i = w) := by
        ext i
        simp [hχf_iff, and_comm]
      have hout_g :
          (Finset.univ.filter (fun i : Ω ↦ ω i = w)).filter (fun i ↦ i ∉ χg) =
            Finset.univ.filter (fun i : Ω ↦ (F ∙ η i) = ⊥ ∧ ω i = w) := by
        ext i
        simp [hχg_iff, and_comm]
      rw [hin_f, hout_f] at hpart_f
      rw [hin_g, hout_g] at hpart_g
      omega
    -- Every fiber of i ↦ (F ∙ τ i, ω i) has the same size as the fiber of i ↦ (F ∙ η i, ω i).
    have hall_fibers (p : Submodule F (Fin k → F) × ℝ) :
        (Finset.univ.filter (fun i : Ω ↦ (F ∙ τ i, ω i) = p)).card =
          (Finset.univ.filter (fun i : Ω ↦ (F ∙ η i, ω i) = p)).card := by
      rcases p with ⟨I, w⟩
      simp only [Prod.mk.injEq]
      by_cases hI0 : I = ⊥
      · subst hI0
        exact hbot_card w
      · by_cases hI1 : Module.finrank F I = 1
        · exact hline_card I hI1 w
        · have hempty_f : Finset.univ.filter (fun i : Ω ↦ (F ∙ τ i) = I ∧ ω i = w) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro i hi
            rw [Finset.mem_filter] at hi
            rcases eq_or_ne (τ i) 0 with h0 | hne
            · apply hI0
              rw [← hi.2.1, h0, Submodule.span_singleton_eq_bot.mpr rfl]
            · apply hI1
              rw [← hi.2.1, finrank_span_singleton hne]
          have hempty_g : Finset.univ.filter (fun i : Ω ↦ (F ∙ η i) = I ∧ ω i = w) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro i hi
            rw [Finset.mem_filter] at hi
            rcases eq_or_ne (η i) 0 with h0 | hne
            · apply hI0
              rw [← hi.2.1, h0, Submodule.span_singleton_eq_bot.mpr rfl]
            · apply hI1
              rw [← hi.2.1, finrank_span_singleton hne]
          rw [hempty_f, hempty_g]
    obtain ⟨e, he⟩ :=
      exists_equiv_of_card_fiber_eq (fun i ↦ (F ∙ τ i, ω i)) (fun i ↦ (F ∙ η i, ω i)) hall_fibers
    have hspan_e (i : Ω) : (F ∙ η (e i)) = (F ∙ τ i) := (Prod.mk.inj (he i)).1
    have hω_e (i : Ω) : ω i = ω (e i) := (Prod.mk.inj (he i)).2.symm
    -- Choose nonzero scalars c_i ∈ F^\times such that η(e(i)) = c_i • τ(i) for all i ∈ Ω.
    have hex_c (i : Ω) : ∃ c : F, c ≠ 0 ∧ η (e i) = c • τ i := by
      rcases eq_or_ne (τ i) 0 with h0 | hne
      · have hη0 : η (e i) = 0 := by
          have hmem : η (e i) ∈ (F ∙ τ i) := hspan_e i ▸ Submodule.mem_span_singleton_self _
          rwa [h0, Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hmem
        exact ⟨1, one_ne_zero, by simp [h0, hη0]⟩
      · have hmem : η (e i) ∈ (F ∙ τ i) := hspan_e i ▸ Submodule.mem_span_singleton_self _
        rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
        have hc_ne : c ≠ 0 := by
          rintro rfl
          rw [zero_smul] at hc
          have : (F ∙ τ i) = ⊥ := by
            rw [← hspan_e i, ← hc, Submodule.span_singleton_eq_bot.mpr rfl]
          exact hne (Submodule.span_singleton_eq_bot.mp this)
        exact ⟨c, hc_ne, hc.symm⟩
    let u : Ω → Fˣ :=
      fun i ↦ Units.mk0 (Classical.choose (hex_c i)) (Classical.choose_spec (hex_c i)).1
    have hu_eq (i : Ω) : η (e i) = (u i : F) • τ i := (Classical.choose_spec (hex_c i)).2
    refine ⟨(TauCeti.monomialEquiv u e : (Ω → F) →ₗ[F] (Ω → F)),
      isWeightIsometry_monomialEquiv hω u e hω_e, ?_⟩
    ext θ j
    obtain ⟨i, rfl⟩ := e.surjective j
    have hθ_b : b.equivFun.symm (b.equivFun θ) = θ := LinearEquiv.symm_apply_apply _ _
    have hfθ := congrFun (hf (b.equivFun θ)) i
    have hgθ := congrFun (hg (b.equivFun θ)) (e i)
    rw [hθ_b] at hfθ hgθ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TauCeti.monomialEquiv_apply,
      Equiv.symm_apply_apply, hgθ, hfθ, vecMul_apply_eq_dotProduct_colMap]
    change b.equivFun θ ⬝ᵥ η (e i) = (u i : F) * (b.equivFun θ ⬝ᵥ τ i)
    rw [hu_eq i, dotProduct_smul, smul_eq_mul]

end Theorem2_2

/-! ### Theorem 2.3: Necessary and sufficient conditions for the MacWilliams extension property -/

section Theorem2_3

variable {F Ω : Type*} [Field F] [Fintype Ω]

/-- **Theorem 2.3 (1 $\implies$ 2, Section 3, p. 5)**:
If $\mathbf{H}$ satisfies MEP with respect to $\omega$-weight, then $\mathbf{H}$ is transitive with
respect to $\omega$-weight. -/
theorem SatisfiesMEP.isTransitiveWeight {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i)
    (hmep : SatisfiesMEP F ω) :
    IsTransitiveWeight F ω := by
  intro α β hwt
  rcases eq_or_ne α 0 with rfl | hα0
  · have hβ0 : β = 0 := (wt_eq_zero_iff hω).mp (by rw [← hwt, wt_zero])
    subst hβ0
    exact ⟨LinearMap.id, isWeightIsometry_id ω, rfl⟩
  · have hsupp_ne : (supp α).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, supp_eq_empty_iff]
      exact hα0
    obtain ⟨i₀, hi₀⟩ := hsupp_ne
    have hαi₀ : α i₀ ≠ 0 := mem_supp.mp hi₀
    let C : LinearCode F Ω := F ∙ α
    let f₀ : (Ω → F) →ₗ[F] (Ω → F) :=
      ((α i₀)⁻¹ • LinearMap.proj i₀).smulRight β
    let f : C →ₗ[F] (Ω → F) := f₀.domRestrict C
    have hf_smul (r : F) (x : C) (hx : (x : Ω → F) = r • α) : f x = r • β := by
      change f₀ (x : Ω → F) = r • β
      rw [hx]
      simp [f₀, smul_eq_mul, inv_mul_cancel₀ hαi₀]
    have hpres : PreservesWeight ω f := by
      intro x
      rcases Submodule.mem_span_singleton.mp x.2 with ⟨r, hr⟩
      rw [hf_smul r x hr.symm, ← hr]
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · rw [wt_smul_of_ne_zero ω hr0 β, wt_smul_of_ne_zero ω hr0 α, hwt.symm]
    obtain ⟨φ, hφ, hφC⟩ := hmep C f hpres
    refine ⟨φ, hφ, ?_⟩
    have h1 := LinearMap.congr_fun hφC ⟨α, Submodule.mem_span_singleton_self α⟩
    have hf1 := hf_smul 1 ⟨α, Submodule.mem_span_singleton_self α⟩ (one_smul F α).symm
    rw [hf1, one_smul] at h1
    exact h1.symm

/-- **Theorem 2.3 (2 $\implies$ 3, Section 3, p. 5–6)**:
If $\mathbf{H}$ is transitive with respect to $\omega$-weight, then $(\Omega, \omega)$ satisfies
UDP. -/
theorem IsTransitiveWeight.satisfiesSingleUDP [Finite F] {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i)
    (htrans : IsTransitiveWeight F ω) :
    SatisfiesSingleUDP ω (Finset.univ : Finset Ω) := by
  classical
  intro I _ J _ hsum b
  let α : Ω → F := fun i ↦ if i ∈ I then 1 else 0
  let β : Ω → F := fun i ↦ if i ∈ J then 1 else 0
  have hsupp_α : supp α = I := by
    ext i
    simp [α]
  have hsupp_β : supp β = J := by
    ext i
    simp [β]
  have hwt : wt ω α = wt ω β := by
    rw [wt_def, wt_def, hsupp_α, hsupp_β, hsum]
  obtain ⟨φ, hφ, hβα⟩ := htrans α β hwt
  obtain ⟨e, hωe, hsupp_φ⟩ := (isWeightIsometry_iff_exists_equiv_supp hω φ).mp hφ
  have hJ_eq : J = I.map e.toEmbedding := by
    rw [← hsupp_β, hβα, hsupp_φ α, hsupp_α]
  rw [Finset.filter_congr_decidable, Finset.filter_congr_decidable, hJ_eq, Finset.filter_map]
  simp only [Function.comp_def, Equiv.coe_toEmbedding, ← hωe]
  exact (Finset.card_map _).symm

/-- **Theorem 2.3 (3 $\implies$ 1, Section 3, p. 6)**:
If $(\Omega, \omega)$ satisfies UDP, then $\mathbf{H}$ satisfies MEP with respect to
$\omega$-weight. -/
theorem SatisfiesSingleUDP.satisfiesMEP [Finite F] {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i)
    (hudp : SatisfiesSingleUDP ω (Finset.univ : Finset Ω)) :
    SatisfiesMEP F ω := by
  cases nonempty_fintype F
  intro C g hg
  have hloc : LocallyEquivalent ω C.subtype g := fun α ↦ (hg α).symm
  have hudp_local :
      SatisfiesUDP ω
        (subspaceChi ((⊤ : Submodule F C).map C.subtype))
        (subspaceChi ((⊤ : Submodule F C).map g)) :=
    hudp.mono (Finset.subset_univ _) (Finset.subset_univ _)
  obtain ⟨φ, hφ, hφg⟩ := hloc.globallyEquivalent_of_satisfiesUDP hω hudp_local
  exact ⟨φ, hφ, hφg.symm⟩

/-- **Theorem 2.3 (Equivalence of MEP and transitivity, Section 2.2, p. 4)**:
$\mathbf{H}$ satisfies MEP with respect to $\omega$-weight if and only if $\mathbf{H}$ is
transitive with respect to $\omega$-weight. -/
theorem satisfiesMEP_iff_isTransitiveWeight [Finite F] {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i) :
    SatisfiesMEP F ω ↔ IsTransitiveWeight F ω :=
  ⟨fun h ↦ h.isTransitiveWeight hω, fun h ↦ (h.satisfiesSingleUDP hω).satisfiesMEP hω⟩

/-- **Theorem 2.3 (Equivalence of MEP and UDP, Section 2.2, p. 4)**:
$\mathbf{H}$ satisfies MEP with respect to $\omega$-weight if and only if $(\Omega, \omega)$
satisfies UDP. -/
theorem satisfiesMEP_iff_satisfiesSingleUDP [Finite F] {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i) :
    SatisfiesMEP F ω ↔ SatisfiesSingleUDP ω (Finset.univ : Finset Ω) :=
  ⟨fun h ↦ (h.isTransitiveWeight hω).satisfiesSingleUDP hω, fun h ↦ h.satisfiesMEP hω⟩

/-- **Theorem 2.3 (Equivalence of transitivity and UDP, Section 2.2, p. 4)**:
$\mathbf{H}$ is transitive with respect to $\omega$-weight if and only if $(\Omega, \omega)$
satisfies UDP. -/
theorem isTransitiveWeight_iff_satisfiesSingleUDP [Finite F] {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i) :
    IsTransitiveWeight F ω ↔ SatisfiesSingleUDP ω (Finset.univ : Finset Ω) :=
  ⟨fun h ↦ h.satisfiesSingleUDP hω, fun h ↦ (h.satisfiesMEP hω).isTransitiveWeight hω⟩

/-- **Section 2.1 (p. 3) & Theorem 2.3**: If $\mathbf{H}$ satisfies MEP with respect to
$\omega$-weight, then for any finite-dimensional $\mathbb{F}$-vector space $X$ and locally
$\omega$-equivalent linear maps $f, g \in \mathrm{Hom}_{\mathbb{F}}(X, \mathbf{H})$, $f$ and $g$
are globally $\omega$-equivalent. -/
theorem SatisfiesMEP.globallyEquivalent_of_locallyEquivalent [Finite F]
    {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i) (hmep : SatisfiesMEP F ω)
    {X : Type*} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    {f g : X →ₗ[F] (Ω → F)} (hfg : LocallyEquivalent ω f g) :
    GloballyEquivalent ω f g := by
  cases nonempty_fintype F
  have hudp := (satisfiesMEP_iff_satisfiesSingleUDP (F := F) hω).mp hmep
  exact hfg.globallyEquivalent_of_satisfiesUDP hω
    (hudp.mono (Finset.subset_univ _) (Finset.subset_univ _))

/-- Subcode specialization of `satisfiesMEP_iff_locallyEquivalent_imp_globallyEquivalent`:
$\mathbf{H}$ satisfies MEP with respect to $\omega$-weight if and only if local equivalence implies
global equivalence for all linear maps out of subcodes $C \le_{\mathbb{F}} \mathbf{H}$. -/
theorem satisfiesMEP_iff_locallyEquivalent_imp_globallyEquivalent_subcode [Finite F]
    {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i) :
    SatisfiesMEP F ω ↔
      ∀ (C : LinearCode F Ω) (f g : C →ₗ[F] (Ω → F)),
        LocallyEquivalent ω f g → GloballyEquivalent ω f g := by
  constructor
  · intro hmep C f g hfg
    cases nonempty_fintype F
    exact hmep.globallyEquivalent_of_locallyEquivalent hω hfg
  · intro h C f hf
    rw [extendsToIsometry_iff_globallyEquivalent_subtype]
    exact h C C.subtype f (fun α ↦ (hf α).symm)

end Theorem2_3

/-- **Section 2.1 (p. 3)**: $\mathbf{H}$ satisfies MEP with respect to $\omega$-weight if and only
if for every finite-dimensional $\mathbb{F}$-vector space $X$ and linear maps
$f, g \in \mathrm{Hom}_{\mathbb{F}}(X, \mathbf{H})$, local $\omega$-equivalence implies global
$\omega$-equivalence. -/
theorem satisfiesMEP_iff_locallyEquivalent_imp_globallyEquivalent.{u_1, u_2}
    {F : Type u_1} {Ω : Type u_2} [Field F] [Finite F] [Fintype Ω]
    {ω : Ω → ℝ} (hω : ∀ i, 0 < ω i) :
    SatisfiesMEP F ω ↔
      ∀ (X : Type (max u_1 u_2)) [AddCommGroup X] [Module F X] [FiniteDimensional F X]
        (f g : X →ₗ[F] (Ω → F)),
        LocallyEquivalent ω f g → GloballyEquivalent ω f g := by
  constructor
  · intro hmep X _ _ _ f g hfg
    exact hmep.globallyEquivalent_of_locallyEquivalent hω hfg
  · intro h C f hf
    cases nonempty_fintype F
    rw [extendsToIsometry_iff_globallyEquivalent_subtype]
    exact h C C.subtype f (fun α ↦ (hf α).symm)

/-! ### Remark 2.1: Classical Hamming MEP recovery and non-MEP / local-UDP witnesses -/

section Remark2_1

variable {F Ω : Type*} [Field F] [Fintype Ω]

/-- **Remark 2.1(3) (Classical MacWilliams local-to-global theorem from Theorem 2.2)**:
When $\omega(i) = 1$ for all $i \in \Omega$, any two locally Hamming-equivalent linear maps
$f, g \in \mathrm{Hom}_{\mathbb{F}}(X, \mathbf{H})$ from a finite-dimensional
$\mathbb{F}$-vector space $X$ are globally equivalent via a `TauCeti.monomialEquiv`. -/
theorem locallyEquivalent_const_one_imp_globallyEquivalent [Finite F]
    {X : Type*} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    {f g : X →ₗ[F] (Ω → F)}
    (hfg : LocallyEquivalent (fun _ : Ω ↦ (1 : ℝ)) f g) :
    GloballyEquivalent (fun _ : Ω ↦ (1 : ℝ)) f g := by
  cases nonempty_fintype F
  exact hfg.globallyEquivalent_of_satisfiesUDP (fun _ ↦ zero_lt_one)
    (satisfiesUDP_const one_ne_zero _ _)

/-- **Remark 2.1(3) (Classical MacWilliams Extension Property)**:
When $\omega(i) = 1$ for all $i \in \Omega$, $\mathbf{H}$ satisfies the MacWilliams extension
property with respect to Hamming weight. -/
theorem satisfiesMEP_const_one [Finite F] :
    SatisfiesMEP F (fun _ : Ω ↦ (1 : ℝ)) :=
  satisfiesSingleUDP_const_one.satisfiesMEP (fun _ ↦ zero_lt_one)

/-- **Remark 2.1(3) (Transitivity of Hamming weight)**:
When $\omega(i) = 1$ for all $i \in \Omega$, $\mathbf{H}$ is transitive with respect to Hamming
weight. -/
theorem isTransitiveWeight_const_one [Finite F] :
    IsTransitiveWeight F (fun _ : Ω ↦ (1 : ℝ)) :=
  (satisfiesMEP_const_one (F := F)).isTransitiveWeight (fun _ ↦ zero_lt_one)

/-- **Remark 2.1(3) (Classical MacWilliams Extension Theorem in terms of `hammingNorm` and
`TauCeti.monomialEquiv`)**: Any Hamming-weight preserving linear map
$f : C \to_{\mathbb{F}} \mathbb{F}^\Omega$ on a linear code $C \le \mathbb{F}^\Omega$ extends to
a monomial equivalence `TauCeti.monomialEquiv u e` of $\mathbb{F}^\Omega$. -/
theorem macWilliams_extension_hamming [Finite F] [DecidableEq F]
    (C : LinearCode F Ω) (f : C →ₗ[F] (Ω → F))
    (hf : ∀ α : C, hammingNorm (f α) = hammingNorm (α : Ω → F)) :
    ∃ (u : Ω → Fˣ) (e : Ω ≃ Ω),
      (TauCeti.monomialEquiv u e : (Ω → F) →ₗ[F] (Ω → F)).comp C.subtype = f := by
  have hpres : PreservesWeight (fun _ : Ω ↦ (1 : ℝ)) f := by
    intro α
    rw [wt_const_one, wt_const_one, hf α]
  obtain ⟨φ, hφ, hcomp⟩ := satisfiesMEP_const_one C f hpres
  obtain ⟨u, e, -, rfl⟩ :=
    (isWeightIsometry_iff_exists_monomialEquiv (fun _ : Ω ↦ zero_lt_one) φ).mp hφ
  exact ⟨u, e, hcomp⟩

/-- **Remark 2.1(3) (Hamming-weight transitivity via `TauCeti.monomialEquiv`)**:
Two words $\alpha, \beta \in \mathbb{F}^\Omega$ with `hammingNorm α = hammingNorm β` are related
by a monomial transformation `TauCeti.monomialEquiv u e`. -/
theorem hammingNorm_eq_imp_exists_monomialEquiv [Finite F] [DecidableEq F]
    {α β : Ω → F} (h : hammingNorm α = hammingNorm β) :
    ∃ (u : Ω → Fˣ) (e : Ω ≃ Ω), TauCeti.monomialEquiv u e α = β := by
  have hwt : wt (fun _ : Ω ↦ (1 : ℝ)) α = wt (fun _ : Ω ↦ (1 : ℝ)) β := by
    rw [wt_const_one, wt_const_one, h]
  obtain ⟨φ, hφ, hβα⟩ := isTransitiveWeight_const_one α β hwt
  obtain ⟨u, e, -, rfl⟩ :=
    (isWeightIsometry_iff_exists_monomialEquiv (fun _ : Ω ↦ zero_lt_one) φ).mp hφ
  exact ⟨u, e, hβα.symm⟩

/-- Concrete positive weight function $\omega = (1, 1, 2)$ on $\mathrm{Fin}\, 3$ demonstrating that
UDP and MEP need not hold for general $\omega > 0$ (Remark 2.1(1)). -/
def remark2_1_weight : Fin 3 → ℝ := ![1, 1, 2]

theorem remark2_1_weight_pos (i : Fin 3) : 0 < remark2_1_weight i := by
  fin_cases i <;> simp [remark2_1_weight]

/-- **Remark 2.1(1) counterexample**: The positive weight function `remark2_1_weight = ![1, 1, 2]`
violates UDP (since $\omega(0) + \omega(1) = 2 = \omega(2)$) and therefore fails both transitivity
and MEP over $\mathbb{F}_2$. -/
theorem not_satisfiesMEP_remark2_1_weight :
    ¬ SatisfiesSingleUDP remark2_1_weight (Finset.univ : Finset (Fin 3)) ∧
      ¬ IsTransitiveWeight (ZMod 2) remark2_1_weight ∧
      ¬ SatisfiesMEP (ZMod 2) remark2_1_weight := by
  have not_udp : ¬ SatisfiesSingleUDP remark2_1_weight (Finset.univ : Finset (Fin 3)) := by
    intro hudp
    let I : Finset (Fin 3) := {0, 1}
    let J : Finset (Fin 3) := {2}
    have hsum : ∑ i ∈ I, remark2_1_weight i = ∑ j ∈ J, remark2_1_weight j := by
      simp only [I, J]
      rw [Finset.sum_pair (by decide), Finset.sum_singleton]
      norm_num [remark2_1_weight]
    have hcard := hudp I (Finset.subset_univ I) J (Finset.subset_univ J) hsum 2
    rw [Finset.filter_congr_decidable, Finset.filter_congr_decidable] at hcard
    have hI0 : (Finset.filter (fun i : Fin 3 ↦ remark2_1_weight i = 2) I).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> norm_num [remark2_1_weight]
    have hJ1 : (Finset.filter (fun j : Fin 3 ↦ remark2_1_weight j = 2) J).card = 1 := by
      have hfilt : Finset.filter (fun j : Fin 3 ↦ remark2_1_weight j = 2) J = {2} := by
        ext j
        simp only [J, Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl
        norm_num [remark2_1_weight]
      rw [hfilt, Finset.card_singleton]
    omega
  have not_trans : ¬ IsTransitiveWeight (ZMod 2) remark2_1_weight := by
    intro ht
    exact not_udp (ht.satisfiesSingleUDP remark2_1_weight_pos)
  have not_mep : ¬ SatisfiesMEP (ZMod 2) remark2_1_weight := by
    intro hm
    exact not_trans (hm.isTransitiveWeight remark2_1_weight_pos)
  exact ⟨not_udp, not_trans, not_mep⟩

/-- **Remark 2.1(2) local-UDP witness**: On $\mathrm{Fin}\, 3$ with `remark2_1_weight = ![1, 1, 2]`,
global MEP fails, yet local UDP `SatisfiesUDP remark2_1_weight {0, 2} {1, 2}` holds and renders
the coordinate-inclusion maps into $\{0, 2\}$ and $\{1, 2\}$ globally equivalent via Theorem 2.2. -/
theorem remark2_1_local_udp_witness :
    let f : (Fin 1 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
      { toFun := fun x ↦ ![x 0, 0, x 0]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
    let g : (Fin 1 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
      { toFun := fun x ↦ ![0, x 0, x 0]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
    LocallyEquivalent remark2_1_weight f g ∧
      SatisfiesUDP remark2_1_weight
        (subspaceChi ((⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)).map f))
        (subspaceChi ((⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)).map g)) ∧
      GloballyEquivalent remark2_1_weight f g := by
  intro f g
  have hloc : LocallyEquivalent remark2_1_weight f g := by
    intro x
    have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hz (x 0) with hx0 | hx1
    · have hx_zero : x = 0 := by ext i; fin_cases i; exact hx0
      subst hx_zero
      simp
    · have hf_supp : supp (f x) = {0, 2} := by
        ext i; fin_cases i <;> simp [f, hx1]
      have hg_supp : supp (g x) = {1, 2} := by
        ext i; fin_cases i <;> simp [g, hx1]
      rw [wt_def, wt_def, hf_supp, hg_supp, Finset.sum_pair (by decide),
        Finset.sum_pair (by decide)]
      norm_num [remark2_1_weight]
  have hchif : subspaceChi ((⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)).map f) = {0, 2} := by
    ext i
    rw [mem_subspaceChi]
    fin_cases i
    · refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨f (fun _ ↦ 1), ⟨fun _ ↦ 1, trivial, rfl⟩, ?_⟩⟩
      simp [f]
    · refine ⟨fun ⟨_, ⟨x, _, rfl⟩, h⟩ ↦ by simp [f] at h, fun h ↦ by simp at h⟩
    · refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨f (fun _ ↦ 1), ⟨fun _ ↦ 1, trivial, rfl⟩, ?_⟩⟩
      simp [f]
  have hchig : subspaceChi ((⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)).map g) = {1, 2} := by
    ext i
    rw [mem_subspaceChi]
    fin_cases i
    · refine ⟨fun ⟨_, ⟨x, _, rfl⟩, h⟩ ↦ by simp [g] at h, fun h ↦ by simp at h⟩
    · refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨g (fun _ ↦ 1), ⟨fun _ ↦ 1, trivial, rfl⟩, ?_⟩⟩
      simp [g]
    · refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨g (fun _ ↦ 1), ⟨fun _ ↦ 1, trivial, rfl⟩, ?_⟩⟩
      simp [g]
  have hudp :
      SatisfiesUDP remark2_1_weight
        (subspaceChi ((⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)).map f))
        (subspaceChi ((⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)).map g)) := by
    rw [hchif, hchig]
    intro I hI J hJ hsum b
    have h1n : (1 : Fin 3) ∉ I := fun h ↦ by have := hI h; simp at this
    have h0n : (0 : Fin 3) ∉ J := fun h ↦ by have := hJ h; simp at this
    have hI_cases : I = ∅ ∨ I = {0} ∨ I = {2} ∨ I = {0, 2} := by
      by_cases h0 : (0 : Fin 3) ∈ I <;> by_cases h2 : (2 : Fin 3) ∈ I
      · right; right; right; ext i; fin_cases i <;> simp [h0, h2, h1n]
      · right; left; ext i; fin_cases i <;> simp [h0, h2, h1n]
      · right; right; left; ext i; fin_cases i <;> simp [h0, h2, h1n]
      · left; ext i; fin_cases i <;> simp [h0, h2, h1n]
    have hJ_cases : J = ∅ ∨ J = {1} ∨ J = {2} ∨ J = {1, 2} := by
      by_cases h1 : (1 : Fin 3) ∈ J <;> by_cases h2 : (2 : Fin 3) ∈ J
      · right; right; right; ext i; fin_cases i <;> simp [h0n, h1, h2]
      · right; left; ext i; fin_cases i <;> simp [h0n, h1, h2]
      · right; right; left; ext i; fin_cases i <;> simp [h0n, h1, h2]
      · left; ext i; fin_cases i <;> simp [h0n, h1, h2]
    rcases hI_cases with rfl | rfl | rfl | rfl <;>
      rcases hJ_cases with rfl | rfl | rfl | rfl
    · rfl
    · exfalso; norm_num [remark2_1_weight] at hsum
    · exfalso; norm_num [remark2_1_weight] at hsum
    · exfalso; rw [Finset.sum_empty, Finset.sum_pair (by decide)] at hsum
      norm_num [remark2_1_weight] at hsum
    · exfalso; norm_num [remark2_1_weight] at hsum
    · rw [Finset.filter_congr_decidable, Finset.filter_congr_decidable,
        Finset.filter_singleton, Finset.filter_singleton]
      by_cases hb : (1 : ℝ) = b <;> simp [remark2_1_weight, hb]
    · exfalso; norm_num [remark2_1_weight] at hsum
    · exfalso; rw [Finset.sum_singleton, Finset.sum_pair (by decide)] at hsum
      norm_num [remark2_1_weight] at hsum
    · exfalso; norm_num [remark2_1_weight] at hsum
    · exfalso; norm_num [remark2_1_weight] at hsum
    · rfl
    · exfalso; rw [Finset.sum_singleton, Finset.sum_pair (by decide)] at hsum
      norm_num [remark2_1_weight] at hsum
    · exfalso; rw [Finset.sum_pair (by decide), Finset.sum_empty] at hsum
      norm_num [remark2_1_weight] at hsum
    · exfalso; rw [Finset.sum_pair (by decide), Finset.sum_singleton] at hsum
      norm_num [remark2_1_weight] at hsum
    · exfalso; rw [Finset.sum_pair (by decide), Finset.sum_singleton] at hsum
      norm_num [remark2_1_weight] at hsum
    · rw [Finset.filter_congr_decidable, Finset.filter_congr_decidable]
      have hfI : (Finset.filter (fun i : Fin 3 ↦ remark2_1_weight i = b) {0, 2}).card =
          (if 1 = b then 1 else 0) + (if 2 = b then 1 else 0) := by
        rw [Finset.filter_insert, Finset.filter_singleton]
        by_cases h1 : (1 : ℝ) = b <;> by_cases h2 : (2 : ℝ) = b <;>
          simp [remark2_1_weight, h1, h2]
      have hfJ : (Finset.filter (fun j : Fin 3 ↦ remark2_1_weight j = b) {1, 2}).card =
          (if 1 = b then 1 else 0) + (if 2 = b then 1 else 0) := by
        rw [Finset.filter_insert, Finset.filter_singleton]
        by_cases h1 : (1 : ℝ) = b <;> by_cases h2 : (2 : ℝ) = b <;>
          simp [remark2_1_weight, h1, h2]
      rw [hfI, hfJ]
  exact ⟨hloc, hudp, hloc.globallyEquivalent_of_satisfiesUDP remark2_1_weight_pos hudp⟩

end Remark2_1

end Papers.arxiv_2511_00809
